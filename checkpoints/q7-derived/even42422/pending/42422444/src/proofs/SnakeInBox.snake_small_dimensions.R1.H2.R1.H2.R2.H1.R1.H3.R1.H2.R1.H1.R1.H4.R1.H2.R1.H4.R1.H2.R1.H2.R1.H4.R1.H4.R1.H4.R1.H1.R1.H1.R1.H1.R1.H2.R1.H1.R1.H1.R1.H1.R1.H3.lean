import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38975 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 126455515504802) (lf 125357748158536) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729796874249) (lf 7674521149379438624776) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 7453232293481722200100) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891648401540) (lf 8265096191712208519192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 1130480481410842632) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697860) (lf 7674728314962298044424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503516619794991923246) (lf 882796792335859750) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 7084387488397454164012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 1130512368456482842) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 102762974726248130400632852) (lf 909828289194442764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449862207) (lf 936856486981271620) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375858207) (lf 1785946) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1130511271360757822) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 6125057705276382412822) (lf 6376087631) (lf 6376087631)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667527831560) (lf 123158993305676) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044949476249747592) (lf 7231862342004387381256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274569) (lf 8781442902787499622436) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140957193) (lf 8043555121041219354652) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1130525561388253192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 1044909887320686600) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 855785095679164458) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 8634031084182186917932) (lf 12416393367) (lf 12416393367)) (node (lf 516127) (lf 1130496976098770982) (lf 516127) (lf 516127)) (node (lf 122059885166742) (lf 6125012668180596998164) (lf 122059885166742) (lf 122059885166742)) (node (lf 3449251) (lf 7305793463174249873470) (lf 3449251) (lf 3449251))) (node (node (lf 15101075615) (lf 8265006138411358617658) (lf 15101075615) (lf 15101075615)) (node (lf 125907840344261) (lf 138001997561926) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 7674611229068567592982) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438178) (lf 9150611997831264501844) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129207314784459) (lf 8781397851398063046664) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030211084331) (lf 1044925280483475492) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1204243) (lf 7822284264148849655836) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1130525561656688652) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 666609716570521612) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 999900284157935664) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575609) (lf 138001058709546) (lf 12953575609) (lf 12953575609)) (node (lf 12691900403601361141784) (lf 8781397857995132813332) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244303) (lf 936856480538820676) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880117485712) (lf 8412697184591615311930) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1468216364308684866) (lf 5534653800828964536328) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15504007363) (lf 1044917583902081046) (lf 15504007363) (lf 15504007363)) (lf 3293521))) (node (node (node (lf 42334217707533) (lf 7822257240352062128152) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 128658162139236) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 855785093397463048) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742821) (lf 855785095410728998) (lf 7315742821) (lf 7315742821))) (node (node (lf 1220629) (lf 8412697168098940895260) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1130500273559961622) (lf 1531963) (lf 1531963)) (node (lf 6107586627) (lf 6494001588452941152268) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521933496) (lf 8191264192615101841456) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1279072873654468620) (lf 136352864600136) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5570601027) (lf 1130514568956166192) (lf 5570601027) (lf 5570601027)) (node (lf 1126021967331868826) (lf 7453367392674450538516) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244315)) (node (node (lf 1351717) (lf 8486457142587358347328) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 7010429355525432049672) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132933) (lf 7674638252865355120666) (lf 130307766132933) (lf 130307766132933)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 136352864600136) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147973) (lf 6125012661583527231496) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 8781397866791225835556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385041) (lf 9150539907251877609496) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1130493675550572552) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027648652) (lf 7674737322161552801800) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407344877742) (lf 8560181054193896308774) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893331) (lf 8633913990591875072044) (lf 10268893331) (lf 10268893331)) (node (lf 12685107373) (lf 1130534358689366042) (lf 12685107373) (lf 12685107373)) (node (lf 134154714497220) (lf 7453340366678639755276) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018081) (lf 936857586492899398) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826975) (lf 136354475212896) (lf 1826975) (lf 1826975)) (node (lf 55531042021381) (lf 1130517868430622782) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321423) (lf 7453223278585886048278) (lf 15101321423) (lf 15101321423)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616866) (lf 126457528238156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 50032947060803) (lf 738665111585325064) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032777) (lf 936849888569327652) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (node (lf 3288702993) (lf 1130484879725854732) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 1044936280029069354) (lf 2023603) (lf 2023603))) (node (node (lf 101715094446217) (lf 123156845821996) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565935583406) (lf 138001058676774) (lf 105565935583406) (lf 105565935583406)) (node (lf 1108007568218308758) (lf 6493992585651732906004) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211529) (lf 891817185730150462) (lf 3211529) (lf 3211529))) (node (node (lf 12953297041) (lf 9150449853951027707962) (lf 12953297041) (lf 12953297041)) (node (lf 125907571875973) (lf 138002265997386) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589668560) (lf 7674638250666331865110) (lf 140752589668560) (lf 140752589668560)) (lf 3342663))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 7674611221371986198536) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13355938164705535475786) (lf 7453250308979743342630) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3422773267) (lf 7822320292945868685340) (lf 3422773267) (lf 3422773267)) (node (lf 4228177943) (lf 1130496974890811412) (lf 4228177943) (lf 4228177943)) (node (lf 123709085556937) (lf 6051207673089068548108) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 7674701315354766327856) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 112163071557696) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559295) (lf 1103492970789290026) (lf 17248559295) (lf 17248559295)) (node (lf 51133398212635) (lf 8781415872393642328084) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 1044942872669519940) (lf 3178773) (lf 3178773))) (node (node (lf 3422904355) (lf 123157785346106) (lf 3422904355) (lf 3422904355)) (node (lf 1468229558850871362) (lf 6272523563778688778248) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 8634112179769926238370) (lf 7231862351899992031258) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749))) (node (node (node (lf 9887797112474236461060) (lf 8486367048604578218008) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 130303739076749) (lf 136355146301546) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 936849886690279432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 936849888703545382) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 102266124582956) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1414164371814629402) (lf 1130514567211335702) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14295916739) (lf 747674509863337996) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 8560226095687728234544) (lf 2056379) (lf 2056379))) (node (node (lf 86322065875085) (lf 125358016593996) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 1130531061630828592) (lf 6644392003) (lf 6644392003)) (node (lf 6510321755) (lf 909808494495481876) (lf 6510321755) (lf 6510321755)) (lf 3391773)) (node (node (lf 125905692565667) (lf 9150593972437638709312) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041039229092) (lf 936849887898239002) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 116561923440716) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 7453178234893030866952) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 828759099465662500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 9150593950447406153752) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 138001058430984) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 909801897425715208) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 936839987864404006) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 8265060173910305767468) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 138001058660388) (lf 12684992669) (lf 12684992669)) (node (lf 14967005383) (lf 6124994653782087483412) (lf 14967005383) (lf 14967005383)) (node (lf 3162371) (lf 1044946176573243466) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1884262) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 1130534361105285182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1008928926708908190) (lf 828753600967917590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 8265123246295321624660) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175256455500821782594) (lf 828753600028393480) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136904835899593) (lf 7453340379872779288612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1130494775330652172) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 6272559594774731063308) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 882798991359115306) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 8634112148975479734316) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844126878) (lf 1103492970520854566) (lf 105015844126878) (lf 105015844126878)) (node (lf 66526426865737) (lf 6494001592850987663380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 8781587032269226901566) (lf 3178765) (lf 3178765))) (node (node (lf 15100747921) (lf 8043699252721969889338) (lf 15100747921) (lf 15100747921)) (node (lf 125908377182341) (lf 1130525566220091472) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 909828289865531414) (lf 6778806339) (lf 6778806339)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 112160387203096) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 128657491050586) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212802) (lf 7010555456314998652936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411765419) (lf 7010555472807673069606) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 112160655638556) (lf 12013707411) (lf 12013707411)) (node (lf 170428463366166) (lf 1103492969312894996) (lf 170428463366166) (lf 170428463366166)) (node (lf 8265082710607389065360) (lf 7453160222693544607756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307144792) (lf 7674728336952530599984) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526449) (lf 1130525563669954602) (lf 12953526449) (lf 12953526449)) (node (lf 12765570287955625000986) (lf 8560081965106489327636) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326229) (lf 936857580050448454) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 8559919828922833928200) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 828753601236353050) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145))) (node (node (node (lf 112710479126669) (lf 7822320290746845429784) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 137999716098084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 7231979435594699227144) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 1071957877524906022) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657349) (lf 116559775957036) (lf 86321931657349) (lf 86321931657349)) (node (lf 105016045559963) (lf 1130534358420930582) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728659) (lf 765688908372852748) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 8781695110963702595632) (lf 2056429) (lf 2056429))) (node (node (lf 12684861581) (lf 119860995244116) (lf 12684861581) (lf 12684861581)) (node (lf 15235326147) (lf 138001998348358) (lf 15235326147) (lf 15235326147)) (node (lf 6510321749) (lf 1071938082557329428) (lf 6510321749) (lf 6510321749)) (lf 3244331)) (node (node (lf 1026915284114751620) (lf 8265060189303468556360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 5682272789415183171592) (lf 48933703852101) (lf 48933703852101)) (node (lf 56631493189671) (lf 7674728324857902694426) (lf 56631493189671) (lf 56631493189671)) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 7046733833) (lf 119860458373196) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035209) (lf 6125057697579801018376) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731273498697) (lf 7674638258362913259556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1103492968507588616) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 936823495189987336) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 8781695105466144456742) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 112161729380396) (lf 10268893333) (lf 10268893333)) (node (lf 4362592315) (lf 1130514568150859812) (lf 4362592315) (lf 4362592315)) (node (lf 14966907031) (lf 7453160227091591118868) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 1071971072872398928) (lf 3252619) (lf 3252619))) (node (node (lf 12953313437) (lf 7379562422871689527354) (lf 12953313437) (lf 12953313437)) (node (lf 117111747289283) (lf 1130525565414785092) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517712) (lf 8781397859094644441110) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649251) (lf 8486511196778003169364) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 7453232278088559411208) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093896) (lf 891802892078989348) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14026940553) (lf 136349911810076) (lf 14026940553) (lf 14026940553)) (node (lf 105564995960976) (lf 1130512367516958732) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523156041) (lf 7231790286609372577804) (lf 44535523156041) (lf 44535523156041)) (node (lf 991349) (lf 855785096081817648) (lf 991349) (lf 991349))) (node (node (lf 10404368998033204142098) (lf 112162668904506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 21475369008) (lf 1130525563401519142) (lf 21475369008) (lf 21475369008)) (node (lf 53332287234073) (lf 7453232284685629177876) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 8560181070686570725444) (lf 3293453) (lf 3293453))) (node (node (lf 1008893188419813520) (lf 8043735281518988918842) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8412670170696942895236) (lf 1130531064717836382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 7674701301061115166742) (lf 15772459235) (lf 15772459235)) (lf 3490125))) (node (node (node (lf 109960827576452) (lf 126454038577176) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915460059301) (lf 126458870415456) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162635) (lf 7674638242969750470664) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 7674638259462424887334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261784) (lf 1130534358286712852) (lf 136352328261784) (lf 136352328261784)) (node (lf 1008921229187940496) (lf 828752500785184780) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 891809489148756016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 1130507971886301232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 122610245066907) (lf 7453340371076686266388) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8781587038866296668234) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 9150485886046581620800) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278210) (lf 6051198663690790535176) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 107598678076773038304034852) (lf 747682206444732442) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440987))) (node (node (node (lf 112711552835717) (lf 9150485864056349065240) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 138002266234954) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 855758701897170952) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8560145025396877279270) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 702645114753925252) (lf 126455380754476) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015911211163) (lf 1130500273828397082) (lf 105015911211163) (lf 105015911211163)) (node (lf 46734814781461) (lf 792710506137124876) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 104465953390654) (lf 2105533) (lf 2105533))) (node (node (lf 4228112411) (lf 1736788) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 138003608961118) (lf 14161633475) (lf 14161633475)) (node (lf 6241820701) (lf 7453178242589612261398) (lf 6241820701) (lf 6241820701)) (lf 3309873)) (node (node (lf 1368103) (lf 9150539933640156676168) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 6493929528659879837704) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777123) (lf 8560226083593100328986) (lf 131407277777123) (lf 131407277777123)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 286725) (lf 286725)) (node (lf 15436406946) (lf 126457259802696) (lf 15436406946) (lf 15436406946)) (node (lf 57730333745161) (lf 8559964864919107715080) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805324288199) (lf 7674593222366639472676) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828892453732493) (lf 8412670144302153367576) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243499) (lf 1130484879457419272) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 882780299661443080) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 8191237165519779430438) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848893111279748) (lf 7379535393577343860780) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 9224218816401005428890) (lf 1130514567479771162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 102762974726246480931749908) (lf 936849886958714892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25636487262) (lf 107764488273988) (lf 25636487262) (lf 25636487262))) (node (node (lf 1302683) (lf 125359358771296) (lf 1302683) (lf 1302683)) (node (lf 55530505183301) (lf 1130512370872401982) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393756454942) (lf 6272631657866327261206) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8634103159368411021388) (lf 1400875) (lf 1400875)) (node (lf 1044949476249731208) (lf 7305649318299359805448) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738633) (lf 855785095276511268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 8412490002516081475612) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1130531058946473992) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 1071931485487562760) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 909828291207708714) (lf 2056439) (lf 2056439))) (node (node (lf 101715094462601) (lf 116559775957036) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405487) (lf 1130500274633703462) (lf 106115691405487) (lf 106115691405487)) (node (lf 135254830104726) (lf 6493947549655459119124) (lf 135254830104726) (lf 135254830104726)) (node (lf 3547567) (lf 7674728344649111994430) (lf 3547567) (lf 3547567))) (node (node (lf 10537345169) (lf 8486367067296275890234) (lf 10537345169) (lf 10537345169)) (node (lf 112713432342661) (lf 1130525565549002822) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321425) (lf 765694405930991638) (lf 15101321425) (lf 15101321425)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064430763) (lf 126458065109076) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314800843) (lf 6494019600652427411464) (lf 129207314800843) (lf 129207314800843)) (node (lf 59930564976683) (lf 1071946878650351652) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1543675923) (lf 8412580074508629049372) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1130534357749841932) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632502259728) (lf 8191020978444014092300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 1044936280431722544) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 1130507971483648042) (lf 141300197744825) (lf 141300197744825)) (node (lf 12691900407449987383320) (lf 6494019607249497178132) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260687) (lf 8191291225207982391364) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 8486484160886587736122) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347394) (lf 5682227753418909384712) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15504007331) (lf 1071939182068957206) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 42334217674757) (lf 8264979098121896673304) (lf 42334217674757) (lf 42334217674757)) (node (lf 103915728511117) (lf 9150639028225121796196) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 882806691161735176) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 882806693175001126) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 119857237147676) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 138001058545686) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586579) (lf 828753600296828940) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410180968632) (lf 8560199074089963962416) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537361557) (lf 116561923440716) (lf 10537361557) (lf 10537361557)) (node (lf 5033746499) (lf 1130517867491098672) (lf 5033746499) (lf 5033746499)) (node (lf 1126021967331803290) (lf 7674728321559367811092) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277083)) (node (node (lf 6778298403) (lf 116561118134336) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 7231790284410349322248) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132901) (lf 792718202718519322) (lf 130307766132901) (lf 130307766132901)) (lf 3244383)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 2617548809) (lf 8043735291414593568844) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 6272586614173472079880) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394278) (lf 828755800930730020) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647185) (lf 119856968712216) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 1130494775062216712) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 891787498916200456) (lf 1695823) (lf 1695823)) (node (lf 131407344681134) (lf 7674755353052736733222) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10671562903) (lf 102266124582956) (lf 10671562903) (lf 10671562903)) (node (lf 12685107357) (lf 1130494776941264932) (lf 12685107357) (lf 12685107357)) (node (lf 134154714497172) (lf 7674755338759085572108) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249018049) (lf 108863999901766) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579287) (lf 128658162139236) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 138001460691006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 8191093041535610290198) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380318609451) (lf 128656551526476) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 58829979623499) (lf 8560027915313891016712) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 101166076330020) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436219409) (lf 112160655638556) (lf 5436219409) (lf 5436219409)) (node (lf 4362477585) (lf 1130485979237498892) (lf 4362477585) (lf 4362477585)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 7453340383171314171946) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 8486529189186280128556) (lf 12416393353) (lf 12416393353)) (node (lf 105565935583390) (lf 1130507971215212582) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332287332425) (lf 7453223277486374420500) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 7674755366246876266558) (lf 3227913) (lf 3227913))) (node (node (lf 15100780689) (lf 8043681238323460374586) (lf 15100780689) (lf 15100780689)) (node (lf 125908377247941) (lf 1130525565817438282) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 792716003695263766) (lf 1859683) (lf 1859683)) (lf 3457353))) (node (node (node (lf 4899086345) (lf 7084324427007554584600) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131685) (lf 9150612001129799385178) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576194228418) (lf 765686709349597192) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13355929156955920744490) (lf 7674611237864660615206) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5570256915) (lf 7822338307344378200092) (lf 5570256915) (lf 5570256915)) (node (lf 170428463464486) (lf 1130500273425743892) (lf 170428463464486) (lf 170428463464486)) (node (lf 114912724066449) (lf 6124994649384040972300) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 855780692129726512) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 1130514568553513002) (lf 106115557171377) (lf 106115557171377)) (node (lf 52232909840411) (lf 7453277320681902964756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 1071964470836396100) (lf 3195157) (lf 3195157))) (node (node (lf 6644129827) (lf 125356808634426) (lf 6644129827) (lf 6644129827)) (node (lf 13490512067) (lf 6493884492663606050824) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 7453223280784909303834) (lf 1876069) (lf 1876069)) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 8633941001194523066392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 137997837049864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 101164197281800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 101166210547750) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (node (lf 1414164371814563866) (lf 1130517865746268182) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14295916691) (lf 8560036924712169029644) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 8781587024572645507120) (lf 893021) (lf 893021))) (node (node (lf 103914386186381) (lf 126457528238156) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 1130534360165761072) (lf 13356277955) (lf 13356277955)) (node (lf 6241869909) (lf 8781559987581718446100) (lf 6241869909) (lf 6241869909)) (lf 3424553)) (node (node (lf 125905692565637) (lf 125357211287616) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 666607517547266056) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074083391570215076) (lf 7453340374375221149722) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 9150539935839179931724) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035269) (lf 7674539163777948139528) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870067985174806694) (lf 7231916400593078714404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 8486529178191163850776) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1130507969201946632) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 8191264170624869285896) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 8781587019075087368230) (lf 811059) (lf 811059))) (node (node (lf 48929945346069) (lf 8412634126500250615852) (lf 48929945346069) (lf 48929945346069)) (node (lf 864795044787617948) (lf 1130507971080994852) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14967005335) (lf 6272568606372032331796) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 114361558040656) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 1917034) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 1130512371275055172) (lf 112713432342723) (lf 112713432342723)) (node (lf 1843297) (lf 7453232285785140805654) (lf 1843297) (lf 1843297)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 8412697198885266473044) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094859710530) (lf 7010510420318724866056) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1117020816129425608) (lf 7674701308757696561188) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 1130496974353940492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 6493920523659648335884) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7674755355251759988778) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1130514568285077542) (lf 1581121) (lf 1581121)) (node (lf 48933972287513) (lf 828753600833699860) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 1044939574134636606) (lf 3195149) (lf 3195149))) (node (node (lf 15101075609) (lf 8412634134196832010298) (lf 15101075609) (lf 15101075609)) (node (lf 8412670172896167502018) (lf 1130534362313244752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806307) (lf 936849887629803542) (lf 6778806307) (lf 6778806307)) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 116558433779736) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 136354072559706) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7231916385199915925512) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 7231916401692590342182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 1130514567077117972) (lf 136902151184537) (lf 136902151184537)) (node (lf 941365585509941392) (lf 6125012663782550487052) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988130267224) (lf 882802289893998640) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 981886983952629915) (lf 1572928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197695665) (lf 1130531061228175402) (lf 141300197695665) (lf 141300197695665)) (node (lf 12765570287955624935450) (lf 909828289731313684) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162391) (lf 8560226107782356140102) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (node (lf 15503794375) (lf 8781280757807751200776) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280612) (lf 7231871359099246788634) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342681))) (node (node (node (lf 112711552868493) (lf 8265042148516679974936) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 138000521404464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 7305766411889671651336) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 7453340380972290916390) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525703317) (lf 119858310889516) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916399648923) (lf 1130493676758532122) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698569923) (lf 828759097855049740) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 882809992917844030) (lf 2056381) (lf 2056381))) (node (node (lf 846763051944411276) (lf 123159530176596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 138002266783818) (lf 13624729795) (lf 13624729795)) (node (lf 6510321741) (lf 6125012669280108625942) (lf 6510321741) (lf 6510321741)) (lf 3260715)) (node (node (lf 125355399856260) (lf 112163608428616) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874309) (lf 6051207670890045292552) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 8560172040397571784730) (lf 61029808136231) (lf 61029808136231)) (lf 3539297)))) (node (node (node (node (lf 106663500726404) (lf 3375481) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046832137) (lf 9150566957436944203852) (lf 7046832137) (lf 7046832137)) (node (lf 1044949476249747652) (lf 6272631650169745866760) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274597) (lf 792723700276658212) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1130514566271811592) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 8191291192222633558024) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 828759099868315690) (lf 2056437) (lf 2056437))) (node (node (lf 84122774184073) (lf 8043735273822407524396) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 1130517866685792292) (lf 532543) (lf 532543)) (node (lf 16577716375) (lf 7674521155976508391444) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 127555697705048) (lf 3260675) (lf 3260675))) (node (node (lf 15100797085) (lf 7527136375461634375738) (lf 15100797085) (lf 15100797085)) (node (lf 125907840311491) (lf 1130534361507938372) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457348696) (lf 6494019608349008805910) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 7674593206973476683784) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080077512) (lf 7674755351953225105444) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1450129) (lf 7084387479601361141788) (lf 1450129) (lf 1450129)) (node (lf 105564995944592) (lf 1130514566540247052) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395977) (lf 7305577262904345001996) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 909828291610361904) (lf 958565) (lf 958565))) (node (node (lf 10404369013426501156891) (lf 116560715481146) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691421873) (lf 1130531060959739942) (lf 106115691421873) (lf 106115691421873)) (node (lf 66526963769369) (lf 7674593213570546450452) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7674755369545411149892) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880251736216) (lf 8265096210403906191418) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 8412670172895966150788) (lf 1130534363252768862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 855766398478565398) (lf 15369789635) (lf 15369789635)) (lf 3178833))) (node (node (node (lf 109961364447364) (lf 128653061865496) (lf 109961364447364) (lf 109961364447364)) (node (lf 95119232770189) (lf 128657893703776) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 792708307113869320) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224435015574619766954) (lf 792724799788285990) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013756563) (lf 116558702215196) (lf 12013756563) (lf 12013756563)) (node (lf 16644513944) (lf 1130488178931875862) (lf 16644513944) (lf 16644513944)) (node (lf 1728595) (lf 7453223273088327909388) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 8560181059691454447664) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944730714125) (lf 123158724870216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1130511270421233712) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 7674701299961603538964) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 1044949469739286608) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 7822338327135587500096) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 6124985639985762959368) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 7453250302382673575962) (lf 128108474425541) (lf 128108474425541)) (lf 3490139))) (node (node (node (lf 112711552966797) (lf 7822338305145354944536) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 138002668888144) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 8560145008904202862600) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 128654404042796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816351084699) (lf 138001058578458) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133264076869) (lf 8560081960708442816524) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007229) (lf 1071961177267748926) (lf 2007229) (lf 2007229))) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 134705745166440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 693636811892932630) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 843815) (lf 8634058121173113978952) (lf 843815) (lf 843815)) (node (lf 57729259970569) (lf 7010438362724686807048) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643271) (lf 6494001601647080685604) (lf 128108608643271) (lf 128108608643271)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 15436464295) (lf 128656283091016) (lf 15436464295) (lf 15436464295)) (node (lf 99135754527527676485877828) (lf 8781325793804024987656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608413863) (lf 747687704002871332) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828892453707908) (lf 8486457120597125791768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 1130485978969063432) (lf 7449468971) (lf 7449468971)) (node (lf 1062963875027697804) (lf 8191237149027105013768) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407411994799) (lf 8781532975879558823974) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 7527109346167288709164) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1130517866014703642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 102762974726248130400518164) (lf 101164465717260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 25636487230) (lf 1044942878038360132) (lf 25636487230) (lf 25636487230))) (node (node (lf 1302679) (lf 126458870415456) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 1103492972131467326) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321435) (lf 6493992586751244533782) (lf 15101321435) (lf 15101321435)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 125358016593996) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 7453223270889304653832) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 891813892295540772) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 1130534357481406472) (lf 3288719405) (lf 3288719405)) (node (lf 14966989007) (lf 8560289124092278980616) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 936849888971980842) (lf 2023651) (lf 2023651))) (node (node (lf 10268876937) (lf 8486484153190006341676) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405471) (lf 101166210785318) (lf 106115691405471) (lf 106115691405471)) (node (lf 135254024700054) (lf 6125057704176870785044) (lf 135254024700054) (lf 135254024700054)) (node (lf 3383707) (lf 882809986475393086) (lf 3383707) (lf 3383707))) (node (node (lf 12953297049) (lf 8633941019886220738618) (lf 12953297049) (lf 12953297049)) (node (lf 125908377215173) (lf 1130534361642156102) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821471) (lf 8781415873493153955862) (lf 17248821471) (lf 17248821471)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578930204834) (lf 128657088397396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314768067) (lf 828755799051681800) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 8781695104366632828964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 8486367050803601473564) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 1130485979774369812) (lf 102266595197074) (lf 102266595197074)) (node (lf 114912858317001) (lf 8559955859918876213260) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130791) (lf 1071957878195994672) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 1523770) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575601) (lf 1130511270018580522) (lf 12953575601) (lf 12953575601)) (node (lf 103972048137830297449857048) (lf 7453250299084138692628) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 8560226106682844512324) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 8634058113476532584506) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558448218178) (lf 6051162634893771505672) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15772442819) (lf 6125057707475405668378) (lf 15772442819) (lf 15772442819)) (lf 3375445))) (node (node (node (lf 42334217805837) (lf 8633913979596758794264) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 136354743648356) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 891813890416492552) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742765) (lf 891813892429758502) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182728842672787832836) (lf 9150566931048665137180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 1130507970141470742) (lf 32439015923739) (lf 32439015923739)) (node (lf 1745107) (lf 7453232280287582666764) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 8781560002974881234992) (lf 2056427) (lf 2056427))) (node (node (lf 10537361549) (lf 119860458373196) (lf 10537361549) (lf 10537361549)) (node (lf 5570617411) (lf 138000521166896) (lf 5570617411) (lf 5570617411)) (node (lf 1126020317460381850) (lf 7674737328758622568468) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293467)) (node (node (lf 6778363941) (lf 9150539929242110165056) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 7305577260705321746440) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474179749) (lf 855785094605422618) (lf 128108474179749) (lf 128108474179749)) (lf 3277151)))) (node (node (node (node (lf 1161964990027153412) (lf 3244399) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7046750245) (lf 8265096220299510841420) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 6493947543058389352456) (lf 128107132035271) (lf 128107132035271)) (node (lf 8781695141208057757862) (lf 7453250307880231714852) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647199) (lf 8486511163792654336024) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1130496974085505032) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 8560181037701221892104) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 909818390100131878) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86871620378770) (lf 105564659515436) (lf 86871620378770) (lf 86871620378770)) (node (lf 12953559213) (lf 1130496975964553252) (lf 12953559213) (lf 12953559213)) (node (lf 1098995421161226388) (lf 8560199054298754662412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 1044943977549987910) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095707) (lf 1867876) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1130525565012131902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070927) (lf 6272640665065582018582) (lf 14967070927) (lf 14967070927)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 9150639015030982262860) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 58829979639883) (lf 8781388844198808289288) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 999900283352629284) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1130488178260787212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 6051198665889813790732) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 7453367404769078444074) (lf 2056403) (lf 2056403))) (node (node (lf 828746454143238280) (lf 8634103141776224976940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864796144299262110) (lf 1130511269750145062) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66526963769429) (lf 7674584206371291693076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 936853182003937342) (lf 3260681) (lf 3260681))) (node (node (lf 15101075613) (lf 8486403096093294919738) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289221) (lf 1130531063375659082) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 8560081966206000955414) (lf 6913040483) (lf 6913040483)) (lf 3162443))) (node (node (node (lf 4899151881) (lf 94568200896536) (lf 4899151881) (lf 4899151881)) (node (lf 26941055131661) (lf 8634112174264247173210) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173398221003) (lf 8781415865796572561416) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407546245323) (lf 765703202024013862) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10134659219) (lf 8265060165114212745244) (lf 10134659219) (lf 10134659219)) (node (lf 170428463464470) (lf 134702523645972) (lf 170428463464470) (lf 170428463464470)) (node (lf 123709085556881) (lf 6272568601973985820684) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988130267224) (lf 8560145030894435418160) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120409073868947) (lf 119859653066816) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559225) (lf 1130517867088445482) (lf 12953559225) (lf 12953559225)) (node (lf 50033349713947) (lf 7674638249566820237332) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 8560289157077627813956) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 9150611983537613340730) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 7453115184498247565320) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139018789) (lf 738675007189975066) (lf 57731139018789) (lf 57731139018789)) (lf 3178841))) (node (node (node (lf 9887797121271134789636) (lf 105563317338136) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707709976289488486564) (lf 137998105485324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1044936277747367944) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726117) (lf 999900283486847014) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108257235091) (lf 109962706092076) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414162721943142426) (lf 137998776336406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794259) (lf 828755799320117260) (lf 1794259) (lf 1794259)) (node (lf 208914994790492) (lf 1044931877553242160) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10537312397) (lf 1671244) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 104465953628222) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 8781587009179482718228) (lf 6241869901) (lf 6241869901)) (lf 3162411)) (node (node (lf 94569074278532) (lf 128655746220096) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 8559955857719852957704) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 7674701303260138422298) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 3288637449) (lf 8265123241897275113548) (lf 3288637449) (lf 3288637449)) (node (lf 114912455598217) (lf 8559982879317617229832) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 7305703376888051138596) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1130511267736879112) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 8560199052099731406856) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1044926379995103270) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 8486421102795223040044) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (node (lf 14161600663) (lf 6493929535256949604372) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 999913478834339920) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 136355146301546) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1130514570298343492) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690051161) (lf 7674593214670058078230) (lf 53332690051161) (lf 53332690051161)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328519692063703115) (lf 7231871349203642138632) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136355080093924) (lf 8191210142822503530532) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187977) (lf 126454307012636) (lf 1187977) (lf 1187977)) (node (lf 105564995961004) (lf 1130500272888872972) (lf 105564995961004) (lf 105564995961004)) (node (lf 8781650092566125297862) (lf 828743704692031500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 909820589123387434) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 128654404042796) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 1130517866820010022) (lf 175926223028272) (lf 175926223028272)) (node (lf 66526426865689) (lf 7231871355800711905300) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 7674737355146901635140) (lf 3244301) (lf 3244301))) (node (node (lf 15101075601) (lf 8486421110491804434490) (lf 15101075601) (lf 15101075601)) (node (lf 7822338331541218279556) (lf 138003608223832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 101165136805910) (lf 7181492323) (lf 7181492323)) (lf 3391821))) (node (node (node (lf 83572548509828) (lf 119856968712216) (lf 83572548509828) (lf 83572548509828)) (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 7305703361494888349704) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498250) (lf 7305703377987562766374) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10403111059) (lf 8043735265026314502172) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 1130517865612050452) (lf 12886417560) (lf 12886417560)) (node (lf 1008921229322190992) (lf 6493947545257412608012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956300009) (lf 8191237171017337569328) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 981886983818403986) (lf 136352327729216) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17248559289) (lf 1130534359763107882) (lf 17248559289) (lf 17248559289)) (node (lf 12765561280206010400794) (lf 936849887495585812) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211543) (lf 1044943972181147718) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 7822320312737077985344) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 5534689829625983565832) (lf 15503777987) (lf 15503777987)) (node (lf 107598678058756990325784612) (lf 7453232287984164061210) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359067))) (node (node (node (lf 95118293049477) (lf 8633977029991542095896) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 138001460928574) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 7453340364479616499720) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 7674701309857208188966) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 123156845821996) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 1130494776270176282) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569875) (lf 7453277316283856453644) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 909831590682116158) (lf 2105589) (lf 2105589))) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 138002669437008) (lf 14161600707) (lf 14161600707)) (node (lf 6510321693) (lf 6493947550754970746902) (lf 6510321693) (lf 6510321693)) (lf 3309867)) (node (node (lf 1026915284114751620) (lf 8265096218100487585864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 6124994647185017716744) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208364209916567371814) (lf 7674755346455666966554) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 1333122667527847972) (lf 8412724216084984234060) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 936859236700815496) (lf 6493992579054663139336) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755017) (lf 8191147092427720228900) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113261375897744) (lf 7527046286976412385308) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040452263) (lf 1130517864806744072) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 8560226073697495678984) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 7453277332776530870314) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462613) (lf 8412670155297269645356) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 1130525563267301412) (lf 516155) (lf 516155)) (node (lf 16577519767) (lf 675621313871790100) (lf 16577519767) (lf 16577519767)) (node (lf 3318163) (lf 130854232637528) (lf 3318163) (lf 3318163))) (node (node (lf 12953313433) (lf 7822284280641524072506) (lf 12953313433) (lf 12953313433)) (node (lf 125908377182403) (lf 1130514570432561222) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348688) (lf 7231889371298733047830) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022243) (lf 9150593983432754987092) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 747672310840082440) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 936838888352776228) (lf 1925227) (lf 1925227))) (node (node (lf 1712273) (lf 8412553052910864777244) (lf 1712273) (lf 1712273)) (node (lf 1466419) (lf 1130517865075179532) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 7453151215494289850380) (lf 53331750395921) (lf 53331750395921)) (node (lf 958549) (lf 936849889374634032) (lf 958549) (lf 958549))) (node (node (lf 10404369013426366930962) (lf 119859250413626) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575613) (lf 1130534359494672422) (lf 12953575613) (lf 12953575613)) (node (lf 66526426767385) (lf 747678907909849108) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 909834882774548548) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880251736208) (lf 8412670162993851039802) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8412670172896167501956) (lf 1130534363923857512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 8191210135125922136086) (lf 15369789603) (lf 15369789603)) (lf 3211601))) (node (node (node (lf 109961364504713) (lf 1245208) (lf 109961364504713) (lf 109961364504713)) (node (lf 103915728511141) (lf 136354475212896) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 8560081958509419560968) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 8560081975002093977638) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161240211) (lf 9150539909450900865052) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 1130494776001740822) (lf 136352328261784) (lf 136352328261784)) (node (lf 6107603027) (lf 738667310608580620) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 7674755358550294872112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 128656283091016) (lf 51129237069837) (lf 51129237069837)) (node (lf 4765294659) (lf 1130512369932877872) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 855765298966937620) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 8560289163674697580624) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 112163071557696) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 6272559592575707807752) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 765696604954247194) (lf 128108474425509) (lf 128108474425509)) (lf 3539291))) (node (node (node (lf 774704907479523460) (lf 8486421091800106762264) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228259887) (lf 138003608412254) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 7305793433487435923464) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 7453367402570055188518) (lf 7449960551) (lf 7449960551))) (node (node (lf 954848893111279762) (lf 1409068) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9224227824150620029098) (lf 1130507970409906202) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48933972254741) (lf 855785093665898508) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 891820490707484740) (lf 1941693) (lf 1941693))) (node (node (lf 4228112407) (lf 123159932829786) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 138004280049768) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 8191048005539336503318) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 127005338427555) (lf 123158724870216) (lf 127005338427555) (lf 127005338427555)) (node (lf 57730333810761) (lf 7231799291609604079624) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726957799) (lf 828753601907441700) (lf 135805726957799) (lf 135805726957799)) (lf 3506533))))) (node (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 126455515504802) (lf 9150639012831959007304) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912455614661) (lf 6051225685288554807304) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 8560036937906308562980) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 116558433779736) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 1130488177992351752) (lf 4228243495) (lf 4228243495)) (node (lf 1062962225558880396) (lf 8781532959386884407304) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407344877774) (lf 891803991590617126) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1252017190694215698) (lf 8043618180232095678508) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12953559227) (lf 1130525562596212762) (lf 12953559227) (lf 12953559227)) (node (lf 117112149942421) (lf 1044936278015803404) (lf 117112149942421) (lf 117112149942421)) (node (lf 25636356158) (lf 909835988728627270) (lf 25636356158) (lf 25636356158))) (node (node (lf 1564831) (lf 1835104) (lf 1564831) (lf 1564831)) (node (lf 55531042086981) (lf 1130514569895690302) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195727) (lf 828752501456273430) (lf 123710025195727) (lf 123710025195727)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702001000833058) (lf 9150611993433217990732) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 50033081294923) (lf 7674584199774221926408) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047258185) (lf 909828290805055524) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 1103463281961631756) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 8781695088973470040072) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 101166478983210) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 8412724198492798189612) (lf 12416393365) (lf 12416393365)) (node (lf 864796144299262110) (lf 134702523793446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135254830006422) (lf 6272631656766815633428) (lf 135254830006422) (lf 135254830006422)) (node (lf 3178761) (lf 7674737351848366751806) (lf 3178761) (lf 3178761))) (node (node (lf 15100780697) (lf 105565599039546) (lf 15100780697) (lf 15100780697)) (node (lf 117111478853765) (lf 1130517869235929162) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821457) (lf 7453277321781414592534) (lf 17248821457) (lf 17248821457)) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 7822122132363240767512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944579064422562) (lf 136353669906516) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 7453250292487068925960) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 58830516477995) (lf 828755801064947750) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 4228276263) (lf 1130494775867523092) (lf 4228276263) (lf 4228276263)) (node (lf 123709085573325) (lf 8781316788803793485836) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 7453340386469849055280) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 136351925076026) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744817) (lf 1130512369530224682) (lf 141300197744817) (lf 141300197744817)) (node (lf 1794139) (lf 765693306419363860) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 8781587035567761784900) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558850879559) (lf 6124949611188743929864) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 15772442787) (lf 6493992588950267789338) (lf 15772442787) (lf 15772442787)) (lf 3391829))) (node (node (node (lf 9887652997286160605188) (lf 9150422813661565763608) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460010125) (lf 136354877866086) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 909828288926007304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 909828290939273254) (lf 7315693645) (lf 7315693645))) (node (node (lf 83418980732527781374738436) (lf 9150593952646429409308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 1130512368188047382) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698586323) (lf 7674593209172499939340) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 936845485422542896) (lf 2056411) (lf 2056411))) (node (node (lf 12684861595) (lf 123158993305676) (lf 12684861595) (lf 12684861595)) (node (lf 5570650179) (lf 1130525564072607792) (lf 5570650179) (lf 5570650179)) (node (lf 9224371956382669815962) (lf 7674755343157132083220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375389)) (node (node (lf 6778298373) (lf 123158187999296) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874311) (lf 7453151213295266594824) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229124) (lf 909828290133966874) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 8412670172889455689804) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 7231817306008113594376) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076843046387410583718) (lf 765702102512386084) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1216014783430770704) (lf 123155503644696) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11879702695) (lf 1130500272620437512) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 7674755336560062316552) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 8560199068592405823526) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1253401) (lf 7822338316140471222316) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 1130500274499485732) (lf 12953559197) (lf 12953559197)) (node (lf 134154714382484) (lf 8781559983183671934988) (lf 134154714382484) (lf 134154714382484)) (node (lf 141303889002688) (lf 936859785516154954) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 1130531062570352702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070879) (lf 6494001593950499291158) (lf 14967070879) (lf 14967070879)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 136353133035596) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979607107) (lf 6494001586253917896712) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 1044936279626416164) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187981) (lf 119857237147676) (lf 1187981) (lf 1187981)) (node (lf 106114751783085) (lf 1130493675819008012) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 6124985642184786214924) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 7674728333653995716650) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 1130512369261789222) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332287332377) (lf 8781388850795878055956) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 8560226103384309628990) (lf 3326217) (lf 3326217))) (node (node (lf 12953264273) (lf 109963645616186) (lf 12953264273) (lf 12953264273)) (node (lf 125907840311429) (lf 1130534361910591562) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 855785094336987158) (lf 7181475939) (lf 7181475939)) (lf 3195211))) (node (node (node (lf 9740205143287027277828) (lf 109961363914776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 24741897609229) (lf 126458467762266) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173263995074) (lf 828759097586614280) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 130307900334283) (lf 828759099599880230) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10403094675) (lf 8412634117704157593628) (lf 10403094675) (lf 10403094675)) (node (lf 170427658059798) (lf 1130507970007253012) (lf 170427658059798) (lf 170427658059798)) (node (lf 1008921229322191048) (lf 6493929530858903093260) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307144808) (lf 7453367408067613327408) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953559217) (lf 138000118513706) (lf 12953559217) (lf 12953559217)) (node (lf 12765570287955625001034) (lf 792714904183635988) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277077) (lf 8781560015069509140550) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 8634112156672061128762) (lf 11476967587) (lf 11476967587)) (node (lf 13893181639) (lf 7674476113383164837896) (lf 13893181639) (lf 13893181639)) (node (lf 59930162274341) (lf 6494001596149522546714) (lf 59930162274341) (lf 59930162274341)) (lf 3227993))) (node (node (node (lf 95118293082253) (lf 7527172385566955733016) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 137999045009434) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 1071957875511640072) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1044936279760633894) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670547) (lf 112161729380396) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559987) (lf 1130525562327777302) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728707) (lf 7453250294686092181516) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 1071953475720118320) (lf 2105595) (lf 2105595))) (node (node (lf 12684861589) (lf 136353133035596) (lf 12684861589) (lf 12684861589)) (node (lf 14161584323) (lf 138001461477438) (lf 14161584323) (lf 14161584323)) (node (lf 6241869853) (lf 1044916484390453268) (lf 6241869853) (lf 6241869853)) (lf 3195179)) (node (node (lf 125355869642914) (lf 7822338331533634011208) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 8781316786604770230280) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8191210137324945391642) (lf 1892455) (lf 1892455)) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 8412697194487219961932) (lf 7046832165) (lf 7046832165)) (node (lf 128106595131529) (lf 8781343808202534502408) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755045) (lf 7453277329477995986980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 9150638986443679940632) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1130512367248523272) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 8781559980984648679432) (lf 6375989323) (lf 6375989323)) (node (lf 1666395640378834994) (lf 1071947978161979430) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 48929945329673) (lf 8633995055385167888428) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592315) (lf 1103492970386636836) (lf 4362592315) (lf 4362592315)) (node (lf 16577716423) (lf 7010438369321756573716) (lf 16577716423) (lf 16577716423)) (node (lf 3227907) (lf 1044949475108126800) (lf 3227907) (lf 3227907))) (node (node (lf 10671595673) (lf 2031736) (lf 10671595673) (lf 10671595673)) (node (lf 125907571876035) (lf 138001863344196) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 747680007421476886) (lf 53332690018385) (lf 53332690018385)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 9150566961834990714964) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328519692063694914) (lf 7305658325498614562824) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 128108541542600) (lf 8560145024297365651492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456905) (lf 1277980) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 1130507969470382092) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 8560199070791429079082) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845128286226) (lf 105565599039546) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 21475369022) (lf 137999850078246) (lf 21475369022) (lf 21475369022)) (node (lf 66526963769417) (lf 7305658332095684329492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 891820484265033796) (lf 3260685) (lf 3260685))) (node (node (lf 864778000343957648) (lf 8633995063081749282874) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 8412634141899923931268) (lf 138004682096728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 7453340372176197894166) (lf 15504023779) (lf 15504023779)) (lf 3457357))) (node (node (node (lf 900803498022609028) (lf 123155503644696) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577771) (lf 9150612004428334268512) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132727140427) (lf 7453277314084833198088) (lf 51132727140427) (lf 51132727140427)) (node (lf 9224444023324234498218) (lf 7453277330577507614758) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12013723795) (lf 8265096193911231774748) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1130525562193559572) (lf 16644571321) (lf 16644571321)) (node (lf 1008921229322158224) (lf 7453178237092054122508) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905775456441) (lf 7453376415266868084784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17248559281) (lf 138001058758704) (lf 17248559281) (lf 17248559281)) (node (lf 122610245066955) (lf 1044936278552674324) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 8560226109981379395658) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 8265042170506912530496) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 5682263782215928414216) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 7674593216869081333786) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835))) (node (node (node (lf 112710479093893) (lf 109961363914776) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 138001997799494) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 7674701293364533772296) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 855775194571587622) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 125355869110316) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 1130496975293464602) (lf 105015911276699) (lf 105015911276699)) (node (lf 1744981) (lf 7674638245168773726220) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 936853188446388286) (lf 2105581) (lf 2105581))) (node (node (lf 2080595991) (lf 128657088397396) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 16443179096) (lf 15235342531) (lf 15235342531)) (node (lf 6241820749) (lf 7010456384819777716246) (lf 6241820749) (lf 6241820749)) (lf 3326251)) (node (node (lf 125355869642884) (lf 116561655005256) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745221) (lf 6272568599774962565128) (lf 57730333745221) (lf 57730333745221)) (node (lf 13208337187768711561254) (lf 8560199061995336056858) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 1333122667527847944) (lf 8634085144969901506636) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1044945627757707400) (lf 828752500516749320) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121032807) (lf 8560081973902582349860) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 137997836812296) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 8781587002582412951560) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 792726998811541546) (lf 2007251) (lf 2007251))) (node (node (lf 10268893321) (lf 8486457131592242069548) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 1130534359360454692) (lf 4228341791) (lf 4228341791)) (node (lf 135254830104774) (lf 8781325800401094754324) (lf 135254830104774) (lf 135254830104774)) (node (lf 3350935) (lf 1044957171689521246) (lf 3350935) (lf 3350935))) (node (node (lf 15100797081) (lf 8043645209526441345082) (lf 15100797081) (lf 15100797081)) (node (lf 117111747322053) (lf 1130517868967493702) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401323098192) (lf 7453250300183650320406) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129206375243971) (lf 8560036922513145774088) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030211084363) (lf 8560226089090658467876) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14027202705) (lf 102265050841116) (lf 14027202705) (lf 14027202705)) (node (lf 483379) (lf 137998105247756) (lf 483379) (lf 483379)) (node (lf 101553310987325458780586000) (lf 7674512144379207122956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 101166881636400) (lf 2040053) (lf 2040053))) (node (node (lf 10404369013426501148690) (lf 123157785346106) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691389105) (lf 1130500274902138922) (lf 106115691389105) (lf 106115691389105)) (node (lf 12691792317210304249880) (lf 8560036929110215540756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 8560199085085080240196) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880251703440) (lf 8634031091878768312378) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1630279) (lf 5460866824533992112136) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 909809594007109654) (lf 15772475619) (lf 15772475619)) (lf 3244369))) (node (node (node (lf 1155085) (lf 7084387477402337886232) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 8781442887394336833544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 8781442903887011250214) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 8265123215508996046876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 1130496975025029142) (lf 136352328261784) (lf 136352328261784)) (node (lf 5704933395) (lf 8191093036038052151308) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315284664) (lf 909823887658270768) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1279072873654468628) (lf 1638472) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5033730115) (lf 1103492971191943216) (lf 5033730115) (lf 5033730115)) (node (lf 1126021967331868874) (lf 7305793440084505690132) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195163)) (node (node (lf 8338730055520019054755) (lf 8265096213702441074752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 6493920521460625080328) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 7453277323980437848090) (lf 125909316706469) (lf 125909316706469)) (lf 3162463))) (node (node (node (lf 918820095555379332) (lf 112160387203096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449485359) (lf 138004682154094) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 7453367386077380771848) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 7674728331454972461094) (lf 7449960527) (lf 7449960527))) (node (node (lf 954846693886673028) (lf 136350985551916) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 1130511268944838682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 102762974726248130400632900) (lf 882806691430170636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058959936815292) (lf 909834889216999492) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 6375596055) (lf 128657491050586) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 138004682702958) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338139) (lf 8781343815899115896854) (lf 6510338139) (lf 6510338139)) (lf 3424567)) (node (node (lf 11678310562) (lf 9150593976835685220424) (lf 11678310562) (lf 11678310562)) (node (lf 48933703852041) (lf 7453160220494521352200) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777095) (lf 7305658340891777351716) (lf 131407277777095) (lf 131407277777095)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p38975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c1088b1115222df405a80370d561a8c02c84112139445605a811f00a93e8e7d18a86a2271b94259868aa223129c04e510f8966164286fc49b092e437a886c6e903220cc2885c18d0661442610a8b0aa20f02b485f5105853e440e372868aa2030a7c81c50ff8322043287ec0990d1543ee245868aa1f304ac1a080b5036d43de11490e9811e41ac3b7476d90521db286ad0e921aa2aca87ac6ad0a4943ce0568054a13b184c84e50f18dce1b945a58ff5168d43be37386e5089a4364229801f00d143b605380a3150143ae104820f151143a6128824d1619439e09180548e57206439550e58dce1b9454d8ff5152d438e3228b32a1c31b9c3728499093a437e5998ff5165d4376055808e907b20f43c150db81320cc286cc6e70dca3fd42268ab908e22e7a86bc4c9037d43561258aae9fcb00d47f250d3966617cc5ce50d190561cca7bec6e70dca2bd458185f31fea2c0240ac6970dda3df440a50cf826a08b2866c6b90e4b1c9438350cb973e14645d850c995721464560504f8ba61a5c82787f4a18f02cc862c03d00f9430e415876ea1831cf44148730a17f00cc03e50bd8de642ee019803502e542ae25090aaa173126424e8b9c8e3f1ea4047871f0e8d1c6638c90b78e82023a85ac35d011e0f0c3a090b390321e92858c5910a3d42be8238b78a15b17cc85450ab8dce1b9482550a986c60f22853c015048d429614b8246a1471ba4194834116ad428637386e50932127484fcb611fea2d7284ec6e5126724cc33e8934a1373fd45d14fbd806e3ef2156c0ab09260ab238ec71d09262a7284cc4a101391de640c87568e3b09fc84c82ad811e1d14156871d0ef1426605580a71539425e0e69095807a07b2849c16d207d1d4e4148752a123043c02a5041a0821c9a847c29b03fd42364078762a1170a6c81c50898dd20cfc1945087852e0cc2842c29b0661420e0b29062a10318b40f947138e261d4c083507fa0d241ea83ec82b0ebd41ee37986f10dd21b941388275052e41da83cc27520ef073c123507590521e82839c48f02f641c6047874120df1c64836c7a5078141ae415873ea0d3061c833c6e920cb0a441a2832ca0c71ba43738152a0c3031c82fc08f20bb1d0482dc7190eae041a82cc6e90661415e0c69024a0ab0334086505390561d2a828c057081e147a827c83d1029413637486e52091412e238844c900b20c440250438dd21b9c8215049852e090a0fbd04716fd07be0f7801103ed411e374904586820ca2821c0d502ad4106414873ca07f00ec03e503d8dce1b9424d849720772e947fa8baea0731ba4198819503223e9e3568fa6a06f1ba481ac09101260cc2819c29b206307340ff502f8de21aac34d8037007217aa816c7051ed61b32815c2911f6140a6009801903d93e5e01c8f9690771c14392c83b0e4a20b641686eca04f1ab434d83a50a11409637486e702ad408e25785a886571ab4351852486530cac04b83288f031b0c1cf85088e471c8c3c050218d861b7a80fc1d703b21ada80ec6bf203718bc36d50198aea166a809c0710911403e80787828b3b1bb42ce9013105d405e0e9801aa02b00f40f8478d8e4a1e3419b477b907a1dea809c8310fd51f5636184e501e6142a390c7210f211d9e3ea883d0ecd1e1e3ed87f10f0d404641e87d4a01f20f440d500d8e421dfc166500b8dd20bfc18082c10481402600a80170b91401e355869d1f051c4614a824089c71374271838b001a1e5c4148710a00b19bc22084808fdb166426cc81f10421fb2267c4cf012a1362801c6c10a114006007801707693ffe0e881cf1fdd3ff617f8fef039e3fee14b82409ff302dc02a4ff781a203e27d4c3731f513fd6254837308a13fce08c80cd01f11b8e38486e29fe303e400a81f286071ba418483029fdf1ba41814fed812202542c84feb8d8e1b827f4c30d0dfd3f9e36483d89fcb02d409280569fc70014000848f07ca0f040838fe18f4e3f7e40787589fbb12a47edc3d91fb317ec30186b69faf06242c84fd58d7617647e9c6ed0ff2208441941d383a2074c35b45218d92148425483d89fa312ac2284fcf8d8e1b6a7e6c0b5030a047c0db4fcb896602727e4c6a50d62148a7e3c70b0dc53f1636286e09f8702d40c2811f03713f0605a8fbf825601523efc8290fbd070608c80cd01f506ee0e0809103753ef620c80589f77168c25284d69f730ae47dbc09703793ed605b80589f67105c02c4fb181760d4415c4faf897e1e847d6c8290f753eae149868c9f5312a42244fa78d46148a293c5270d4e14827d2c5a70dfd16862d086fe9f472a6c2a58aa09f4306240db81b91f3f1c3437f4f9d8a4614843648f9a9f1f0db47c74f9b8946101c7ccc36b07b13e362518f8c9f2f02e420a80589f2b06242d184a50b213e4e251840f07b13e4605c841500ad3e3e23684a108913e3620784d69f171bb419a882f10621e3a368c53b0da13e2633b86ad0d3e3e1e18886fe9f0b1ab434f8f83861e1bfa7c0c54f1eff1bb43ea8f7d907a20b27bdc1d5047d3de635c86cf0ba63dde40e87f790621fda7bac6ad0d3e3dce33b86fe9ee315a42a84f6f8d9e3db63828f6b90363da641e883a9ecf03740a84f65853a07fa369c6b90c5214dc3694f638d721b42275c4e909d6006a7b0c2bf1ebf0c5c173420783aa0a54103421d83f60872366c6b90d99) (ReplayFast.packedGroup 6 0x1134855846d08a20d6c91786e50d0e17bc90d849b0e3248b2917c0a701422ad2916c7a507860f8c596820f16b548ae59f9229841e2c82913c29d05264822839d10d053a0a4c13b809b0a961b9c37292091fea11441ad9072a4471eec2605073a0e6487e59a820f16c541ce839921b965e485e1078b5ca4132d848d3c20f16654436372868b234e152c35186ad096212b48868528a3db41a45b051cb85922cca8d3c6e5222e469a8e2c6f30de21b943748243048e02740e79216a34f471437291cb0506484c2a5817b0dca2e9c0548491011e1d0440c87a5234e1a3c2f791ed173a46ac2ff8b3304262eb28f6c49107d20f1a8d3c54b174e02a40bd8491011e1d0440c87a50e7e20ac3b7875f0e7a20a43dd809509622e741f491a7044e47b409b920780120f028d3c1c30016071c1e191a7166547b60ac86f1049247b403e8083007e12028f6cba709222aec032857f097d472e2a591cb242a482487851cb8dca1ba45a5914d240d47168e291cb053e486c5c651cb9f4e1ba490d833117194716099813523da487c25b922304ee0a4c14f829923962d0c8e28b590142007c126918500cd48962539102a43f47b437386f10dca487c256844d08a20d6c1b6848900be488c13b829f239641cc8f752238dca484c90f522184962df290fd1ed0a963e9c3748b87243b0a7c198521b8dca1ba41718b51229a0a6490cc2471672073c1058b1ca42712b4345510da21a2e1a8ffc29f0d15443614f910ca3db152c37286e905c647fc8f6914d0532091c0e792152425485e0598274a42b1ba43728299048e006437384ad08a1484e9028b32a3ff0b8c2a58133026a3e9c37386e50936482425b80bd094e483c5a591ff089a028400f809d08a601a413b9184a413152c7d386e70de21b9490884ad089a114400c835b06da122490480af20e6027414c8b4ca4231b943748b4b229a0a64903520f894e4836372920b85321a2a839c0a907d241ca904c6e50dd209dc13e809d048e02c459f5207848e2ccc0e7920584162c62901cac121562ec2900cac321562eca8e5cb8d17122adc2a591caa3ff2d445598b4d0a9642ac5a551fd84be42528fdc2e3027d47e65728ae923a710bc8ee511b8e02446a53ec56f05c619142a5854d085e08ac116843314fa474a8fbcaef0a962ba28facaf109322ba28f9d1f305060a145c191ab172147ce8a68b43168e46ac8d451f190321c5a8f5d1a923d540ee37386e5207547be37386e517062e347fa854b170d47b6878854b16a147ae5a18285172147a6229844ca3cf044408351e58122478e04b82b6a3c317bc10251df859a427458451dd8c8a10da8d4c2832351476e1df91d98d461ab429451d7a1122de28eac72b0f7d474e0e581c90cd620528d5c6e5235510be14182e30012002c09f842f0459474638f83c6a2970d6c1b6914b0781473e7fa8baaa17342e45d28495175d473639e808ea39742ac5c351c9a35a09f45a151c796d217fc5ae51c58dce1b9424b849b170e470e7fa8b82a3834704144828b1655470659e82871721426e84d8baaa37f1c045a151bd8c8a27127d3c18503123e9a588cb4122f62c4240bc0970d151a5e41888170d2d40e681c8b8ca377071c1718249044d46e60c48b06a36f1b9c374831d133d46d604c8097220546ce02787130e4d46c62f7868ea35f2d548bd8b1ea35b0a0c13c8b58a357181c347511b8c8a2eaa563c01f00422ac488d8ac6a1bf1b9c37290dea3530a2c5aa51a78bde080281ec49f2079469604891a3812e0ae28d0cb5905922b828cfc35104be0aea8cec7790ec1466e18d89a4a0d70d74247800d011e41ac38a51998e8a089c8cbc7e70ee941de37286e9161e41dc59f5193a3262c228bdc1cf22f5465604d84d6a3270b8c5aa479b90321e6a8c8c1cf04e1463e06690fea31b1e2c3d4518b8dca1ba412a8242a3130a4c345518782da3fca8c2d0c1011d460e01e825b2303073c0f6517f8e7e023a8becb3f05c62d628bdc6e50dd2094c1225179824e0b7a8bbc0a100ce013c8bac72b0e6945ce1718226a2e30a4419646cf8d721b3a562c117022a2b128b7c2a7067145b615389ec8e431c843b5516b817645a61a89152a2cf1bcc37886e50dd2459613a827322c70a34123514d8dca1ba48a6478590621e128b0c80f0ee5451e0589146a2bf02ec15c515d8f86456e3c5873aa2b308a403391578eea1f9c39c51558162097c1595153851e0ae28a8c0b104be43128a7c81f0f2145360ea8295048d452e1f18afea29316442578524a28f097c15b5145851e07fa8a1c6cf22831bb440e8831105d44fe35186ad0242148a89ec6a322771ab428f5041811e410402742cda24e0c741665139830a043289bc28f206144d626c859a859b0b348935131a0b61dc2896c83f0faf20c43eb42cd859a44c43be42cd857e0b34082912d22671c1c41f913190621e1488c512f881a134a896c6a30d5a1e362be85228f071e343c1481f9042207a895c745011d44a657e904315c91f1e41887c6a24f1b9437489d2a24b17bc3435123970e12645c851218dca1ba41228243002a025c812511f8c2e3de2821c18b2085446e37386e92235447637386e9003e008455b8acf2237033c0b48154a2330afc18e82e8a12702bc8495117894e1a2a3a5c74b10561ca284ecaf70c8a2c0a5bed101211607dc8238b290412)) (q (ReplayFast.packedGroup 6 0x49e28d5c29d2355472e8e58ae8a4e72cb40e582e30dca1ba421689d2a4bf1b9c5d4cf95173d29c63738495091e49e20e5cb2d050605e438c808f0e7e1d0441588190ebe1dbc3d78757039629c40428b9d0a322ba40638107022a2ea2538c1cb165a0a0c0bc808f0e8220643ab871914da29e453891c78dca496253cca79018e041c08a8bb694e31c645368b2d050605e4047874110321d5c3729271059229e45389125a24a1a1a865d0cb15d544961078213238d29c61498a7094f32e9428c8af094e329b47d39103249a2e92536c4af09662e920e5cb2d050605e4047874110321e9439f882b0f5e1dbc3af82e30e3215f4892808514f215340e583c08a9b0fb45d441cb8ede1d7c004800b06ca04dc116856f0c823e020e4c09501360ada042c2e3050605e42a68549085e1914219822d0456114c3358007038a072c0e48249026e0564032881514da29c401e8084a313434c4e851258e321b948929189175e12cc92c5189965a0a0c0bc808f0e8220643d2873f10561dbc3af842f24e60a7492f5125a3124824596828302f2023c3a088190f4a1cfc415876f0ebe088c18a87190dca10bc937926524d60a8489283c8a4e72cb41418179011e1d0440c87a50e7e20ac3b7875f0e3210bc937926aa3131c643729273175e12cc8c45273965a0a0c0bc808f0e8220643d2873f10561dbc3af8719085e49bc935829324bd49ae372926507820f241f685ef0d1e2eda932c4a509662eca596c1790e321b9c37286e924ca3fd4255845100322cb4919914d242a091c146921b093a48f2919c6e7084a43c42478f9516992cb637384ab0dca11441b6835b00323fd418a86e92466453490a824723820a34047874110321e9491e921b07820f241f185f3165948ce37384ab0dca11441ad842521e249cc3d288190e82023c13b92332351499638c86e724ca49ac249849924f33e545d3526ba4ca0a2c0bc8719011e1d0440c87a50eae49ac8a68b4b24ea49de5a3851915be031c0838115169d49d68a6836324e70f041f68b4ea4df0fa41e0526ba4ca0a2c0bc8719215a10a4935871902f20a2c047874110321d5c9379271965e146456e80c7020e045459b526f862a485c28c820f234149b6057809ca4d70a2c0bc9251a412023c3a088190f4a0d8c5579251078149a637286e9048e073c884525187da2cda557c363011e1d0440c87a524a110a604787191f4e1b94374828d22f6462c12182470492070c557924d08522e72926c4af215f02ec04e44298e7e20ac38a873d10521cc458a8ab9004610a2557c08f0e7e20ac38a873d10521cc4557802304162ccc5588363215d2abe39f882b0e2a1cf4414873116322abc1b1801f215f493403350ad851605e4047874110321e945a58b21215a2d1c28c90aea4cb1c6492a86e7175e499424692679f2a2eca932cb55229a2cf418a91c102f2023c3a088190f4a49845d2851924c70b24578526186c6497e1e0925d87da2eda92dcb55229a2cf410591aea4ab1b94259925524b30a743455255896640e4906922aa4a712542478b4b241e2e9a901c27d050e2c8a8f0c4b30a324834893cb21215f0b2456f5039896629f637291888e331c6481c8a7d224e2c748578b8c963b47840bc82e31639478605080a924052c765dd828524aa1b943738ff517461274047874110321e9492991e116ce2c745dcc6e50dd219f44e94b1d811e1d0440c87a50e7e20ac3b783c304360854005835d17722c741138b99039a1794022824903e1478637286e71fea49545dd8ba3093a0a14047873d10521d0440c87a524a61eec7d3828f24822ec492c91e12431496637386e506b6495e22784530981494e5dd8ba3093a2ce42f983c6a24f40e45a8914d1672449c92952558dca1b9c7fa8ba307c60fa45cc8f8f1761449e146907294fb1c6481c8bbb175629f405380a116ce2b048348b8d23162d4432282e3224d493e30991d78be6273a8c5c28d231529f681c8bab14fa2e348eb908b1671475e81c91d724a529f638c9039177612640bc828b011e1cfc415875f0ede1ebc927914d16a219141718a7d045a001c09b524f8e3240e45dd849902f20a2c047873f10561dbc59c924f16a2191417181c70459493e81c8b390e322eec24c81790516023c9279253841e2d9a928c5f30791493e39f882b0e2a1cf4414873120721b94374828d2316090c1238ac10492070c00f8429a476019c214924d82620032923c24d248d492e047873d10521eec3a088190f4a492637386e507d2130422983c106b6113a923d1e92475411e8238b2896e32e0c196833f16e149167d386e922772cac89d832ca48702c42445241894248fe05f809ca2770cfc5944b9183ee2e4281cc6a30dca1b9c81c8ff5227548f659e820f16d548ee00f806aa3db029c8f65239894644f2918c095057140e638c854b207248c45c3829b0522482281cc54b0e323e9c3749039246f0cc45c352318a9640e63808bae8e331c6481c9231246548d63958770a46712b488150398e3248c49128719207248c6149829d16ce48b61078b38a0731b9481c868aa44f12341b1921987d20f0a81cc71917562ec481c871909622e8c1f48363091a02a4372817920e62d44141808f0e8220643d283c3221b17bc34450738dca1ba48a692188e3341cc886829d052609dc04d854b02f61b9c37292271fea) (q (ReplayFast.packedGroup 6 0xfa424780851f4e1b9c37283c106b60014004844f009e04e4229810f02b212fc2c981b88e3312b40bc809b07d2123c37286e9088e023c141828724222c841b1918b04860f0455882490f52116c8ad923a888f1cfc3a0882b10321d7c3d283c1026305e4042800906c604fc1719210810b1c640428131014e02a43a39069242d04c6098908b177104c656e86e70e3204c47ca921e826341a4098867b088e021437386e517064a1c7fa9122826304c40428b91220a2ee2851d10517212ee638c80850e8e2b76098808515ba471c5c884931772422c5ac827f25092ee656e828f20d20214098844715ba471c5c8849323e64a1256ec4470e3202145dc8b9109264a1c834918924361464851928902ee083c56e52898926023c3a088190eae083c9385287a3824a162238719010a2e2e5c1851915ca2e2c0638177022a417a5dcc13114fa4414042927a888f1c6404284471772422c3a35279811e1cf43a0882910321c9c3d29209809e00141e04bb9888e482409880850e321b9c5dc8b91093a2cdc8c487a510321d0404781351f2a1a8c1df86ab0c262cd42f989d08e8f1b9c3a34bb9888e04c404287190dce440c14f87479f2a2e22223c6e70e323e9c09885910b26021424783e9088e45348e38b9121162d0c14284c30f7e1f0c40c878b0f4a1d1c1e3808f026a2ee2223c3e9091e482437387191f4e04c42c88593010a4a0c5c8918924f204d40479251088d49e65dc9278a507440c14f927b965648de1078b58a4131c64042927f24f60a3c7d3813121de0214374923702621c643738fa70b22164c1f4848f24114a060589258a4e717bc939527b810a1c6493d927f8dce3e548348b88966f12741df8b3706b60d8c93e90d30a9a0f1a93ec6e70dca114259bc49d07820f241f685f3166d49ee042813114fa2e4493d85f320d22caa93dc1310e321b9c7d385910b26021453e8b9107d249e624e9273a2760f1a223c49d077e1b9c372873d0e8220a440c87bb0f4a12fc1e083c708a60d6c22390d2a4130d8c1e0913b8f4220a42a4c7bb098504c60428719095e04c45c1854916ba422c5b8c20f165d15267d3809b0dd2021438c84af16e204c60428719094a04c45c4854916c6422c844c20f166915267d3809b0dd2021438c84a502622e24196833f16e904c6042871909662e44255848b0afa1b9437483e902620a14844908b170e29d42a4864513a604d4047873d10521eec26084590e49422638c84b3211202145c88131050a12ac24586e50dd248243229251011e04d44e95089810a1c64255913b170e42245b9513ba4e644ec042871909662e44098828507d2122c04a809b06c6191493c8201038608b48378770a4f317bc91387a3056e20ac124876f045549ce38c84ab013602147d386e9246e122c042871909662e440988285026a49be04792518e8220643d2924f87d249161b183c0a277021438c81310956026c7d386e9248a44ec5c3832d067e2dca89dc71909661a8c25786ab0c2602145c8809b1f4e1b943748645139e17cc89d5245810a1c642598b9102620a14255848b01363e9c3748135011e1d0440c87a5248a17cc913923682630214098914d21162d0a098c719096604c40428b91095612bc24586ab0d46184c90081351772274637489d0a40349448c4c27f05122c8a098c085026245349004131810a1c642598b91095612bc25286ab0d46184c09889ad085246248c59201a0d22d0a8c4c08520d22ada214c6f100be116c2428428935b1ba48c444298dca1ba44db867d136904c6042848b01363e9c3748135026626b4098842923162d0c196833f168110a6042871909662e44255848b156610a455849ad810a1c642598b910956122c5a58b3308530a242144131803e0d8c22d80690e6a20643d2926e810b1c647d386e70262027c05380a9242e02140e592591f2a15f486582c91669072e25284af173d021638c8131014202a492780a7242e4364171809f1f4e012437386ab0d461b9437483bf010a496453e81cb2402184c855844d166a11d42f98a71083a26b292cc28f0139021638c84ab0109493e3738f951579072e3738a7d1f2a2e9c5d986450395485e3738f9516c543663738f95172f2af48c58b4c965b2d548c58ac2810b04c405480a1014e022c38c84a524ca2e9c5b18abd06c6462c5a6808510561e8c02583c0810b1d7c3b787af0109072e1df86ab0d461b94374924f166904c638c86e70dca072c2128ff5095604c45968b9724be2ea6372849324b240ea5cbc6e70dca1c642558ff5165e2e5c53e9216972f1b943738ff5084a40ec2498ba8965b04c438c81cb09562cb4372849d091e2e5c92c89af8dce1b94255845106da3e9c2c8844d05c61ba453e921f099229c44d74b978dce499c38c41318dce1c647d381cb095616442c986e508a20db41ad844d08a63fd4596828302f2023c39e87411052206439887bb0f4a1d5c5cb8b93004a04c493890ef16ba490c86c824d00d5490e1fa84bea1df1b9c372845106da1134378828f2482490c04e413183961b9c3728719095611441b68ff51f4e1644226845306b62cb41418179011e1cf441487bb0e8220643d28b971726009439f882b0e2a1cc42c981c7001a04c48778ba107fe12fa5cbc3c114e30fb41f18b9683971c6437381cb091629c49398b9d0a32472c8d58baf0926) (ReplayFast.packedGroup 6 0x20ac3af9227243204c45c3415d9f4e1ba483280850dce1b940ae84b5091629f489187a9238512d625a815d0be21d1c5c645f1896a05745c480bf14ea2cac0428fa70dce1b94374817b0be229f48e08b91011e1cfc415875f0ede1ebc3d48b831fea2e1c04e828d1686071c32291dd138a08a421a800906ce0da4172866b027215ec40a47a997222cac37386ab0d460efc53f45f1896a05745c48b2b010a1b9c35586a30946129c5c186130be22e420aec4b50dce1b940ae848b0f5229f455c925f1fea14648fa90d305924382869c6e724cd2ae6373848b1f4e1644042812f0dca1ba41df849d21722ecc22692411f1e13241468a71232626aa3d4c6e70dca1ea481e8bbb093a12648e790d28f53122c53e415d82f212d40ae8ab914fa4704047874110321e943ab87a9166e49c40ae84b5157205e453e91c1011e1d0440c87a50eae1ea459b86e70afa0b247ca90ca8f5329e492e87a89573021437386ab0d46129425784b324ca072c59a8a7f8c2617c20aecab914fa48440bc84b5157229f48e0808f010a1b9c37286e902ba0efc7fa8a7f22760b8c88d89c4a2773e9c561c70117622d4405f8adc94ff05e4047873f10561ebc3b7875f010a2ecc92d903b017e0b8c0e3842f086204ec113845300ca05641248083158505768e080850dce1aac351861321a605742f8c5f3149d057639f882b0ede1d7c0bc80850dce1b943748a7f24b60b8c0e389c5027604fc11389c3018a032c06482490cca17c440a8ad902ba424c5614ab9896a2ae489d90d309462ec43808bb2a2771aac35183bf0c26484404286e70dd242b42f9831d138542b691c8bb2a0e710bc4e28b8b827604fc21886430c8e2c462bd80cb0192205255cc09b02f212d425684a709622e9c59a8b9f06c60a1c047874110321e941e486e5221912d65888ab9165612d47d386e720e6164453e859323822e2c1f4913b162941ce04284af096612ac5c18b91170e17cc1b1922725122e863d18b9390561eba55ccab91623122c2478493091a29f481d4ab982f212d40428fa70dce1b945888a7d2382023c39f8741105620643af876f0f5e1e943ab8b15157229e49388ff50a320b248fc90ad01762b76146809c95731b9c7d38a7d02f2023c3a088190f4a2c5439f882b0f5e1dbc3af873d10521eec2c885930dca2cbc5d28ba107fe12fc2298ab9089a2e7255cc08515ba116c8ee8ab923162d1a58ac3e90f512c460bc84b5095e12cc25591c1011e1d0440c87a516222cbc9278b32962305e4047873f10561ebc3b7873d10521cc425584af0136021437286e916220fa45368b9d162a10d42188645000a2e4a588c179011e1cfc41587af0ede1d7c25984af095602145888b9d162a2b742184b1182f2023c3a088190f4a1cfc415875f010a2c441718bb9a40e04fa588c179011e1d0440c87a524b642b42f9917b244e481225ac4b7010a1b9c37284b517722edc5888b8d16562e0c0bd8ff5170e29f48e08b91011e1cfc415875f0f5e4a1c9444bb78dce1b94248848d21352c465dc84b514fa470486992110dca1b9c7fa8179011e1cfc41587af010a2c441ff915b20e64a3c5db515b82f2023c39f882b0ebe0214004813f05c6487c92d4b118dca1b9c7fa873f10561ebc3af873d10521c9c0bc808516224a2c171813b027e0564000804f021e456c947d1dd2509456e7d3915b16fd4a2e37286e71fea41ce39f882b0f5e0214839925a96231cfc415875f0e7a20a43938179010a3e9c0028009009e04fc09c810f04160b8c0ac8b1122b702ec8ad4bb9896a021437386e50136122c5dc8b8d14ea2e0c0bd8ff509622e1c8e08b91011e1cf439f882910561cc43af876f0f5e4a24002800900160d9c1b4813f25162d0c1728645045210d4335928d88ae2052945c6e50dd2462c1218ab70492116c0355289a3ba10c45a1845b23162ada943c6e50dce3fd45c380850de20d6c004835f02722e04109820b02b22e3c58984090bca01148a88485076d4a163808baaa0e71c045d58b510862462c22d8ac0977312d40428bb9091605e48e0808f1736434c908907307fe487e3808bb497371cfc415876f0ebe05e481d925b085e2e6a908cb3923771c0459e5073a37641ca5cdc73f10561ebc3af817909160254042903b24b610c4171845308aa116c09d8b9b158605648e8c03f00fd41ce37286e71fea1cfc41587af010a1ba4839925b05c60f3c4d550738916026c042870120e62eac8ee8b50a3771cfc415875f0e7a20a43938179012a02147d380050012013c09f8139021e082c17181591622456e1a881b6a1a72e8c3808ba4977305e4245809b0dca1ba425684b1173a2cbc143808f0e7a1cfc414882b0e621d7c3b787af162a10c4002842f17272d1c8c58243157209240354b15850e0254229845508b62e4c55c918b007e2d1c8dd808095bb05e42178b47041645ec58a44b5891e0fa425a8a7d23822ee45c6817b15b92ee625a8a7d23820fa4247817915bb023c3a088190f4a1ea61df83c1078e0d6c1b1927d21a62eba25ac3e9091e12d45c68b2b02f61ea45c891c10be647423d4c09b091e021437284ad170e0d8c3d4910d244d1ea63d187a5105620643d787410862023c22d82810e332adc8c58b42896b123c1df84b702f21c648e084b5011e1d0440c87a50e7e20ac3af873d10521eec3938179012a)))) (q (q (ReplayFast.packedGroup 6 0x324098c20f208d0326098815d01920b9484581f724363e9c3748643210e2cfa321c6e50dce3fd45b0808514a10b960648131010a1b9c37482e5229a47ac3d48179011e1d0440c87570c861c044e3845905c649da321c0c905ca453404281310f5204bc32342e5819204c4042864305ca05e40bb90590be10b96172844701924704047874110321d5c172813114ee1c041079271167129de06482e5041e2cf23d4c6e70dca2e445c18b431fea2c42323d1931571190e35586a314fe2e92172c15d019204c40428b5916ba2dac3d4914d01972c8c58e8519234103267d386e9243a04c40ae80850dce1b9437482e5162a45348e391c9096612b425885f114ee2e745c18b47011e0b8c39f89c51056190c323875f0ede1ebc217813f0862032c064928ca0b314645724b1582620b9458a815d0dca41648928b2aa0b32ee409882e5162a1b94345829924512c562588b7085cb05743728b5d096246ac8928b228263021435586a3077e04c4172908b03ee29fe3098a7885cb04c417283e9010a3e9c3738a7f02f217c45c8859114f2164c9394a7f826229fc8a691eb010a0b941f486e70dca023c39e873f105220ac3dd87af162a2e445a18367098247a45c34b15826229fc8a691eb011e1cf441487bb05ca0fa47d38b1517730b8c55c4b158dce2d5426187010b2616445a84a7f82620b941df80850d561a8c8e08613162a29fc0474b158e8220643d28b1497372d645b58b1d8e022d9a098c2e50dca47fc0ae82e5238e04c40bc928282630fa409881cb157212d61718447841e2caa0e5c15d235a023c3a088190f4a1cfc415875f044602148be8bb8826305740e58131240609ec595413183960b94372808f2452485414c91b10261072e0ae8b59167e48540e542e5810a1b9c37284b5229a0b94845844702f217c45c88b4309562c465c38a518c8a2942223c085096a4534172908b23d60fa437386e5011e1d0440c87a5088e2ae41718b9114a219f41e34ab9810a26b637386e9138d1ea637386e922fa271a223c6e70dca2d0c5aa8a510e0219f45a8922709562d2a172c09b1f4e1ba425987a901363e9c3748331095a057417291ad011e1d0440c87a507d2111c9228b8685cb12b425a914d07d20b9225ac3bf010a1aac35184b50c2626b453fc179172229e637386e514a2293e33e8a4e935b026c7d386e90662057425a8a7f14f2088c04783bf0d461aac309808515722c441078b3916562cf425582e324a226b2588c3bf0d461aac30986e70dd22c8c8be8b6b0be6270a55cc15d1572083c8dd8b2a95732d643808b6a94ff47048c481f694f30574372809b0dd212d491582470032023c39e8741105220643dd87a514f248049308bae94f30fa437386e524ad12d604d8fa70dd212cc25a87a9866217c225ac7a9096929d639388290f420f023d4cfa70136416225ac4ad02ba49ec0e5c3e902ba480c0e542e582ba2cfc5a1827d0397111c047415d9f4e05748a6828f0396122c17284b522061ea45c88499247e115a3d4d03d010a3e9c22c924d24bd12d6172848b051e0efc24a8457248229f485c4457a1de2e9a172c48b091e124c246903b235643bc5ce41cb85ca072c0bc906924fe17c20e5c15d051e3e9c374833108ae0b940ae828f229a02147d381cb220647cc047874110321d5c3d48a7509691ea691f8b888a9b46fc5aa41cb839615343d48a7914f71c0422c4a799712128c5c147a98a9a2ecc2518ba48a9b129c2588b9e88af05741478fa70dd20cc4172815d051e45340428fa70f52440c8f5808f0e7e1d0441588190f5e1e9453c8a7b08ae0da48778b110a9a0d8c1b3926a94f7057414782e50f52440c7d38a758e02027405f8bb28f530b940ae914d0f5229d48f5808f14f62e242528b8c94f71cfc41587af05ca29d40ae914d010a434c1b484a5095649941b38ba694eb12cc2538bb08f530b940ae828f229a02147d387a923d6023c39f882b0f5e29d453ccb4317122e449208367170d29d62be82e50e0242b23d4c6e70dca1ba425684a7174e2e2453d8b4d06c60a0c171808f138a1cfc321864710561d7c3d7813f0f5204ea25ac28f229a02147d386e70dca1ba422c8a7921de49dc17189c50c8a49345ce44598dce1b943748ba316a22eec7fa82e3237a2eaa22bc74110321e9439f882b0ebe05740428fa721de0f04588800923f50da60428bbb16a22c741b38baa85cb0b940ae828f1f4e42ba172c15d051e3e9c374833105c90d9e1b191dc85cb29fc17281790be212bc5c142e594fe05748a684b523d6021437386e50dd2023c39f882b0f5e2ae453a8b4317062e447fa8b870c8a4a244e2843506ce0da4172845708b2205255cc15d229a12d48f5808f14fe021437386e917361c0455c82e3138d2ae65a884af168d29fe25a815d010a0fa455c81790be22e442558b8706c64a2453f87b0957305748a684b523d62ae2869d14d16a212ac588c74110321e948a6927516952ae61f4815d011e1d0453fc8190f4a0a3c10285ef078d12d60ae914d010a1b9c37286e9096612b425885f1096a2e0c53b8b47173a0b8c14189c5011e190c323873f10561d7c3b787af027604fc21787a9962210c22f8c17902f62e3225ac5f1011e12d43d4828316dd1ea60ae914d096a2d022f8c4b5095a0fa42238b6e896b02548b4815c82631d0440c87a50e7e) (ReplayFast.packedGroup 6 0x4ea098c085095a04c459987a9160504c604284b302ba122c1498fa70dce1b94374813102ae005412389fb050629361438b2093f70d8c1f48457138641c2098c08509660574245845713860a4c3728af5050e04c24e1c0851f4e02840548abd21062c124d7d1e715a926b60428fa70dce1ba458089ab82ae00548a247a9a086190a323c3e914ea013a25ad0750e4d115e2538a7c83ef02147d386e70dca1ba457e81f716850d9e0428fa70dce1b943748b01168e07de853815682bb05f40c08aef20862c1a09dc6e502634434064c71f244d02167d386e70dca0214064809f014e02a4098813b245e2d8c85591ed02ba07dc845864716462d7425187a9167e1914025821306ce27ea0aec29f222104ee8348131819202a4053813108ae3e9c04280c9014e028405481310276027c0ae92590946129489e415d82ba3e9c04280c9014e02840548131027612d455b8b91165642ac5c386450cfe05740988b911f4e021406480a7014202a409d8ab721562e1c32286e70dca012c10989fb081a2e3a33fcb2b17221b9c35586a30dca184c5c185f3149912d60ae82231f4e021406480a7014202a4098813b0dce12d41df867f0e023e5422c467f896a05741718131167a3e9c04280c9014e0284054813102761b9c374804b042626ac2068bbc896b1ba4373808502ba0b8c09886ab0d46184c4e181310dce021437286e9138a19f40fd8b3c82bb032405380a90262057422bd2171735057606480a1015204c486c871902ba45341b4c54d16a1057606480a1015243640988b2d1f4e2b0c7d380850192029c05080a9026204ec35586a3094629fa09dc6e70d561a8c37286e916c62e245d98b9705c61c044e28bb10c8a19f45d389c31fea12ac22b86128263032405480a7013e3e9c09d84a714fa04c45ac82e3013a0a74591815d16ba032405380850dce1ba4025821313560d9e2068b6882bb04ec2538a7d077e032405380a9242e44f209dc0c90152029c04f8fa716c60a4c04e80cb896612c489e40c982ba032c064813b03ee422c1b3820f21c104ee06480cb09164412064c0cb010a1b9c37286e9027626b481e836901920b8c4e2867f0969032606589ad207a032437386e522462e445c68ff5093a497a4d6c0cb135a0a7437290fa935b26bc3738f9514ee48b44d64a77819626b410790de94e7093448349af8276032c24580c90dce1b945c491c7166a26bc5cf8ff5174e125c16490ca935f032c24591c70192125424d8ba7135e2ec24d6c0cb0916471c0ae8b5901922d8c09d80cb0dce26b417284971f2a2d9a4e3c31b236d26b606580c902ba125424d8b61135e2d9a09dc0cb0dce04ec81e83690e8e127424c8f950dce1b9484d47478dce12d67ca8bba86d3032c81e80c90dce1b945d98bb1093a126492f8ff5174d0d9e8508b6a8277032c09d836721e2125c92a8b5086cf126c929923316a104ee245920c82632d8c59f82992389032e065813b211604c20e5c09b066104ee06580c902ba021437386e50e8e072c8a691c9011e1cfc415875f0ede1ebc09d836906ce12d45c48b9117063fd45c3864523ba10d4004800b08a604e411481590492093455b89258166020a1b3c369027603243a380cb02ba072c8a691c9011e1cfc41587af0e7a20a439880850dce1b944928b8917220d9c5c390ab0942491c55b492597720da225ac2e313590da609d80c90e8e032c0ae81cb229a4724047874110321d5c5a1836916aa021493b8a7a86d3072c8a680c9169a2d0c09d8b550e8e032c0ae91c9011e1cfc41587af0dce3e543808368827703243a380cb02ba072c8a691c9011e1cfc415876f0ebe1b9414e84b502762e24253868f0c02086c5c7413b853a032404282e3027e04ec00380c502b2089c124824d0496489456a8abd1636471c020809500f912d614e914d0dca2d34253868f0c02086c5a94447a1c62cf20e5c0cb088e12d4064874703964704047874110321d5c4928b3d24e2294225ac1cb01960efc4e384b50d461aac309815d010a1b9c37286e9138a270c33e923c938f03240e587472382023c3a088190f4a032c4928b3d1642271c59b4a518e022ce24e3c09b24d1249610780ca839703240e5874782f21d1c2f841cb924a072c0ae91ad01960214047873f10561d7c3b7820f16560b8c09f813b000e05641138249049a092c55890c71615249606581cb241e48a20e5c0cb01924222065c0c902ba02147d386e70dca2d8c06581cb16d6191c5ae82e509461ea45288b3e8f530a5c8e24647a1162c8c5b586f30dce1aac35186f10dca1ba41df85f30c2629344e1820b0c8e088c322822516c2249485582708c8f2cfc14b90768397032c18a80c902ba2d8c33d84a72145032e0ae808516b205e43238b6b0516023c39f882b0ebe1dbc3d781cb16ba0b94065914d23a62cfa065cb5901962daa0e5c15d16b205e43238b6b0516023c3a088190f4a03243d4914d03951ea65b58b631736129459b464782ba03245b184a7238e03240ae8b63094e2d640bc8a73010a1b9c37286e92406023c39f882b0ebe1dbc3d7864705ca483459f917d20e5191e0ae8b5902f203245b1920f03972cfc0e583ed16c903260ae86e70dca0324245848f092612345db903b1752441417286471fea14648e58b868c8f123c5b8464385922ba2172c6e70dca427a064c2e52116)) (q (ReplayFast.packedGroup 6 0xb340fb8367210641ec5be81ed21a90c7e407874e83ef4404064413b81923e9c374908701923e9c374921d027504c683480c9810a3e9c37386e50dd203240988afd2252410c0ab84df002a005c06080cf03ee2e1c7fa8451089e2e0c04d848b095a12842558453048e47ac5c6817f135e023a0fbc08502622bf437386e91f4e055c00a82cd03ee2cac8a68b430c8a3d945c842e58966471a0fbc0c9246e04c606480851f4e1b9c37281311fea111c8a681f70e8e0b94043808d02ba12ac2c8927d089a0cac1ad836d08a6410c5808a710b460f0458287a11f5a26b2172c6e50dce3fd40428fa70d461ba435682e5063e2c02172c6e50dce3fd47d386a30dd21ab44d582e510fd26be39e8741105220643dd8757135a26bc57549ad87d2130243fc08510fd26ae042904310ff2be458480a7093a023c39e8741105220643dd87a510fe452c93e487f810a2c2424e8af9014e12849248b048e8f12b48e34447819204c437286e71fea3e9c35186e90d5a0b1c18fd04305cb055c00b8451095614a2098c085059a04c4172914d0276410c53b813105ca453409d86e70dd23e9c0ab80cf0182032426f904323520c7c2238ae915a6044482e808f09162ea481e8ba71f2a2eaa223c13105ca453409d86e70dd23e9c0ab80cf0182032426f90432352111c0478497093212349338bba888f0214166914d13a10b9618f80c9010a3e9c37386f10dd20b1c821906302ae033c172817d02ba2b9c57484af0b223e5484181a715d612145558aed08b62b1443f42e581920c7c22391a705c9111e09891c101920b1c22389ab092e12642468747176526ae89082491f4e418c0ac84df2086023c39e88290e6226ac1078ac700ce2ac412d910893572b841648b22888f410c22389ac863f04c40648085059a0c7c8a6813b2086137c53b91a902761b9c3748fa702ae033c0609043077e42e404282cd1356023c4e8c74110321d5c4e189d10c8a479c56c49d1a3ce2b224e1c9fb15e126ae5748ad30222417a1b3cb61167e19145b5431f819204c48e0831f0d46410c1df90f4863f0efc35186ab0c2642e40428b0916062bd42f98367063e27421b3c08515f2029c55741318262471c064813106ce26ac5918b2f138617fc10d8b3a935703241639043041e26aa4e1c6e50d0d26ae06491a086cf0efc1b390430655137e7d39083245d0d9e09891c701920b1e0428af9041e2bd20fbd1ad23922cfa098c0c9096604c482186a30d5a12c42944131810a12cc0ae84a7138612c42458af916062c14580827d24dd032604282cd1f4e1b9c37286e90262032457e91291722055c88e8017019e2b3c08881f7050a19145c38ff508a22e0c24584a10956270c5c48b8d07d205fc82041f7819207dc1468b4281933e9c06482c7051e42ba163c0c9010a3e9c37386e50dd20b1c1b38ff508a22c0400b815686cf04c40648085059a3e9c1b39043215e0a344d68a7b1696111e8218085059a191489342c7826203240428fa70dce1b943748447084a113422884530032005c1ad836d204a2bfc5848af51efa00941f1849d07921e843d1882910561e5c38a838d0716458c04282cd0cc216bc5378af7038e0034109820b058e137c8274447877e04c435186ad06ce410c292413b810a477a064c0c90276026c098914d088e1d6637386e91f4e26aa223c085059a3e9c5828b092482427209dc0850192111c04d81311f4e1b9c37286e902761d648218157002a091c53f8ff524822e7a3accb0509462c02223c09b010a0b347d386e70dca1ba4252926509562c145d381570c8a00541238b4c82771a8c1df80c9013602147d386ad088e490409d44478262026c7d386e70dca1ba41b3904302ae00541238a7e86cf02141668b0915ea1d6484e40c9826202147d386e70dd203241b3815d14da45348d489ab088d29b604280c906ce057409891c115710d9e04d8085059a3e9c536924d09560d9c3228b9c9573026c7d386e70dca1ba4223904302ae00541238a7f1fea2cbc1648ae694ff02141669127135a29ee32291ca935b2bc4323c2c91679111e054848b0136021416686e70dca1ba45808b091fea4274581917b2316090c5798aad0492023c011845b218201aa064c09b026202141668fa70dce1b9437486472086055c00a80cf048e46a422382010bde26b42558a7707d202a424580c915d22b4c0108111208126b609889ad0c8d111e374809b0dca1b9c7d38157002a091c8218085059a26b4255844714ef05f45788ae913f7191456f4447a352021416689fb0f52111c2f9926293f702a424580c9239526b682191da8f532d542f98b208c8f02a42458085059a2c241458647229a4274255815d2495191e0428b09059a2bd43d4909d0956191a3d4c0850eb345ec1058af28c8f02145848701160d04c67d3829308ae270c0988b89215e02148948afd0dce1ba47d38157019e2b3c088911d091612b42588b8717060d8c32341318dca0a4c3458457010a1a8c35684b309621d64098813b82762c123acc08509622c048218ae7135a0b245974131810a12cc25884ad0d461ab40988b030277410c29441318262453404284b302ba122c22b89c305263e9c37386e90276410c0ab80150182033c10085ef244e03243d38283101e2b7c564875923cd04ee098914d010a12cc0ae848b08ae270c1498af70506) (q (ReplayFast.packedGroup 6 0x1ba413889c30c86093405189071212152c2168b39011e071c8cc49c3810a1b9c3748fa314e62a024dcc2e3017a1b9c7ca80850de61bc437486ad151e2d9c2a58459025617c41368b0f120e093c55a80330102424c02b8f910f022b2c5ad8b6509fa26e243fc6e71f2a480c0bc8085151a2cfc5a884970a96116443f89af80663f0243fc085151a04ac3738f9516a202f455980a3011e1d0c40787e510fe06e42c9858290ff42f47e047458e86023a38cc54b138d04d606581350e322c84171874500663f04594474596462c8459a86f30de21ba413884851562116c12689048e33032c09a920302f21b9c33f84b30b221c64019887f05c6071c4e18249135e089c7e087750fce1d145ba89d1891a43724e1c033016a1aac35186f10dca42fc04081a70902015c20b840b0c1e1a1a4d7cfc116ad21fe9018179167e2d345a780ab10fd1c6625986e70b22164c2be92030de61bc437286e904e212144d782e30e322d8c55e824d1212241c3a0c42b12091c660bc848d13862ad455f80ab011e0b243a08aab10321c6486449c3891a0b8c05a81790dd2029422d808f0592241439e824d049e20a45708b0f0f76047c01b84bf07b6015a4d7d20302f22cfc5598b4d169e028c43fc48d011e47843a08b4710321c661b183e520d919fe901817903ee19fc17181c710fe2ec4246871890ff07dc019854b0f533f0422c4719816a2d9c055808f0e7e20ac3af876f044e1c5612490bf2126056456b80c5026d19fe0198b510c8f152c22c8429825643ca0fbc6f30dce1bc43748271090a07dc171864308522d8c5d8824d0a96241a321c6f30de209c437386e9156a2b042a5890721aa11642f8c0371f81116637986ef06b2271a214c6e70dd2116c48289b1049a152c5b341f78dce1ba45598b51169a152c33f4135a40605e40428a8b153a2a3454780ab091a0b8c0e3808f0e7e20ac3af876f044e0924126824b15022a2401e9093015e2a0c03e80c502b204da065c6a30d5a032c09a91b90afa06142914135826a02145498b6f02560d4416a413583ee2ccc09a864283ef032c0c481f6858f19148cd41f78d4604d421482c7077e032c0ba80970d561b94374845922f6462c1218247049200640fb89ab14da182c7c941f78d561a8c0fb8a6d0c16191a214d1b501950b1e065818923b204d60c280cb81962bd457e887f0196021454386e9026a1b941468247058e2bea065c0cb0dd204d4372828d048e0044042842915262e4405b809d0be20efc92689d123de29e22f8c135044610a438c917b162600a459580cb22462e445c386e90dca0a3412381c317060d8c2f985f115ca031c006871510561e8c85445f1810a2a4c09a86e90dca0a341238015149910a606586e9026a1b9414682430492462c8bd8179085226bc2f889c28c8f1ea432389ad14f129b605b801114d7104402c49d1816e0f4402c49c3810a07dc54d49af817e128c04e45f1826a1ba4372828d048e10a400880b7013a0f3c02c41f7810a2a9424c81f6858f02dc163442982f2032c09a828d0be229ac4fd91cb231645ec14686e50dd2090c124824702f2274435186ab0c26070c11189af0852270c594442985922bac555831d085126be5788bb3165a46bc5d280c7135d29ae0bc86a30d5a17c429449d1a172021454d81f713f627422f8c0cb21721ba409a86e5051a091c00a82430492462c8bd913d13f617c4526c11f021927ee05f84a5013927460428aa5139f1c0455040cb826a032c372828d0d1526be1b1802908b60294035800d23e21cd23d4c6f1090a1b9c37491f715d62aac33fc45b063a26c22f8c08503ee2a6a163c01121cd07de0428a8b153a2a2454082870052116c052815da30a01aa09ac6ab0d461b9437481f702ba477c0bc81770be22e1c5958b4317222b9428c86450c262e0c33f85f3026a273a0aec2c715fa40e40ae42c7a07217c20fbc08503ee0b1c8ef87a9135e2a4c5b789c3816e0d4409581b7217a01524d7d1cb05c61b9437489c3167a191418d89af1651270e17186e50dd20b244e18ae3063626be1a889a488b326b422c89c70e020d445bf49ad8a9647dc1648b3891770c6c45d49ab810a2a2c1648a848f5307dc3d4487f85922b6a163c1f7058e12c414987af016e02723d7c08515162a141648a928f53449c5a142c78d461ab481c852883ef07dc16391df0e8e137e08f84de8f4319144e94747810a1b9c35586a30dca1ba45458a9315362a941718645138a3e8c28c861323ae2a5a26fc10d001e4452217c7af0ede1d7c2a5808515162a4c53581c705c610bc5c5822c858f032c53e41f783ee02143738a8d16960b1c5aa8499023e153404784df06d115365a58b5509321d0440c87a50a9a1d1c5a844df9f2a137c5a6474f823601523a3c519168e0d8c3d483c8858f0214546811f14fa2d2c22b8b4d091a021454681f7096612c4163808f09bf02945598447806643ca163cb4b168e0d8c57b8b510a9612340428a8d0e7e20ac3d7843108aa116c5a28ab3007243ca0fbc1f705060a0459541f7949a2d0a0e5cb730277152c5bc413185260ae2064c227000e071c09f8b330a962ce2042c6e91f4e032484280c91f4e1b9c37286e9010a04c40ab801703961142098c131058d02160648fa70dce1b94374813b02ae005485286e70dd204ec7d38157001e005409880c9010a) (ReplayFast.packedGroup 6 0x42f401c824b159e2adc1e88b8085bf021454980b5229a1bcc37891370e3209cc01982c780aa04ac5b741cb88ae0324172832b05be072c1638b7e83970a744e3911303950b7e05a869b0d461bbc095805d00aa42f40dd81b705be062436d84190b510cae17280b501920cac37986ef06b204ac02e805500221a6c35186ef05b6406c10142e588ae0b8c19580c9229a021437986e70de21ba4547845909720b944cf82a7120e09b4323c1cd1ec90b9604282e51f4512e60648f65002212e222cc0851536116455244b9a29a12e40578085151e1bcc37386f10dd20a747b281cd151209b4125807d120e06647e58fa2897302145478a9b0de61b9c37886e50dd209c454089c3049a3e544848907090a1d0222bc0c9229a0cac5a08085151a02d45a58b3f0de61bc409585f100aa09b401a8033217a00e45648ab321aa2d141e8c48702b6117444e432b8192453437986f10176115c25c8647226e1c64139803300aa04ac5bf832b058f0b1c5b9432b8192453432386f3226e1bc438c82730066445405d8055051e081402c819d24b20f441954719817619fe14782b68c8f02ec147871d057112e605d80c9229a021454684b90066191a25cc0c9229a44dc05d828f0de61bc438c80c9229a0d445a0445781760324042845715360da401984b900a9115e06481f70cfe115c1b48033222a0caa38cc27305650da605d828f229a1bcc378913706d11c560c2809c8b0300641dd445785c607dc22b8581010a2a5c38a836303ee021454b8457153a1c6455183e705c60a0c05d828f0d361b9c35586f10dca1ba438e82b322aa092454485e9038a45cc3b888190f4a0f0c2f7868f09663e8c30d89c08e3b02141a88a908e330a3c37286010d111c560428457153a02ec37386f10dd22a04242845b13623e8c0c484b324b119fe22b80c9051e453404286f1151a2d3433f8011006a00dc01990bd205e00e41008ac9161a12145598b450c02116c0ad8b530b9a233a33fc085229a2a3405d864780aa04ac5a0464387a614922c0c495091a2e7a2a6c08f0e86203c3f2858286d309cc15b4367a1d208b20fbc4b12355032606480cb15ea2bec57c8085150e17c41048af28193032c0648b2b03ee2dba156c0391f2107de5ac8085152617c41048b12826b00dc02c40c9819602143738179240604d406481891f2a07dc54d8b3316c22ebc5d384930156023c39e88290f760d9c25c80b5036e06fc85e859305590d9e5b0808515361bcc377854d06b107de09a80cb019207dc18d86e9063a269a163c6e50dd20b8c16342ad80ae0f6c26141f78dde1b9c7ca81790de60ccc1ac8369055a07dc1b3812b088e17c409580b50de61bc437286e90c850d9e04286e50dd22a2c38e8249048a073c87542ada4061bbc379835906d21bc4374836708b217c413682ad16422c2c171824b12150ab63738f9508b217c4095833302f2111c86a82ad04122c6a22cc0850dca1ba454682e30f410d9e37286e906ce45f44e94429895e184a1b4c085154a10a45b540c9826a03249428bae8193032404284590e322a845bc80b50dca1ba409585f106d2015222cc135019216045a882e3063611622c0c7190193032c04286f30dde0d640648a9b16662d842a6c5f104122c62064c6ef01961bcc1ac81350192153432389af0b01191e37986f10dca1ba409d80930b0204ac2f8864384ea091400880548b0302144e7454d83ee021455284298be210a20fbc0850dca1ba454780b5025617c40fb8369802200cc8b3824483ef021402a8a8e81931bbc06586f306b204d42c0864703ee032452841f78dde032c37983590de202440c2819903ee26ac2f8826d217d032606581350b02191c24c854d019226bc4d540c98932153409a80cb0dce1b9437483690e8e0b8c322867f019227122a6c0cb0b0204d4901817903ee190c55980a30a9a023a323c0850de61b9c37886e9154a2d548c98bbb0be2152c1368b1f0496241a2c0c085151e2c8c59f89b90cfd10a62148b3c88b31b9c37286e9133e26942a58645177510a61048b1e82771bcc37886e50dd241e412141358196021437986f10dca1ba409a82990486091c00881cf04ea116409d8a9b08522dca22cc6e5026a0a6487e413b8de21bcc06586e5026a0a643748243048e073c13a80af0022027425985810c8e10a409d84588c8f1ba414c86e5048e073c04290eb151516060428a8f0c8e2d9a09ac6e5026a10be04c881683ef032c89386430f5e26e40fb41358196480c0bc8085026a2a6c5998b4b038e0b8c21780331f822dca25cc12b16e510be5a58b61010a2a6c37986e70de21ba41388abb049a028c48382270ede20ac39f808f0b022eac7ca8ba7090a123c4828b9d0972117c481840b172904d606586e7026a3e5443f89b90c8610bc01987a9019300cc4dc82e3017a1b9c7ca920302f2152c064882b0e7e1c54047875f05560b8c05e86e71f2a1b9437489a5085626b44cd811f21ae015a3afc0bd0dce3e5437986a30dde1ab41ac812b20a11c563738f95176a1a6c37286e90d5a12542168427174626dc207847b1fca2e642868ad709fa26fa064c75f0ede1c54064442f8dce3e54065920302f2021454587af1f462a840e38459092e10bc090882b0e7e023c1718179021a030409f8763101e1dcc15482268c870b8c065920302f21bcc37386f10dca))))) (q (q (q (ReplayFast.packedGroup 6 0x138a417c411026920ae26b87e509a51ebe01d816d0f5d138e062875c89c3138427145218a42148a414c3731fb91d76141875c904302a492148198d7e3faa409c0411fe120463748ffc901f02ec7dc45d58d7617522ebc6bb0bad141635e85048a071af428145018d7a140227fc6bd09fd176635d85d88ba31aec2e845d38d76174a405c6bf1f9d1ffe41087fe8eff20843bf476b90421daa3fcc8210ff12026418882e8f6b20c43da476990621da238bc8190e2d1f3e40c87ce8e9b20643a647f1905247323d6c82910151e5641487ac8f271e543c947898f2a1e223f7c7f10fdd1f6e3f887da8f971fc43e547b98fe21ee2400c81310111fee40988008f6f204c3db47ab90261eaa3f4c8130ff51e2e3c587e88fa71e2c3e947c38f161f0a3cfc78b0f3d1f9e3f388108fa3203c3e8479990561e62376c8390dd920d641b86ec905f20bc3764833906a1bb238dc8330dd9003638d800c8e2f1c5c0064a77830e43e2539c6c5203929c636390208dc71afc3714a6f8d7e3f12536c0411fed294635f8fc6949b01147d949d381723e324e8c0bd1f7517a636085e88caf1b9432b42ff8dd20bfa36dc6bf0db5142e361850a8ac31b9c2b0465b8dca196a2b1c6e70ac5159637385648abf1b9c2af45e78d82179a2f6c6c10bd917ae36085ea8a1f1b0c28745098d861422286c6c30a19196637286588cbb1b9432e46558dca195236ec6bf0db91b8635f86e08dbf1afc36f43058dd20c12180c6e906010bf637482fc8acf1b9c2b349cf884a07da4e3c08521c9271608e918e938700dc7da49c181723ef24dfc085154926e60428a9e936f021454e49b1810a2a6a4d6c085152d26ae0428a94934b02145474943810a2a32484c08515151e960428a888f4302145414719810a2a0222bc08515450cce22b83331ce63aac0e38deb1d8e09ec3b18d590e3234243bac0a3049a009c0ad91588e330d6438c47658ce61bfa1acc03322290cce22b87a106660d646ef8e571d3a33d40bc828705c6071c11687750fce1d943d28ebb120f0614090810c86b30d6443f4459841e311a1acc359102e37521acc763030a09f40bc82e308b2241c1ac810c920f09f40e380c10eba083c482cbe702b62f3222ccce51a720934062815b0456116409b4763830a046482a433388ae0ccc6ef8e571d3a0a1c0e38ebb030a0484086800f0182035c182876286671e84199887f90fe311a481c5c50035227638786fe90ff083c72443338f42115c199887f06b304841ac487f838e061413e810d001e030406b83050ec6205e1078c108fcb11f47d247af815e01fc03e81b70f5e19dc186826c8ec702bc171875d02b201fc03e81b9036e19dc386830d0dfe1a7432d894286671e8422b8c391baa0ccc0908e6686670b8c0bc8185015e09f408680c106661f947334333830a0ccc0db8159026e1d8c4078773054e08aa3f2c0c1001e00541718179166202bc13e821b042a3a3c70087af02b205c409b8763101e1dcc1158249010207c433985dd0dfe196c1aa89ec8f5f02bc03f807d037206dc33b82671f3d1ea60c28a4c8f4b0304066813702b6352a3d0c4df08ad1dbe33b826c89bf061426f475f849a092c66d475d82f20b8c34dc69b026d1c76386830d1ee5115e22b871d1ce63b1c10487579c6200dc3a7cfc11de91c7638e8e570592369a38ec71d0eae1d3a3acc2c91b3d1d5e1648db10be208246c4474f84fa39246ea8d9319ca05e417180c7049a08ac3ba87e70eca04dc0ad8d390e8f02d4399c035024a015238ec7330e391d0e0198fc11d451d0601980ad21211cf60198fc11bcd1cce16489af1b611c766ea8033015a42446c980c702f2392417180ad04fa1c740ac91310e851c766c980c702f20b8c13e81370ec6203c3b9822d065607142f88e0088af1c7439e84571cae392461c8dd51b260b8c0bc80c70e8204dc0ac827d015e1ccc3a1c22d0456071412490c51c011d06171827d0ec6203c3b9822d0456070c0e28249212a380239fc15902da04dc0628d188e7b1c7422b8e571c9230e46ea8d9319ca09f41718179018e093411587338ee220643ab8107022a3a3238ece730e333b1c1078c748d37116411644b98b2213b42b24459a2c21d8a22bc2c91b4e083c5ff43d1817a134a1b4cebb06b3083c633432b9cce0b361648db083ef41a404741cb806e3fe20aec0350e9d0326414875c811f023c5b980c9011e2dba064c0c9011e060c09782cd02ba453437386e902ae00540ff829d03950576064904302ba023e0fb80c9010a1b9c374818302ae003c7e08a9b1526060c831816302b2420c82180850dce2a3c54290ed15022a0c13e817d004e0cac033873310561cfc4e8808f153a125c7ca8aa086570214124824d22422a32172c273058f02c415c41f783ee1d6406441f78dce1ba4064818302ae003c05d808503ee0b1c54941f78dce1ba40c18157001e410c0fb815d82ba2b8a16fc085152107de05d8fbf1355072e5a0864516fd05761648b28819303248a681cb1606477c0fb8b01092a0b7c57c8afd15f6021454380b5229a2bdc141812b0be20154579800f003a00cc01c824b22722ab457f8adb014611740be815c85bf072c0648085150e02dc1b4803300aa04ac57d41cb83962dbc0e580c905be2d640428a93016a45345a18b870de61bc409585f100aa2c4c13680350066) (ReplayFast.packedGroup 6 0x9a405d8aed01362b7c1594aed8176134a575c0070e92031441880e703860e040f680451cf92ba66ea8ad919ca09a40ac815b1a7202ec7338351024e06dc04b8fb095cb168c0de4adf86a21d8c1954ad995ca09a40588e491baa2b640b68d3915be39cc573c291068a0ae256fc0c515be1d72572c15915b320e461c82691cce39246ea8b3316620d445718e8b01522b648158e7295b3454470081c505060b8c11687710e562b62571c0b1101e0aec2d3826304ca1bfa56cd1511c02008c0278ad9152a3a2a570c195064d001e171828301921db456d800704590d1e1a386fe95bf070c0e291fd1c012b6e1718179026d2b661ed80b116662cc41a882b90576026c131882a9073375413488391cce1d1c69c8ce5016e39241a885f11c0207144188e7315af0a4415c4ad5864a02724fdc291032a27ea22cc19508b12b3e272878084df0d741e0426984d209bc75d4a8f808a0ed2137c26904de3a8a541c36f0771248600583c088b30a7c7e5437f8b72196a199c5bf0c1d09be134826f1bcd09a6199826908b20dfc72b4837819204e236bc24f151d0dfe74e8ddf19ea0dfc62b89211a96049c1a081c705022d7c5b0820b0426385c771804122f21b5c36c815902de20dc43f49219242045c76f49218502071c0ad887f0492031400f80a10416084c70b8ee3150604846d38edf02ee2482541c34116be2d845418da7120e0b7400a800f01b2035c36381f10bba1ada541c15b018a05dc76f801f0142248682d8735216e01a4245845312423b7405e8acf09a524861ff91b290ff007c050915886ff3a740e3828119ea17c453b812b1c2e09ac0ac8029049e08a45478771232e029439c8edd00da0ab43a38edf1d9e377c6a581730a1e031427e86fd0e2e248432d837f0b72247240bc45f00d1116643f827b04d20ccc22c8ddb19ae093405188170be229dc6e58159151d116643f833304de2a0c22c4ad382420b52559c72715631d4c5554a83868204ac16a487f9baa2a0c7244269866626bc4d8887f1cae09a462b4aaf803207ca54dc03d15351ebe0e981f284d3377c74e8281038e2d7c0c380af068209a43d78da71a9605dc063811100422ac410582131c2e3b8c01e8aa11566056434d82e1159e2abc4154acf881a104c76b8ecf06ba2b2e0838fdf00192b2625184d0905702bc4154ab1815e0a0476e80a91592013c3938ab10fe12b2676e8ab587fe3b7a43fc9af156a21fa53cc3ff1d691ebe0c387ae84d30d040578187024206dc0b88a7884cf09a413386fe958f0dac1da4ac180320eda55acab5135e083c1378c10956b2a0c6ea4ab189222ac40ca8ee09563122c249809d053e3b92543c7f12445293614f868c912b13f407347759ffe07b21b4c12900a90aae083919d027109be5418333055608441078209038e09bc3a3836906821d7e09382d484df09e41378d010eea354a137c2790ebe08a48cb873904de02ac0518895179a336c4e08d0c84df09bc7e085f114ee00745608cda8ebf09343af85f11799225664785f11c750aae1078187015e22541a082ab021e111c0db816d02e22ad45f34895815e084410481c704f20da47138f1100661d1c88a8059138229346a98db108223c3c77f80c502ee3c1c055802f20d50aae0578187041e08240e38341055622540b6886b824e06da155c341015e061c13c808705560aa405582290ee21de4435812b184a2ac4647486b815e111c0db81bf10d6212c4d88a99191e05c43388fa4912b0d040578187041e08240e38279112a04ac09089b1153230945f38bff007a2a840628177158e323c5598159150e2b0e561869a950f02bc01e8be7018a09e414f8ac9045209240408a870cb245b2564c17722612b1e0bb820f158e325c1a0818714f52b1e13c8ac58926417a44ac341015e061c22381b7037e26c454c8c2502e2225437f870905b92b0e1708326958305640334abf8dfe19cc0f74abd957a044408b8dbe957b346408a8d68957712c47cc4a7d814e0ffc53e4ab9953a08b255bc03700a92ad655a8a7917fd2ad60898c90956701fc3f281bc95632a644d8818706821ebc5f380c515622a8444a8fa5037d2ac6090810717fd2abe04d8326955b11f40404aab82ee2a96063810684df2f344828be7004e019a135c26f0dfa09aa543cc9117ce2a1c3378c7f0a1e13f45224aa386d610241dc4aa1807a02bc133817100f92a7e33786fe953b0b841944a6d9fa6175a1a1c26904ce1bfc1a18a808daf204c53680f90bba034c35b86d705b52a6e2f2847b06d60eda54bc0b308f6020254ac3ff1d192a4e1b583b8952319c41384a8f805207148ac4a8ba2ae08a2541c27906662a0c672824d01462a2c61c801f1cce2a340878121024e364c69c8177018e056c033905b0e692a361a082d495171d1c69c815b004e019c398876d0452071470085f11ccd2a2637683718f260cda1b7c37106de1ada543c03d04d211fc0404a8582f61fc244ac03d04d202043378894950702bc199818716662cc441c8c39042a086c7008e671d1e0d043d78a8502e22a0c7468d39007a09a4040847f0cde39f4287916d09fa2482542c341007a02bc03e826904ce2a0e37f8a818db20b5a53fce7d08f63a2a53ec493098129ee14f832e8f5f049c3d74a79a1fe035c7f78328907326bc7334333811e0cca41bc6ff0492178c0f7483182b6)) (q (ReplayFast.packedGroup 6 0xfe453f46d789da16142af45c9819e060c0b1814e86ff0294015845f00d50dd6336837e86cf026c26942cd8b8e240a134c5c90d6d032e148832e8113098c37f408586ee0dd435b400184d220e4000809f010a022462380a901423acc6778b4b1692082c7069151007a138c3af4089810a000404f8839011233bc0528eb31d4617c40958e0d00ba083420c8eb681131d0c042c001107209a406580a1010a2bdc66b40858002032c05080a9013e20e413480851a1602241668d091a02061c1a289c5024e33440db81590dad0b36164876319a1022665e80c5011234241a2829115fd02260e3875d02b20b2439f8831157d021600080cb015220e41348089010a082c849816d04be389c58b8e3b06a22b8a044c00104d20b34044433f85220cfc57f40898196021441c81c70002021c044809f04d2082c1b38ef51aa6389c17180c522a21a6e0ac869a86cf21ac06289af170a0d9c71849af838e0b243ae815922a220c46c4486b95a20d9c695475f8ebe21961ab834f0dfd1d7e0b88fa505720aec04d807b09a91cf625183d88197000441c80cb1822027c39e8cd7014a37d46f385f1025601746e58419041a37da065c00104d20b34065475989ca14223a7c16d15e5138e1328aac859b027c57340cb859a09a406588390002027c271874f0e8e319a3a7c09f15860d440938a9918ea2f343ac82e3014a20c40c28c8f02de06fc1808fa516022192271c0e100be05b43a7875f18cd0b3641c82690002027c1668af11072071c1348001013e0b342718351135e21ac0b983110575138e63a84e317cd21ae04f812b06a2468c0db42cd82b22bd43af82cd1a020d64633475f90621d644d78aec8eb331d41648bfe800320e413480010eb21d7c4358ea294f30a4405d8345056521ae148833f0416084c7068eb722aa2bfc6778eb3003e2bbc6a2886b10fe3ab42f281ef049229e48bb4aef841638341098eb7067e0a448aa8cef15fe3acc6ed815b10fe3ab42f28045052202ec0c382b3064e09747ff81f290d70cfc0ac80bb030e21aa56dc191065d1d7e0008ea300023aac41c875904d2082c3af82c91b3e02ec5a48b4b1c1a2b6c1b3c0b106cd1d660008269188e2bbc1348001188e20e47558ea3135e2c0c70681cb02461d62581c20d1d6e33bc5618d45016e3f04095803900ba3ab420c8eb309063ad4287845f10f713f443d4b018ce20aea000c26915d2000257fc0bf05712bf620483d895f30244193432b8b4606fa000c32b000209a441c8af715f237aa3afc3510ebd2be66f383510176335c14081c7059235e457e883086970d2c37f4af79bce02c4105919f1b95000613480bb000121fe00f83f508be20ae0278777a2ea01a2000c32b10720a040e38269041600040bc87771c623bd41a88831233e056443f8d0880030cac41c820b0502071c134800110563bd4684835115f22bda57ec15910fd2be60ad887f90fe092415d4adf819a047407c482b9072071c16482690656082c000882b15be1d8c3af8db090571cfc4158abf15b70d44418817304ba0aea55fcaf91a0120c60c28afc9057336c4188d2a8e7f33444188d18800302140008b851c623bd41b3c25f007a020439f8367157d1cfe1a982ba80030a040e382e3045a1dc43b990c30e5642348bf82c900021cfa0c9c193021900062458085030a02741498aff02b205c456d8001018a013c1ed816d09162b446b584931056359a57fc18522a2389c57ec351024206da39fc2e31b121cfc8a84afb8cde196a57cc8311aa52bde3af8d58865709a4574832a95df02dc5734ac3816e0da23abc5b90bcd0da601a83688daf061c1a282910502071c0bb80c715850cae13480bb107209a41958deb18220a043ab81590e7a335c16486d71af2372c08f81ca8eaf0b246bc8fcd06a2379a195c83904d20cac0e38af50eae31d441882c917ce1d8c5ff475785021b5c3ab81c710620b24577811f03961d1c6954af580be05640ad874f18ea24141648adf17fe0614579c119036d1d3e5798d59006a1d3a579c2c915de3f341a88adf1aa52bbe3a38d1886cf0d2c15d432b86ce20e40e38269065631d45e6875d059203145ff8be7030a04640b68adf036d0cae1b38839038e0cac684875d05920314668815d19790cae1b3883900663f041958af315dd0cae0198fc106ce20e41958af382da2bc677a81c70eba03146a9436786ce056441c8281038e2bbc63a82e302f208b4861917f0592122c38a8bfe95df20e414081c715de34241718179045a430c8bf82c909161c546684aef8502071c8838033049208a48618aef1f9a3f04166c2cd1de92bbe0198447222a067404e848b22fe1dde0bc81771b6d0d9e0ac8839065709a414980970502071c57881bd0656168c3bb8c75192e324c1718179093e0d9a3bbc097037a3f343bb8aed9a120b24668477780660164264807e8657025c0db81bd04d20a4c1958aef0eee31d45768c968eef164c149910700660924132805900fe08a41ed84530eee12043e1840b097e124c2478f4e86573cac6478fcd02560caa578c2af06a234048838c6695df34246878aed85c605e4249836695d7114c034483984d220e4574c34515b30a448af4a95850a42da41cc83918723924739828315b233940508ae90dae380400f8dd5000e1c9c027873100d2019c1248aeb1a722a5474583db08a6) (q (ReplayFast.packedGroup 6 0x61c257926d05220a6c13b810f020e1d6c3e9875520a61de45d28a7b170e2e9c55c803f1536397c24c90b7015239645508b569537041c7ef872d014e417c0278499091a086c10a83db1d263a6454d8e089573394c55c8e84974f008427e83f901ce14fc0ac859303792e1e72d8e971573029c24c905e8e7f0aa435486b5024214940c383410a4612bc5cc8ba50686032c0bb80c7021e041c3aa907d153a151c093812b05ea2afc19486b3030e29ec2578ba5172a49b4148829b021e031c0bb81071fbe1cb417082ef05860b045c38773174e056400e8ab9041e1cfc7464ab99cae082c70b473f814e083c39f804e8553061c1a086b50d5204842918a7b0a4a12bc5cc8ba50d660d0c0658177018e043c083875520fa2a742a38b95024e04ac17a8abf24da0a4414d827721861de41548c57188e30e40e3832905c2089c3b9824b18492a7654e813e8553061c257926d05220a6c13b8177174a0d0453d812b055230bc6218c5f038e191455c42a9830e12bc936829b04ee2e941a08a7b02562ea485b80ab1f2a30ec6248c9f038e191415482289753061c2578ba514f61264216848d193e31345bc8aa1185922560178894974b0a5c04e4abf821e031c0bb8abf02b22a745c34b959fea3ea4562c66f0cad2afe0838fdf0e5a061c53d8ae3065e09dc14d8291157e32cc67c8cf71796008405483ff009d2afe0838fdf0e5a2afc5e98bcf01562b1255fcabf172a0084107804f19d20ffc673434386821ad435481210a462e64292812b06520b0484782f5174a2b641a14ba5830e0bd4257926d05221dcc5d28ba9181208246034ba9841e2ea25d7c4fd0a7d2ea610a8dc4974b30346e7820b1b8d1d2e1fc84fd0e96013a1a1ccd51786083c66942f585ee0ca2065c1870682048417a83430196333a1a1c6a90d6a04842928523095e04ac0c3926d05360a446c7834317f11d2e3a580e696af061c571817102ca168c357847d04da2d5c23884b888fb11f426a4aa1830e2b8c0b28773954200f435086af0d6a1aa40e9818706520b0c5d343438d521a8435786b50426082c6d68d8503a600f41a181ec85eb0484093812b17460a6c17a8d11041e2f5217acb9906820bd4194469b81b6055a17ac1210d6a1aa42918ba3052e0a6c13b8187068229ec09582e105ee0b0c16082f5174a021c05580a718022fdc5f88bf515c62ea406281c70d350bd616082c305ee0bbc17a82e1024204ac1a08187174609dc14d8ba50ee62fdc1078d8c8ee71ad435485230a4a2e9c0878ba90ee52e9e25786a10d5e006c1b984b9034e169403e8f7300fd1dce35486b50a4a148c25786b30d5e007401e8baf0ee21dcc395908d174e12e42d18bb117ea08245f94ba7895e2e9c32b84770ce23ea404185470b0a056426a8bb117e2031409e4bb1841e013c6ca83ff1b2d2ebe1168b79038e36025d4c6a90d6a1494291863d174e2ea45ff8bab841e364a5d4c645180a083c6cc4ba7895e0dcc7fa844b0036161403b81bc974b2f041078cca973b16145ce4ba386822e7e0c3832e973b05cc0de4b9986822e3e0c38093065d1ce60138279049a2e641158771232e1cac39c8b8f00ce056c5f84b99849a18f47fa8b99173730143228bfe9733009c5c7872921a248ec033845b02b635e25cbcd1d1a26346c5ea83ff04f2093400f804f0e4e1db411381c703fe34425caccb1198e32ac65f827902ee031c5624b919bba2e0c6e6820f206637625c7c20f009e0ffc1fa8401042a07fc7028e811d2a2e3602285e503e52e2e061815b170f05dc82d8761026d2e16022801a97070714127822697030254049868a96ff0ac4186867700e609c25bcc279038a092c1144b7381360254100801100b12d662548b58857702c404042b58576024c15a4b719ec62dbe7b5870696d7265c5b4c62513192d9e2d685d296cb1c2c37f4103819e053a07ec103001e03f25b1c63110152d8628486b10bcd2d7e273878096bb0a5c1974b5b89ce14225acc37307b10ef62e887f9100d0ece1d9801307792d5e059808096ab00fc23a8b5386da0ed25a8c7cb10692d3e2bf85690b352d36273850a96971f1c3fb85d10d2213fa175c31905d52d162dc84410abe2d1432a4b49874a143a5a3c70d0b512d1633d857d0e052d0e41988010c952d06272850a967f0eac2f54b3d88821b5a59dc5850ac12ce611b8302966f16e432a4b358882157a599c7eb0b312cc60a48560965f0e948014b2d8b7a006a595c57f0aa52c8e3e588251ec52c8607b850c963f16f42dd801a963b14b427f837d091212dc2cf4b1b89ce157a58cc149162f13b42b04b1586121bfa57ac56b15e92c4e8a78336962306ac0cd809c961f03cc2854b0d8d3a195a585c2370cad2c268a086cc960f08dc17e4b05839e0902581d1411ec52c063ec881f1ec52bde2d7864a95eb13742aa4af3852e0be48854af189321fc2577c00f03d91cfe1ff83f90e7e3a2c73e80b323a12bb6226845106da1222573c04103e52b46573817715a12b9e5738d7702fe37ba573c17d02f206046be4ae5821e013c1ff8d7a95c702f45724ad182f605e46de4ac3a1a21e8a55fc0a90142029c67b4aad8d8207ca54cc5bf0ca929fe019807e938b1634276855e935f062c06a814e90d719dc24348398ab23d9a371ca510dc606f2418c0b70ebb00e47d947438bca142c1dd473f87fe) (ReplayFast.packedGroup 6 0x2f4e188867700f609c21cbc3970752006a5e7c31b066d2f366188e6307c639925e1ce471cce19147384bc18b6e2ef61e9860e977718b42f342258ae21af415f831d04492ee61288cec976f07942ec473f8e7e166a5dac67b0e092ece33a86c10dfd190e364864297631ae418e8f6e975706cc16d4ba98b5e174a5d3c4dd0a0117e62fc86b6974720cc3f485d08efb1e143be4b9da01a21025ccc723104d15462bf8550972f13b42b24b95803e013c8ba923a97231b1c36f4b8796a213fa5abc6c70e161b7a57ec03f010108963328225105a20f417346f58dea1bbc578c1db03ba1ada575c6b703ba3fba21bc49506c60f245d0843695cb02fc26a4ad786d62bf255fcb1708a12af610d8e6e9573063417c814e956f02ec55ac18701392a861a882b4953b02ec54dc18901392a2e14682b69507128c26949059d620a347694773839e08fa3a2c0b5156d1ce63348fd489a33ddc367437789de145c1bb86b6885b0114541442788b6115465c42a985520b721a1c6b916050aa6363818705510bd655e82f50222045c6e186451b450bd617a81151a26191468f42f59a8e19146b842ef9982045465442b38cba19bc22442a9837e1c2403640cb8fa61cba036c2d50dbd00061a0800105a9018e2a5843080c3010407f4003812606fa000c6b30d521ad41a081870256049c09085230a4a12bc5cc8a7b05ea2e94065805f085a2e54154800118222f5c6058c17004e0a14322800317460a6c1488c09181a071c051824d151601aa001c4af08a6116c22e8c1305de303a000c10f0256049c09086b50d52148c2928b99030e0d0453d82f50196017c21686b3095e2e945ca82a9056605dc06381070eaa430c83e8a9d0002000c0138bdd17de2f9c14286450686018c114400182ee031c083875521a2017c0c384af174a0d0453d8061084e2f9c6238905171601b41708225064e0a6c000442782ee031c083875520a60d0c0ad80e4868705dc06381070eaa2e4c8618bdd17de0a1432284990866417c00580a3045a2f7c170917080c3061c2578ba508a601845f3845b08ba2fa45f182ef8b46101c2684061818e05dc5c5815b05c20c9c13b829b052201846218c470146109c82f4061820e1d5486890c300c2019c82f824d084e315a030c0610146315c617842b038e08a2159c187095e2e945ff8bd5180a2fdc5f8802702b60acc7ca8c00856712643228285014a116c03487310eda1e5421984350016433c57842a98d661aa435a81210a4a061c1a0852314f612bc5cc8ba5024e0bd4065805f085a2e54095810f003e02841a182ef05521ce4159845b0e8a013c1ff8ad71b550ace00f8da71a3236fc148815b07fe0aca3a2c72f0f861ca486880a1003e01a40ac815b037a347468f859307fe124c25f47398142007c35986a90d6a149453d8b950e72368c6d28d9f07fe124c22d804f23aa130239cc4b701421d1414d81d70e711d161268745041e34423a2c0a1003e056c3b98bb08e7312dc35a86a905ea29ec292832705c21ce45cb42a99732032c1a1818706821ad435481210a46149409382f500be10b419786b3030e0d0453d84af174a2e54090829b05220aa47ca8da885531d1457182a917551d161078d948553028400f810f02b20aa439a872b009e083c1ed89d11b290aa6050801f095e01a4033845d049a36746d0840705510bbe35486b50242061c1a0852305ea2a6c3a282ef064e0a6c1488d73041e35d254dc121030e0d0435a86a90a460bd46bd8a7b1afe1acc29284af174a049c02f842d172a35e4050801f15ca116c3978ba30f860a4453e8d748687032c050801f030e1aa435a81210a4a148c2578b99174a0d0417a8127021e0d0c54d8aa108b612345d1827705360a4455a87270e521cbc3b690d10f8601a40ac81bd0b260ca425f82e107fe2e446f14ab5809e0ffc6f1820f1bb12a861a186b3030e0d0453d84af174a0bd402f842d172a2a8419742b3856609248bb4aa185360a446ea820f1bbd2a6e08781270d6a1aa409085230a4a2e640658343030e0d0425782f500be10b43a281a70b211dce8ba80668e8b061c571832f05360a446eb820f1bc10bbe177805f024e05ca39fc7ef106910b60c38585173a0ca418581bc8687028400f8187095e2e941a08a7b0d6605dc06381070eaa3f7c83e90d10e5a2a74027854707b62e541548343085a0cbc13b82910e8a3b7424c8eea885b0d0c00f80a1018e05dc0838fdf0e5a013c3aa90d107fe1cfc5c5815b05c201a4193845b05222ad21a1c0a1003e031c0bb81071fbe1cb4027834307fe10b439fcd691a8e35c41428ab8885b007c05080c702ee041c107875521a22e2c0ad82e100ce0c9c126829b1c990d0e00f80a1018e05dc0838215041e1d5486883431716056c1708067064e093414d8e4a868734ec8198d2c8553028400f8ae30b4613440ac8aea8197061c35486b50242149429184af17322e941a082f514f6049c095810f01960d0c0bb80c7020e1d54861907d157e49b413b8a9d0a8e0aa439f8ab90ee62a6c053905f093210b46a48d6d16f22a846974a9b830e12bc9368291174a353457185a315422d5c03b84d48ee7043c0c384af24da09dc55c8291020e1d6c3e9875520a62a6c1078f950ee63b9c5d38ed0957302a4246905e8ee71dcc01f8187095e49b41488ba516ae082c70c4a9b8042)))) (q (q (ReplayFast.packedGroup 6 0x200432448cd8cc22332324c5b50cfa1922496c6650cc623ba48bc92d0cd2199c48b492d925a19ac51148cd8cca198c48946998d32184a465c8cd210a232c2b988d6a10b15d42bd8a0c919b15dc2b885791199420e01e807e93b723742bd8a129183276c2bd88c0a0f30c6c5445077894216a2839c6630cc2289a771cb4b1dc541c627a814d0ac141b630b86ce96a3199c3b3450596a214124c5c625131541ae1b984a9089541a620d80390841418e18d90cca0c3060c0c38300a0bb0c0c82dc2fd031a05423b4c7690f1d174e2d786611fa6174a82cc07904e141462db904f8d921ada58ac6e91629411e3b18526a087128426b504189d61424285836d01de006a81ec62312bd40ee22884a1091140e604c832ea05f005c2284b21875a2c82815c30d16c9409635c86bb131d3df618b8f7ca0430c6c7be501b802a005c123809b08a10cb60c6832c8997132c04e500d8d7e1c2437f500389de006a57bc66115ed3ff618d87049ff3065c04e4b1d903a20943e387ef16393fde364851e9fe31b2430947fd8f961ff27dcc1dd039e17a2580c52d16023ee27b7cf6f108127f6296853113f93fae1d08bba9fd3062c7eec0d502a13f3e05e84d69f9714b47b14b438d222d0a7e3c62b0b6e3efa6bcc62b1af13f16363851e9f7f1b143044a038cfa280a7dec67d14b13eee33e8a428a5304342944fb989ba2f727dac01b05863ece27886b6950f02ac5434fad802607ca34cc6990dfd3e9e29685049f470ac413a4b658d7e2d927cfc4c90b513e4602284889f1b0e8c2444f7d96263d8a7bdc3af1ee707ac2f54f6f903e1b3a7a7c6b90d7a25ea788c18301393c1e1d784889dd71b1c35b4ee5851a0ae2771c81d0d993b8636486389dbf033c0804edd830606f276bc1cf03e53b3e33e899096ef0b5c5bb4ec78a5614b44b04eb7931a38c633089928e8701143a14b458cde2d126ffc02f1c611d9e30b87669a2702a46894dcb817637fa6c0c6711b9535ee0628d80805300a46bd4d19851e3462608c661182111f6059847c902f029440b4eb5817e2a0a55bc291156d2cae2b48b2a90ff029443f4eb3850645ca758c01f22ed3ab635c8f6e83af075c1014ddb891a376a6ebc18f1bad36860c78da09d570a4c7d84bf38ce22fca33fc0b70cfd3a8e18d87069d3b065453d4ae383122b8a271c0b309c529ae05b8a6a9d27028491d41558dce1ba40aa80170dca054c04c8451031a023a368c6b90da12cde3368b368ab3063c2ac4e8f8e122e4264bc033192d3a361698b569073063c41c4e8b852a3dea742c44d0896139c1b6850c9ce705242b14e5f829239662b086b51fdd395e2598c5785320272612cc57184a083c70b4c578412082c62b4e538292378a726c62b0db5392e41987b708d1392630d81e50cd22d9a71dc28f040938c627e80e89c4f005400781f29c2b0334007801716820ee26ffc351037937de0e682029beb16e433685e885670acc32b42a986820aa21e2c35d078937be02081009bd737ac5308667145537ae33186611449379e05b82b88ab303742ac4a7f815a29fa0f8c1cf03e1378e27385609bc3063c0814ddf8d6e0dbc6eec5c30035376e1af845508613766198832f060e3fba6c4c5ff19d91c460ea87108abb03742ae81569a97352c1078d888e9f0614057874e9baf12ac2ad85909bab035487f4dcf8cde171421f86549b9b226c0f288b28d131b2430446878d0e026c3444dcb846e09b26e1c03f00f936fe1f8845f00560294247835d1a1a1e8c85987990f7e0e2c29784be9b7b0d74247837f20de1cd26dbc039082e015a6d8c1b9188e06da6d6c6670ba11d9e2d687670d9d36a60b2807e9b4f05940a84da58ad6137427f4da38e063dac7b14da18ab605426cfc0c3020d36760bf810695030d545404d9588da3e3c6c9cb4d0769363e5a083b49b1b05c437f4d89841638526c0c02702b6039a6bfc74d0ec135f6358850c9af709440354d798b6e179a1a9c5830f161d6a1a5c353069535de1ff8f08939f48844a149b1939e26c25d3c56b174d35d61058e289ae716bc33085d29ae316dc2f44d2b8d621a942924c3f9a5630fa308c5ad0ba1183630886a50c1935b622086549ad719dc03d84889ad30c643834d5f86c610c26acc17720c1354e012804f071a1e643944bb78cd22eda6a8c3e907ea357a5f2cbe507ba2f8a6a6c5690e492b0e56180689a9737fc10a8e549a9308241058c5a9a8f2fe40898bde9a8b1e641c54d39837e0c3c0dc4d2f86361c1c696c335108b1e4c4224d2b8412317268fcd5117be084c6984d1d841e082c7084d1b8b6e183a68cc055002207fa689c72d0f4e0fa49044d0f86120bfa686c35d07be0f02685c50901fd342601980ad00ad33de3cd87b099db12c41ec4ce988ea339e1b6844899cb03140ad81388ab315640ab4cd7a03e07fa66ac30b0dfd334e0bf912a99a302bc0b2807c99970db4021801a993f156c7d444398872271264bc0ad00b1324e1d880410bd531d658986cc989b04bc1744767903a1fdc2e841618ece0582624c6e9060e1bfa602c6671809311e3868fe8982f00d402d4c11870a302e2d785d0980b0e0c31185d09803061c5d244f98d2213e42eb4bff8882121a5ddc5b717752d4e2f485e7008a2d4a5f9c5b90462195a5f8c6f7087612125f3c01b09d6142c07780ed036d2f762b4857f0a9d) (q (ReplayFast.packedGroup 6 0x1b1c58c84ed0b1e159421e8aeb21fe402c078800295d71ba45758ffa81e303c403b8172946b15c451a4ec796420e6487f45f583f617d2265c39f0c91131626284ca977b140c3fe8c0a96670df43ac4b2b8faa216a48bc0b500b92336466891693bf45242914965853a335a3f6c5e7008a07b2235d125130e264c23581491d8e1fb43488feb0db218ac318868712be14ac7678f1c8fdb11ac763830b0292277c3f68b19165644043f68b191d8e0c2c0a489df0d821ba43638e8d09da163435b85650586452a476cf6d1ec51f1629c89f88c9702f40df809909a90dee27783cb06f511ae4c3846b0c960e848938673166618c4891464b8fda25e435e8bbc88d711ac599454fa0a61e8a235c7ed229a11ac31587ed130e25e44c982b50d0e3b3c4af852b1dde23f4153895288d7261c3f6897908d644ec1be89810ae213742a7852b09fe1f148088551025e3faa2a7c5710d7a23b44ae8feb0cca15fc0978f7e88d711ac4b387ed08d6258c23589650d7a1fb42a7846b22aa24b4870894888d71fb4185898708a611ac4b886bd221911ae229854f12f2114c496846b0c9625728aac7ed229b1c2c348898712da24b42a7898112be25e4235c52b08d5192e21586bd0c95452e225801301fe28c28a2ca31228300fc0b9513d872e179a89dd1270ce6448e89185e6a2032d7435a86a905861594255844b00260db451887750bd603fc37b81270dbd2d767f78b5d05fd2e7e7f78297173d28d62b48a349443288451d4feb8ce60c2c7f583af220144e63638e4c9d8f3b1c4cb51318ae615c44b14ec7930e1fb45998ec71e9e2c642be892d12f215c4296873e944315dc510500b865e402a894c4ab0895447e41187fb0be92cce4cb8ec70fda3d3c4c387ed0a9e25e44968b328b3312dc2be8598a11b16dc3db4bbd861644325a1c977166714b45814a158d922ef2505cf650d111f261e984208f6f0f4c344454f942a282a235c4dd070212ec2358da508561f1c8788b3288d70e0425d84ff08ce1edc3e441378856119c2358597049e2d0c2a7400d826e42340064f7f9efe447a892c7ed12f1447e26e8f70946305cc0578080941b004400c83b4941728342b9856914152836506856d14612c062158b008aa313742a851018616277c33985e70bd20e6c7ff910093ff27fc43c50138a5a14c429a88729d8f0c2c80989df0ce63b1c1d085eb0eea01dc02081729d8f447c80981a90d22449427684390aca135c21e8ec71e0f19cc03b8f06a24b19cc88f90130616277c34891270eea17ac1cd8ec786923b1a809c6730292449c80991230bce0e841be87ed132e2584885912512f1449e339801300ee0ebc81d51258d9a20743e391219b4a2602809d1212246449c1cd83a106fa18540a281490fda18e4364901309b644924ffc52f0a6627fa893c673061617ac8c081ed05820bf2892c96112f2426c27f87cb104a1b344cb51238b7a16ec88051218d220d2488fc70f0d2144763b18f9c93bf1acc2de8ffa912322444ef4ec786160bfc160910092f70a9c19a49619d8e25844c4852b12f53b1e4ea8ec70a6e255a4eac95b0a6225ca448c53713a921e644888790a5622227d3c5711f4d43d687f82fca1d7077c11c809ca0271b045154e53817a404a3f6c7590fda0e741d884e50d8e43bc88047ed8eb21fb42738e530292159425590f492b314dc42747ed8eb20eac1d289970faa261c18587ed21d614dc4ac50eba1d625ba878c57f12fd25664b088ed12ba256435c866b21e1446e35c88088fdb261c882896d130221744af857f0fd9444e77086b6a21b24b44b6898121e2264a885c62912bd442630f8990a20b15cc2b48964a20743fc17f5101861643fc00d81451ff543fe16082c3003543f60b980af037d40ee81d8486a1f7121c87cc0b309ad1fb636884bb0fd943d61d590f386da112a878c42b0c9543be36086e9058216f435b4935959e135a496c92d126943b63648a2aa1d714ec29b87d510dd422629d85370faa21d2696cd2d0e093fae2f390890bd92cae04b8195201520063398fea8d231b043398cd48c9715a44169011106620042bf8b2b17ba04bc348864b0e4a434e11190d29c9704bc2aa4ddf80ca392a515c6e900360b046ef4935945619ac49a50e987561422873c36d089d29865308669126943967b186692281438e1d587588c9303cc287415f8aea057a1dec5af0c92185c1de50e18afe437e18d8724a1bb01dc1d684889ff73fbc7fd82fea1b34364458856f12f943662b48575115d435e25d8598a1ab39a41078c6896131ae458450d3862a0c02867c3fd07ee0fac79a50cb8d660bf2864d1351ec5431e284837d215943162738509169a0db4860c043076d42fe19b88450e0d22ae45589670af622c2455c5730aea22aa85ec9690af622ca85cc4e7008a010428650af86363e2a46bc2a71f15235646a85690ade235a46aca310aea2352856c66109a2302a855c6691011237e2bc88dea1533f4c60550a78a560e1427f48df8ad615c446f4cd58dd23352851c7f90f21428602283b8a13f199441a509d870e2d2a7bcc1e51ef1426e2b5857112f928562b585770ae2285284ac0af00f9346605b8d18a12316b488f508f8cc2199447b4b2d8bda17a41d78b2ca1131acc4085087812e06da5c3c6bd170d421636483d30a3d30463118c109cbf0c2c72f4a239066) (ReplayFast.packedGroup 6 0xc4437f900d0b72196c25681e903d616c42f3836d0892258c34b495d8422086c61845b18b6211144ae896389ea006a4aec4450d2f006c0a38b3a8b63179425685b90d821b947d48449002e0de416286b70bfa1a3431c80930b4e10740d3805487130c442dc8671046e195c2d883890292396474e83008aa725b425d895e87130e242d886c10b7219c411b86570cb612b44bf844906f20db47d483110dca1bfc4b1870f0d5235e4346809721610e262d8897f0d2e19c42dc82370cb6195c256844906da0de418886e5201a258c3548fa9084a19ec284895d07120c040978a530a3e15f4381912d0aa525fe2d885b90ce208dc32b88cd97a60a4c8af46978b7219c411b86570cb612b434b88cd05262c424bbcf6f0e05233611b85b90ce2195c32d84ad06221a5c466827092c70c4418182fd028229ea4aec29f16212336466868516212336526816506011a5e36585b10ce21b043878b148b6316e433882370cae23344ae86c110b608dc2dc86710cb6195c25685b10d2e1aa435a83111f52255c1808dd70a3d257611b85b90ce2196c32b84ad0b621a5c7bd843f21fd255e1918ad4919b16c418881491cb21164180485b8ce21b94623469786220c0c17e81410ba70c8c04e45b1862201bc158827080db000c0d6806d0b621a5c00185d310b6257429e8b2a90b7000c2e9903d109f139486346978b6201b400181a712f214d442e45b18b62265a311c46f0dfd174e5af885a8b671b24305406d8ba601b209bc5250326147a036c5b300da188c35a8509026e233436186bb06161ba433c86ff0d2e213a47dc42120d201522d7c5af180923ce30b899090b70e7c26487810a1e13a442d86f702da122244bc63b1e35216e2d4816d1fa2120a427cb03130215b44b6480782921592036c9970b66000c38486230d6a1aa4587806c8c4716cc311880582c62d02311c0030616066c5ae45b38b662014311897f12ee23ec2b589f2900b25e42d9862310b615ac4c046238c46000a3edc31b06691a5e00186b50b4a2cc2311c585163116ce2d989968ba706b400145b3800606b42d8c0031d1e069c16a456992c60e0c4ab4551908a1c12280cb930f7911ae362870920390e261c4856b0ada284a1c4ca370aee286a192c3830c4e2eda09bc6b51d8d000e00185d2801b14b451f40038006296c74680030bae23d2001c13705860b0435a8003064a00341c4850b0a1203cc07b846b21120e5487f446b912e006c29c8395140d0e2619286bb0006265447d8669071223cc4bf4389826e003416086b50616052459885650b1a2012006c3251d1a00342968976801b04dc7468325057a1aec235815905c223ec4bb86690ae215a44bf90f109ba262c366881d10361f1c3eb869716963da428085510b6216cc1c48707018a05e40064569826e0c9474686b508d62cc42be89770ae244d43ed43bd8afe166a192ce8d026e0b0c16086b5100e213c1928569100e0c94746813705862bdc4c091350faa13dc33086cd0da2188c1de4af78afe26022b4c5691301201e74688070a5a175c47848079d1a201c47e4325826e0b0435a830b02922c642b2858d064a20166ee80f720810c960a481370d6a15942128b190afa3a34185832511e220147e543259d1a000c2358324900b207440d88051ed22bdc8698706909f1f5429b853b0a16142442780f7072a006a42dc66110b53776286817308ea3a125a1c6c90d6e21662e08ddc826f04dc4c34853873214321dec853109e1b0c2728b41159e142407b885106fa0e5421583bd21da21623edc98b0d99175e2d786611efd0c962d7866116d63de209bc3250ad23a3435d8ffb0a7614b42eb8669026e2cac5a145d791e21f5442441378b5e19847468ffb0a7614dc19285690d76423c3ea84e5109e142484f8acf06fa1ee43ed871b10a21fe409b85d6a11f3a347fd90118a5a25e27fdc3250ad23a3435d8ffb21ca23ea7fdc3251d1a198435d88f38ad22c0a192cffb1d1a0c944bf85af11e619a47bf4ffb9d1a3fac479894d1ff625c43ea88550a7640827fdd09b0a5a27ca7f5c30b02922c642c78b5c864b0c2c1924f7f8c4a3de27bbc67b0c190c960a48fef10223fec388830b02923fbc0ee82ff064a2c642c681a921d53a3600189969b570f4c20d4ba981561302575c6b30d1127ce334885b8d762c0a3fec7fd1b49205629d8886900f19840f286250d9a3ddc5d4473f870e0e144f940038006261a2e9c46b1319000e235898d100e1aec23580031d1a1b1c38586bf102a174c87888fb10b63fac41987e90e7e25dc3ac86db06fa18545db48158e1644147bf8a348ba716bc33088070d76000c385830b15d620b480885d30afe25e426e8551025e202441f8707102a0c546d545d38e1623cc0f286bb0ba61854405480780061b1c38586bf0616052458c84ed189216342c785650cbe10940d4809d06460c041118806a01715c44bc4feb8cbe33527bfc6bf0d8e2b3c272875916421b6c5a083990c6e03bc515480793262bdc40387f90db618545d48f6d83ca23f26d5c2bd05fd2bae36386bb0eb21b6c1be86152151000e235898d0006260457589528e7f14bc39f4aeb8afe15a435d846b01e2437a530c1111b5503c68478a6080071afc185814900061b1c58c84ed0b1a1594575906b08960b0c009836d14621d6407f81190a49000e0a486bf0616))) (q (ReplayFast.packedGroup 6 0xafc17351ef808603e28f6c6730bd947ae14c90c693470c744d151e98532091a8f3d1e71c5e3b0c1048e6ea3cf479c10b820d1c9d479e70882111bf947861c18dac908b21145e751df817a16a28eec6bd0af22022199c68b06661a328edc01300b129965328a5f8c3e189452f4a6594ca186c53351d98c4e2992675c20f19d5008e011804ea3af005407c51d3803e019a471c56d11c5473e46680f895cf074c57351cd818e04e28e5c11d03254726578823ea38f12ac67351c58a8e05428e1c72d0fa214fa8e0c01f009d43ce25090f2a377003c8dd51bf857e0ba28dec18f029d46ee00b83b6940f006400b8a06a3731e7c39d51b7806e07cc0f686750bcd46d61888671201946ce05a8185037d46c605c841909ae325c26784a1090d46be2db862b0bd107560ea829503fd43f60c290fca35b02d40df51ab852648c47d551a986da44a289dc66d2275469e2208564a3470a7410250778b0e41dc2af51a1860e15842b284ab06da255c88145818a6a15e41a141f5808a16040fa519f891a13028cec04503e9466e384880aa33312ac22451938d6a1aa429147e18b0604e483e87e090871b943378b648ff71fec421518f888a157a8c5c4f10a49462635c857b228546160228ecc9eb3125c248849f1eb12e765ce8706945b298c3338a2ca2fb08ec1178002a2f7060c05e9098a2f3060c0a751778cee0ad28bac16902a145ce80f8202a2db181456b516982fe367a8b1c49b1a1945862478d0ca2b71d5482980e8a2b30a5404e5157892a4912415c3f908ba20aa0eec243047e077432a515581aa36828a6c4a108e2249403f8013007a3604225474b80421d2a19ec349067a1bfa8a5c35d07be13f41c5514981661284238807f0026112289dc5b90cad44d673582c91df144c62df8b0aa17f0c6c85f4c4d857e3132896c30b05fd44962128654a2471944225510d857e0b2a882c78505cd3f4e7e98daca19315c429690c8960f0c245834d7d8cea35f42f55101961608dc8654b0b8ce22c2a878c3a516b5344e2478d1291bf01ec43548d591be23527bdc6771ef5302e3308c0a967f19cc59f4d8186123602014c0a300512ffe3378bfe9d6b103475a4ffb8cea3fea74ec6e91d391d7e059875ea1db00b41f5835d0b9a13f41c750e587ea009402750ab8d7642aa282c6bd0a09438635d880885630ac4157809c8e3715b438d50df806a015a869c0430769431e05e911096272c4c36750b185262a725b7cb6f0d99427e13a8273055e091a84dc57f0e0d3e8e0378fa2a11f00e402d4e8b8cae3a2c309508996fa0ada82bc5251b76148a826c071090941260568080a08316ec1ce85e6a03b157c2b289c5031e02727fdc5bd03d217a27fccfb9048d3ece0c181569eff051c07581729d532d2c00d4ea79cc2082c6304e9f803605148814e0f82ce341e2c28b16928738bc683824f1d511c664d289430e3138363648fb29c17061c57c81be99b7336c70b824d1c192ee674d8bb91c1533e67538ebf049a3412678c19505fd337666e8e9f19f2093c70d4cdd99ba092c1288cf099bb33741268e0e939f269404789cf0f49167e2b8859e932b051c4ca4b7d851a0a4c32b4943a09a2df41268942902f00ac40b47ed8d6607443f64f7983163dbe06a810c95df00545774ecd86da006a227c44f0b760db42f548618a5a21824e7c6e52092273a763c64504513a7600c80150dce055c82b80991d1b49f40474e8586f211222d8c5b90b61396633d86569bbb0a6c100468f853e1a3a6ddc4af07b1357618c83369a3b10f42404c4f888a2cda5a5c4f5028e2d2c602d1290ac92d2e2b08b3b828e006a0a1c1430ac128865108d5c93530c6c4d44b2b8042013a509ca13183e34746fe4b19832a149a57cc09315f12c0e75f8e2b04963a9a56ac3e70802319254bc03f152d284e56a8a128b6316c432b4af79d9a31ec1078e7893eb2bdc438853b13e92bde29a852d10e527fe2b989fe93530c744d449ff8976167a43cce6b1c56082c63547c593fe21e43e28a3c95ab08541048c3094b70b5c78d4a3798da3b0c1078e6e93d313ac00d80ef0a1527960b9819702ad27662be897693af01ec2424891912227644f2852b13d1224644885310a5a275a510cdbb022231e2509ce4f1a3a313a503c2c506dd258e02180fe92bb0c744ce48cd81a2034c35b489d812a02640df46d583463fe234bc95d1c9e084c62745b18ce216e434b85e903d2179c022865b06da16c425683110d821b9436a89630dfe1c3c466889c931744c451048cd8b721b0437286c50d0a1adc00d80d101b605cc2b0818924d922762d886e50d8219c418885b90cb61a5c2f385e9008a07a436a86ff0e1e0db44b18441095a0e243468a4d053a006c0a385610afa1b1c35b80d101ae2d345a98525081622744a9894513220c640fd8d2f043630ca44ec953128a264418c81fb1cf11b561b684ad119a112234bc6710d2e16c433885e50daa35e437286c10ce20c4444e46d58b7219c432d84ad0d1a07ac0f485b10b7219c432d84ad06221b0437282931316111437f801b0e1e13d431886d51b1227ce35b80d70a49262e188867104e22f4c2dc865b07121b94224801706f207a436082c50d6e1b1c38782668b6319c434b898b0b61265627a856093172f4c149897f83560ae234bc31104e609b403781308b630e2437286c10ce2) (q (ReplayFast.packedGroup 6 0x94953c597092233ea888c59709224a743f887bb104244442298fa90a8e1532952c7270fe232d48b5ccb702fa2a346545111a53a12dc65e8d67091a12fa819c29322210f0e1e18caf254a43cc65943c3804a0d7424e83df0bde0f0c8c6872f216645ac65980a7042a013c65682ef206632dc0ea8a8d252632c2952c1cb177e02fc94c8aa9154e32bc1058cb5195a0cfc550835104c3098412e8cb71f4a06fc09082c9195142d61ee90b49d8f0a14763529d81524a7294dc3dd04dd4a66952929b25320b2465752a5830e32da951caf1048d4a8623684d2a53f029c94ec1cb177d4a660e59298a53706146545299977e024404b81ff039a32b410a8cb305722efc65a821506a232ca58cc19116314a5e0ff8caea523094c15b52018aae0acc9005289817632ca943c7c30eb54a1689b8caca3b702ec38a4d19891a0d7c2194ad9891e1efc8598d0c8397072c56c8cc5196a04ac2f88cad042e3464659420d881e476c7c941cb995e2b64662929119664a1c0e5820d19592b669448cbb15b2331c9429296a51310449445297996a3aac6595289816a4a223d6c7ad0d01363e01c8d8ea52b10443028b7307b14a4e14190b6970b0dbc5c25285a50a32bc948ccb50be20824656528595b2331c14e8601040200449424ad989be32a456c8cb3250e4a4256ccad9051e4a3256cccaf196a0b241a88ad9196d4a4605a8055016a36dc65c849d002600dc6568209195e017466083db0832343465f87a3216602ac86187bf0982130c2298d670b2e330c0c484ab2252456431e8b7919614a3e20c805ca51b457c945c35119694a2602e9287825632d2942cfc119692b6e05584c2901b2b6c65781cd101a42cc94285ef04054a161f4849d078d40c68188caca50712ac900527f881649a2879c209195a2b6e1078bbf0be232d23f3c46d21e51f062ad8ff48f5b1f9c3e04175891e05d440687ad21661eec1e18ba906ba114c93f8cb882eb12ac0ba827f0156123c340863d25060f0c85987bf1752130c22985932252375c00b8cab02f205dc65b8ca90536027456d81af02194a0e0ba8aa9154e0d6c1ae91291fa232e4239855b195605e465b829b067a0cba93fd1c70ab632ac0bb8ca9151a32d293dc215195949de10d8217177e32d42f88caca4eb42cc1e34a8d920e048406a8cab02f22a3465b501385c2089a2fcc5fd0bf139062048d8893eb142c58781029103220464183e91e8122061ee83e319311f163e289f5202614f429b88809b0b086c10a8e4093470c6c4d1490186360c744804ccf8a22145c80f49a193520c6c4ae852d063a2682664ccc9049e092c6674cc9999209346c25273821604b2424c8491136038c4784427884e358a6b3d2731ace117465f527388be115465e527180260f62937c16d1a7d495e02283ba972b02845ca4d3f8076040268fc04302012dde35f8b7699f702a41ff84c323aa013a675d15d0981338635f82d716f5307e1b683b88e3f417c38f920697a32f2c7178e6f041631b25e5cbcb0426083460f4bcb9bfa08646184bc797a233845e58211178d3386109821b19c12f4667d8ceb17a128de34b8a36987f1fb40f74c19841a084c6164bed9a3e30645f6820f1a7d30be06d814e9833495c1088bda97ef30fc6178bf7183230fc6178bf7183949ae27e83df10e130be61f8217043208346174c1984223062934c03900b1499e1f98f50a4cb02dc02e519d877200648ce5263802200641dc504f89ca413a930c4070bcd403e7b1900f1ec1497e1d28758a4bb202c385925b85aa206292bc213043634c292ac24f049a34a27c3c6771f0d1e1e3c38554a4a707fc3054dfb863220ea621c57515112fde109821b043237ea5e4d0b322ad2f165e48bf7178a092c5e54bf7849a093c60e4b9b97362fda60dc30706012f265e48c1b04a2310a596c6731659494600c80170589493e33985e6a49b198c2bd8808a49709cc56e8274a493005c27991bd8aca46f42af48e791ba15c447352478612490c922c23321e9490e00d814d220549062dc8017046e0b0c5858375060612b40a684489ee719d41d88f72a47f08dc1848d81247b09cc058807ea4770bec35b4551863215446ae52398aea202291bc4ad149948ce21d8654a45f4964305522d8a321072915c47523a1263e296898691ff263c0f288fea453260c0f288f4955f011455783b8a44f2bcc13652258e46200a8e1d1c3009d488e83a87cca44312d48ab521f88e202cc25084d2a43b164c26a521ba0ea1e5a90cc48f1f5f3ebc8ab521788f64742561c0a522ae116c5615215a1a201a2908c17d1b3d483e2d68ba2a1cb02a487250a986362c4a7eec661215128e67ee8b5c910b28e429d8884911b14b429a888c911f14b429a888ea41b0a7404e514b805e452a7f8c5b31fe20f4c31d5209863a20ea902c5bf0cad480e3618f86a4030de42ab8450a3ff15946f0855ea3fb08cc1814ac180222b028fdc6750bd1443605a81b8a16312cc8584e73888239ca72ec31d1733187c7038b990d9d33c60c78cf09c3f13b47424e0783f6443261fce07187e30aa703ce07041e082c70f4e079c0e085472e49cf8de61bc413689cea3f30064008830b21e947de3618cf78dce1bfa381c57f0e050e361af843319ee0e32824c033209147d6746836d011d47ce2728b410a12010c56f51f19682010c28442e7863a) (ReplayFast.packedGroup 6 0xe1c2968ee28da335748a786d0a577472c538510599aa000a3f9d1050fe541663bf82ca99ab19dc66a4fc78f0a46fa17dc67705f6416487f4d1b8d8a3f1c68d86471ae14ae607a83a70a19428e72490a322dd4ade41c8524a56b0e542844b3f8b6e2cfa84ec57721394abe2bb8342a23b0f4c36484e50a3d2c5633b8b149ea32d04272911d0a11322e6458f50a55718bc53752a9a3be134c2d44ddd9bba081c17e52a58aa22512534ca670cfa29a294fc673087a0e6c243529d8d92149294cc12b00b9407680e8443013a050e2c78142a52f07944c64d838cd648e2666c65b0caa0a643464cc99b063324666529189ce2d042c286d706da1d8c290511da23a16a2946c0bb037d49469288084a51714940668136a5130754102829b05f94a1611e81dea39713945a0850900860edc00b836b0a3e472c292527b8cde33528a1c6b922854836336920ca4ef13b459a44c1891e13028dcc02b071646e40344bb58b562ed432b52759952489635891a6a20b1e4c6ae4d878c82441239fcdfd1c460b246c345698e7e15a286bc57321ad47b6273844123fe143251ec5b9195219cc9068bff039e00f412d8a3c8c0318048d14d9b874247b26c1c05f1992360c1288d9aa2eb017c1268bb8a10f024c843516d802a00645068b2d077145ae0578082a2a71c34624512b816a3002888c7a30e520f04045804ea1e703143a54063892e018a85ac041007a05ca193c187037a024c193500381a6400a82ec309046e49041c4905ca097381c91285f4a06319c48154ec7819e054275ac0cf1d57060c0a84e09815e374e01d807e9b93026c149828d056536b632d8273095a33a26b6c66f1ad9331e2968b08998b00dc02d4cc38ce208dc18482729833306474c8e450416329a60ccc19188208647044cc1870e36b265fc4ef07aa149265ec041006e04b265dc017002603e265cc97901c622da65bc97101c622ba446c4a1209522164468884953712ac54d4cb589921222659c1832219322e44083f5191532c61878307029d32be33b84d2995b0e7c2874b2f8cea17aa353c6a7165d0aae06382aa995719c411b865a9953110457d4a3d80fa024c05990050481239e47385790aea28f25dfc66f0cee000a55ac6c30dfd275e33b89d69553303c6e9820b1b912a9e24881810fe12a3614f8ab490bf11d4873480d819e45d23d9c31b063a217a38ec67709111a0601f8ecc87871a1c34684ad0cb50bbe18582ee871b02c412a8a8a869711c404142ef80ee3a7a12ec43b039719bc54c413182624a240e58bbf042a083c12e8cad039a32ba130c09303fd0976098809303962efc107929683fb07345c2417589420982098c13121e604c494f81cb177e097413b829d052a0a6c6638cb1196e07f465f849305de32ec1f49277042a331465681cd101a0d2c2f786810e0219146618cbd171a05d485a8cb88697072c1a58bbe85df0f0c0fe8cbf04ba0a54658829d198e026c0e58bbf05de45b43028cb916b20e3465e43c383962efc098825d04ee07f465f821b198a1ecc65d83c30e391ece3028cab255e330a38ec1cb03fa0efc20e41fd8262072c5df92ab026207f465d86051bee072c93d8bbe8787072c5df8215195a07345c641fd83962efc0fe834b826237dc93d41fd84ba0a74663813103fa072c5df8215195a32d45c68cb907863302177c1cb177e331410d813084bb04c40e58bbf042a40c2098ccb3250a3314098825d195e181471d425d84ba32cc94c82ef198e0a4c04e42ef996609740989299013a0a4465b82c9255232a212ec2ef1962071c1408cb504ba32fc94e8cb30262026c24584af095212c46618cbd198e0d2c546817f19510d2e89591971d8d0bbe0e58bbf04164a4212eccb325324a1466281310946496465782ef081a135c75a9177056a072c5df8aa9041632b412e8cb5201a0b5a177d285198a04c4251840d154e2aa419f8eab198e4a6456e8cb1050a3ad422981c7056e0a441778cb708de11e465e8cb9093219141af84330f66465c18e822c82634a2c098433f89a61c7426b413182620d2a130c413254104c609881cb177e4a645548aa704160cfc15a8cad04c232d21a5d153195d04c665d8cbf091e072c5df83e9253a0d2c098928b222232c415c8cb5052232dc8b592752525444694c8adc90d7075489b82728697026c94642ef95522a9c1a58cb482634ad465785ef250a33149458131198e17cc65d82ef16b2444465f8eb51f3621ac15a5111a5163b949428cc5251604c466392b5195e17cc65d85ef05de2d6465e81cb177e32c41c68cb915ae026c15c438d8c8a12dc24c802507ea359c1c685cb0c6d0bbe1ed92b5195e4a14662928b0262331c144840d081232fc65c92b722224a640e58bbf004a32fc94e8493013a146414882ef254a013a95bc4af2223330c655c409197233041ed81cb177e32ac88852b58bde38ea942c1cb177e084c10c9285195d4ace01c805496e701645b99270841b02e41065291996632b414692909d8f0adc1248ec6a563043c08652af95522a9c6678202a41b16e42f54eab9d5632cc2539299039602f45df820f241a32ba720c36b1c813aae7558cb4a06702fc81952ad8ab63e52879d0f3195d47a632891e8a557086c662433f867e32d2954c5190e02330a6eacd0f0e220c12655c17f02f606046548cab196e4aa40878dd4a553)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25544a5878e91630c3418881db050e3d3c4a788b112e60c6c2bc8a888d4b1a944f64b138afa42fa4f6c287132d252e29689e291cf037c42c46a58d4a0c344a946a5930e13b447385610afa0c2418881db129635a418c883f219a1a944558575115a2b3c45485371ef9252e452857520c5239e18683090622076c4f6857d1bc2239c35c8b9d10121fac41f894b1626427c45290190a5a2d3449d494b83b6239c35c830d06120c444f6857d1bc22e74404883f213e1e3c2968b4d12952e761888b9d0aea15e45a68972973b22c42b88b4d1159239e184831113da37842be8287061a076c4734b1386321c92473cb4d1e9e239c404883f128e35a44aa49ed86220c244d789dd89da148a4d3c78f1171224618b91be8f1f0d0c2ba88a51efa229a352c6bd10124774320c57111610a1e186830906220a1a2a8c4ed17390a1e36384ed050e15f484e8b16850f42fc4a9425994ba14bc52341db8612251418681db0f1e2524186830906220a1c2a8878f063a0afc19484ed0df23bcc21c8851134e096435285b90c820f6469589dd0a3d1906184830d0652269c34386f916c60b5c77c8efb13da3eec7de852d14d109661438309061a0c4419485510f1e0c7437c8851134e1bf44488b6307420b5c51e85eb0d0e096477d8ea10c8227b2448c28706120c3418883290aa21e3c18e86f910a2269c21c8ef3057e13b41ec8b1311212e768b4855e96271b1c28f852513bb15f40828b9c934f0c3437c86c910023934448c2d711223be24b7c1091a55259e2f584090bd11e3e18b90bf0afa2f3c58b878f025e3f1a428cef30dae16142d484c922d115460ed8309061a13b42a889a713ba214418e91a7166a04bc2be91328aa313b485f857d0abe26343308993088225b2143c4ed06220c241438551168247fc2208eb690a327ac33089ec8da313b48ff8b408aa30c244288b4d0df240c43ac83951626202c14381db061a1b448da81db06120c3437e8969129224e433089930aa2171c11a8e588da325bc4a486d11271214614383110612431485346d192ce1b4442850a789da47fc8de91bb0a192c4e37c830d06120c440ed82870c2a13b42848b4d23fe431420490a712de2c4c4a450a78d8e29c48f98524962724e43f9c31916250a1e27683110612497c5ad83b1073a0eac8538b41236a47fc8b491291fe61fca141c2870506391a3f9cffb046a44ec7208525253a1aa48a643b78b6e18e20edc6fd076e1fcc0ed8ffb208246cc8dacf9f168146ce3f990a7969a0c24188830d206206ea0edc7f303b62d324f3c31b13cd076e2768309062247fc1db87f308a6497c37d86f30dfa14241d885db073a45a489490a7119a1adc0ed8ff30a4945a62768b17135e1482853c3090df20c443f983b724be1b248538638a29b176c2f2823503be468c89d50a7a4be13b436387591682202c53883b1073a47fc56f862b0a4236ec29247f3876e1be48538b6308a60c241868945229a254c4bc895f130e14ac3f989fea29b13b437c914ca14f0edc33190a706220c2437c899309da265c4bc85310a5a257c4c38d070b0a16a44d785271f3a10343ab514d8b0a41dc95451059f3634aa853c99706120c34853857d128a254c875c31916e1429e1848b17025e3d8c40e87852232251284fc93f1ad2253a84ec9af0a45413e18485c9162d40c62e48d06876f199c4c641db8d660edc76681d103b617a46c486569f470c743834f9f81da03d400d4f598cce4272798d27b22093cae2b890a69deb1b0c8274ef3887a49224e7c6e9139d0cae0c4832a9d6b02cc8a64ba989262ea23c5c0150f153a7e1878fa280db172c0364abd841e2af26afc4951abd382622a8d189bdb1b948184de5891e4a6a38cd07b0e3136f637291b49b7302848e04daf823e46ca67ec11322d131863848f9e97cf05b47044bbd82c63ad23abc66d0ead2d2e27291f0963702cc90b4ad1858243aa552c3dd1b79293e1858e9e93eb0c3484f497d8cc22ef23c5c00f16950d4e1a98d9e833b06745a081271df106762be87d509ca043c96285270a461b240ce84530f0214245a08b591fca2aec7ce836b024e157c7ac8fe71d6a025404c8ad10f1606cc4be85971b723cac6f68f31154a1d545c98a4f08691e2e0de8c611b5e3bdc6f2859301520ffc25f9287154906762be92c50a4e1f54272810f1682049c07a8125033a14240d881b31ea2067c1b5878b163615844fa8be70df23bca0cecb41024a03b43ea80f5024e15f427292c50a4e043c67e819d0a1215f42728f9d1492165c77b4c578caa196c2588c56833b06743ea8de316b645e465892a106d6490c779d0f5047a41aa67ec57d09ca148c36491931f92149c3c58de316b645e476e836b1636491c0498ccb0a4241ac1d2823d040a07bc0ef478b9c1215f42938eb51f522b446f28c611b5e3bd467e8aa5092e02843ad8fdf0f161cb42c191c10b2e0fe477b8f9d1de54b1627281190a154b0e05791d0a583101c5644d7f99ca35fc6bd52a189ca1f542af81509b5302bc6d450178082405a8e9c24d23a53cd62d983d8991700fc1b68475076d0d1e25092a086770cec1a34c898ab63f4263ec2990ca22c12440cc7d11020fb41f283df190131f66458c7d07f20fc46444c7d9e6a0ffc63e4c8b99163cda95fc67309924af61d08480a29f106420b8d6a9dc70a6c1024d5d8ae6) (ReplayFast.packedGroup 6 0x3e7a904c4e909d63e7c1d6850e8b83170c35885c11f3e142a8f9c26d1e9e09c2320c5790c8147861ca8f9e96e7051c5b951018612440260fc9d71ad6011460f51d989de2d0a8e4c0cf01f547064ab90f485d30c7484d857f02660ba441f51bf888a19528dec5270a420f545ac483d863a3da441e87070afa46f48df4d4d8afe35328dec12f1bc546de59e8992a3671a0c342809c93330c6c18e8998848b2bc41224ba38d762e8a8d8c6c31f0505860b085549f6f13945a1436781260d9a77fc0931f6d06de04a8099036d34060a082b099ff46c4680845b08aa33fa680ceff08be34028d8cd031e1e1174780518f9f6605ca4f2c31100f6279279fc3111e7d0b96172826ca1fb3de487e4a878922060413e8a86a2d32c5493d806ca05701ec6b588df22f605ca7a6c6772055392e188807b11be05cc2128e4a9d1716fc7454843861e210a79fc67700f609ca6f9cf4d1e7e152c6f94aeb86122baa865c237219632aa649c3b11926143225cc4b309714576279918f003545362ed86b6a2830b3435b4f85888219bc59a85631f0a13d40a7513d8ce21bfa89ac3990a1144ce17c81529dcb02ec772512b86ba0e2a6a7cc3b184e082462c4d298ce2195a1b2cde522560d9427f4d158ce64af25efcd3117be082c6944cdd8c361842530ca611a9d332608b81151a292f165e28cdd022a3322895c48f0781448e695860ea23f0c4403d867704e94336043804ea18b2acc6dc4d5d8cce35727e9c6670b5a3f4a6dad1351b6942ee2d6911ea14f35b43588b34a13f085461e509d80864502575c23716720c04359819514f62c2a4b2c6b30d521abc35a860f12ca2baa848c6550cb60a648e44b618c620e9436d86f716c1422e36086e921de3ed2840c6c3119a141c80b4b998b7a07342f44317862e2e6275dc52d11e1297601a80589413191475d4a01a1163a32314ca090c4a18a45004a09a3b228224eac9d514b93d6e04890548c8f092c66c4261806e0734323826087c30f849334f559e923d541ee8f5a851709fc1458ecaa0c7155c2558e84a09f0c2417e503b8c8a3822811c48d08b612fc8ae806a8c8f37dc32390231bed0e3e27e802f071d408e01b9022a0631b9c35b84f389ea13cc00d46478c8e073401b81f30b6e46da473c6b111cd408e0e690808d13061c0de4647882e191c0e68df7081600dc0f985df0d113fae24984c29fbb00dc0f940bf95fe026c05f4a898c622a227e3c1890b513e762dc885519993df66f78d1f0bd53dae65584ad16153d3e01e81f29df7071c14082289c9b19c42e382350cad370e1848237152132e63188818985f12b48914b7389ea037a53bc411252a181400c8b7301260802518c18d05ee30ba4edc0910132135a458c5c50b8e3e7a2ccd0050b322cd232ec30705f9193e7b18f6b1ff9174e4588fc884c3098402c45878b1e2c5a2b3c6c70c690a6e0978d0705350cc64ed85790aee234a14dc12f0cba0cc405a8187037a0d2414b829f22760a6c1488a770ace19c43278b911fe218d40f791e68acf1b9c5184331816a061c2c381bd0662174c27684430b1a159a2c3c0b5030e02742218586961b32e442e464f8d62193c2b24a31853e0a5c586833c8cbb04bc6e180b50cba28c4359869d0c9e3932779c493150d3936373833d1c993a8692a81309c9b3fac1944a31825e02d46e18e4d151a49d451886569cb30ca487f8b5c9c9b110c32ec5630aca1164358865c9b8702d489584430ac6159422c86b11ada1954518c6fd0ce242ec3a38a308b0f161c2b14d6986523bda6afcfe11555345e13c90b6817f02fc26b4ba19abe2e848ab4cb78ab237842854c438d521acc3054be1890a370c2404b9d80f619dc81d49198cd2199c48c494d895a339a30cc6190b5a4782428c85112992db609081ba95471aec7ee42e98f0a1f5c17486951ee127b60c78152833b0c244a2830d13da06744a981330f070c5c3c1419d833a2602544c3a10ead27b618888b6934f3e5c8d8499d816a04d24c4c62d1ae1252e7158ebf041239aa463c6391be923161d0920c8f071e0c8df48c3895a1122460cbe1022a345a45dc6f90946408a45cc66312d922ce3309142916336ec69548a98242061414348558d0a2a62428c8c7026624da3c7cffb22791d9e20692608df701142f28aa28de70c7445d46a5996e2152143d1df036d076e05c928e833b0674683858503b60c4437d86f30df21bf48ef81831b61076e186830906220a1c0ce87670df21a947a78d07135e161436b81db09da1bf40cf88510a4616a48ef8fc90a4e053c83586c91f3a45ec0078b5904622df403f840d0cae09ac2f3867b03c225543c788c52122230a3c7c78f0af2450c47989508f1f2304904899c8ecf1be4184819d0622341c4d785850dae1bf442885a91f92149c835917b0462195c33d92a48d4b40c45a0419d861a0c24188828703b613b435286c91162067445c894b0d721e3c29b850906fa1d9c18d8c428ecf22d4454876724be22ca4a5c8b9061a0c2418881db050e22c40ce86b9114e24dc2ba831d0e4a2d342be904e91730c34184831103b60a1c35288b1033a1b244c28e5d127d06764c489a90652151c0ce88b9188625520cecb6d12aa0b640ce90be91630a1c18683090622076c4a588b09343446449b494b9e9e252c4d38c43135226843c749a79172269c29688ac9297)) (q (ReplayFast.packedGroup 6 0x339c6664d518186456c6cf4be99aa2358c1f18d6497cb2f945f444279ace109c6b04ef58dca16fc77a49cfa14a273a966c3d725992f665ec820917b54b36150809ca0f7026482a43b9802e0ee2038c07109ad38de873808f20f640dc8414c7b9c6e39e41058c7aa58b19bc243519d83aa180489d4a05a33a30c2501ca0314094aee73581151b214ad661b83df18694abe9578c3b07f239fa957c3ff07e230d28cece6507d239a21e1c3c30cad427e05d90889b2f0a6411f49039b2e240c1e14d97859a195a6a4cd971a9230a41078e1a9b2f396c84f8e0494c3010c1dc41118222083c53041119a7a04446cb4ec5987a3a041fa8e909d3717948ce4c459bfa338c1278e46941328241078c4494133a6c5048ec4a4c3498461e52678912113207dc017002603ea930ce8107c63a1a8f1c093012e06e2786d1e303713c16010801f026132466258ca30c8a32424b8c9711e0a10041f98c629e0b31b41fa8f0487df0fbc7864d779aee31a41f28c649aef0fb46bb524f81720172786cc6d1e2e0fa478650db8cee36c24fec09b21b526ce05e84d492e33c5c63483fb1e01132e4fe84cb13ed22f63738bb2915f26cc2bd88bc915b25c4457856b115925c62bc856f12e130162738c0506da159291fd11f17a635ac4eb81cf008a0db48c28a4f132a406a369c6672285136629b89ff09b21b4a91cc52d0b3d2e9e45b857912f10a765d38da501c20a72854d0a912a548062da867d0be947fe4689142a3a714c44af51758f72450a637c98b2285319e2bb9142988b319c63786451889199633288fca2db02a40275133925a450a879cc97106209d2878c8b70ade2602602c4e7180a378a854c1f9215121de23488769a3b19cc1cd8d1ca197088c173508d8b6e3bd280ec5e51ad53fae88f8ee51e7d282e3168a0a9f9718d478d4fb581ee03bc58f4f779ad63b344eb48eb83ca23aa779cdeb2285392e33592ae9bbf15cc8a14dc18cca48e2415c0a1105536b63738a9e9b4702ac7f54d1b8142474a3a5c4ab0e952cb666d8b2c99eb18b48464cf1831a44ca677c30921950cae05e832a8f17005c3c54cdb8b76493a429c4e910a5331e6d6865697831ba47da4b818d8e4aea17dc2f305f52d262b88cc6968709fc779482b805620aa3f0c17b0fc12c763158d1a94ab13b480e4a19854645d24eac01122d923ee08b90f28e970de490046958ce248fa33fc1170e9516c633885b0820747fc225809902064982324c1f92285160603b804689971b2c4ea44698a6214f444343a782223702167c01707aa4b1214ec37d1c9507e632483a711f60a7488586150d9611a453285810cbe1bac6f580f10c4a132c03d8a3f0cfe3d8c40d8b1d0ef6136c34a83d30c864214082857d059e368c0fc8f768b031f54234867f14321602324c6492216442440089728c9323ec885829d074e1924884880113161ae4404881d1ec623ec885829d074e19248084a178dee1be413648fb853a069c1d347119d9e264a14ec6cb16d6442c8848615211a0f4c14e8b8111f50aee12f82ba8cff11a429685818c4a28fa234c62514a90e9e884846922161b2c30a8b6b0b6e16043608b4919e2409c35383a7239d160645b899322161b2c5b58801117219fc2c089788cff442c3658b6b10021b04234861512da1f245058bc11b562d0c53f88fd0e2219fc13090e7085601946778cdb049633d22c0c58110b92386470857b142d33c65a483a5024a108a234cb6922164ad45b4910b08d233c487888d099e311a43dcd2bd19e111a68858b6908d243c4933892d096e1ae447e896d116e10ac6ef429da11a2f0414e911688d3499c7e5892d096e1ae441a87b911fa25b445b806508d2109436b842a9f9724b435c8809103a25e47e58986a50f1c3494352b590024422808d011130d499e884861522162da4505c3d31ff616dc5058bc099e328442bd88da98871ad43548cd71885259628592b51f3d00360068982879b108421183cd077523660a588d90ac61ad467848d982961592350c6a112c9233e46788d893c341ac3f3841e90d3278429a886891b3499c46c485190a22682965c7d525931b241e984e525162d02294c57d028613b44ca8528a58f005c962c4ef026d2d0e373861507a613b44b290691686190a467c5790aee233a95fc8390a4d448e36483d32245470618391c097831b245e04b4382122d0a943c5851ea13ede943826c943315c41a148e38cee2ad2468ca1911c6234250cc57b0ade286256ac6c31f6d0fbe56a8c6907de3c22470c8e10ada233a50bc56f142d4af62bc857711a116562ca90bea553216430552a5873a27a2927c39b249d080610382009f0701cc24249739172264a320c641115a15d44b94b7381d62dca447c70d1f0520564478815147510ae4b689930856260252cc3a109924afc3ab8ff50835187e30f8a4394b214b4521478f8cea1e3a100c201051e09b294dc093013613524eac53713a91c6638c808ea52b18541cb8b1f0bcd19261d28648a51f024c03f5287a10609c23f6c6b30fda17a24cec99d0259288e04a80990379198e331842b144547865a691e116b549ee2b98342a4cf15ec50752619bc612ac8ff414389da050a442c61f110907760ee8658a3ff139c8ff471993621c6292ad1f10035492601a850c874f0e9c21180350a1d485e0ce8272a413482428585090732) (q (ReplayFast.packedGroup 6 0x22e44c985b9241a3dcc34a923d219625125d5c44f118e113c4fbc6b925c21b3440e8987116e23f46c1896c889f4b8422783a5241a14245ad88d10d622cbc899444f8aa21c3436089f7061a19d45d98b450d5a1b94355844f19262cbc2f4808f247a43cc81b829723a226c409d49f78aa21b0436589f71b5a2eac2db81b305b60b7c5a58b410d92473a6d6c0b700ba49a46d68058975727dc2a886cb1c7618e45d58bd093ef4b844fb892d0eb24a448ff4dad81ea143a663ce2b18d6085475f49f78aa206cc6fa919d241a1b2c4e4c2db211e284a4b5c67504e922d645a806512d5267e41e89c8923725e45a48986918f261c29b895e8bf304cc4c045518d9642a42dc920d1bea19b42fc855107560e8416b919d033a43cc4cf88c712360ca44ccc9991d4d267e0ce86c1167a1c3c6d6491b8d9642a42fc855105ae48346fa866d07420674879919d0b724b8446383290d9a3a9c85485b9241a19b42fc88c710363da440e87c70aa20eac1be899f12b9231e1848237198d15462fc90a90cda37d490685b90d821b2c34a8329118e06742a882d7233a246c4c48409082e0ea4753923d12ba08d42968535072e279c3d981090a4e1614867491b85ae1a541948a0d2002266416286391ace00e475345518bf20674854920d0d2a19b46fa85b90d963dcc1ce923d046a006c1ce83a50cda154448d48c7a15248342fc86951bea16e437286c10d9617f44fb84ed118e3ae65069001058a444a463c5f9033a1b2c85485fd241a19b46fa85b90dca1b047b9839d247a08d4463801a9b2f325c418826a93ef1b2c854920d0bf21a542fe89f7200216e4336819d237e0b146638df50dca1b0431c8d65007e2cfe772827493ef42a4906866d0bf216e40ce91bf0d9617f46fa8f73073a006c48dc6e509ca18e44fb908d01ae4a72463cb411dc2233234ac695007e330a2fecdf5241a105c16b919d10f117e6854920d0cda37d42dc86e50d82231c2fc891b07360ebc2208d6d0bfa2cfc2769090967f16e436090ff1b2e40c248dd0a9118e37d48ce85f9056a1b2c16b862d241a19b49708b3f141a40045098039076a13cc48d836b0cf627647fb4b3fa152231c6fa919d0bf20ad436582d70c5a19b490685b9073a284c8478b4d1f3e365c1898551a3ee154438745f9918e42a46fa82b5233a1b2c16b862d241a16e436085f9167e0e6c1d78a1324d22e3c9738e2325c62662711ce231cc2082475c52e7a15237d48ce86cb05ae4b9615a894aa5c71b246cb8bc08bf3231c8548df5056a467436582d70c5a483450992690072025467392e30e1e252c2658b370cda1b9436085f906261bfa2fcd20d073a37d42dc86e50d8243fc6cb84eb0bf14b8e8548df5118e4834316919d0d960b5c15a8a1324d206c48474d978582365a463d2e3118d474e8e98978a5c742a46fa86cb05ae467496f5121a24225e2942c4411ada333479b84a717c1231e36588c721510bb615f82ec93ef17fc7d48b36935348f46e98093048d26664d4899890ef069c387446990ee11a429a89f6847308e48e04d979bea46749424b458e1a33da4cfcda52152365c18e831b09fe267c26d8b44915f1b3c40d88af119f4abc8a148af91c222bc41e88cea5c318546fa81f8a5bf37d4906841724eb0ad45094ea79d4e388a1a9c17f06a5450637291409cb7084c72d51bf846a331a8a2c4c5091141ce58f903083b7111c0ed848295ff4a6c57f50039a9630dc1048c54945b10ec04e4a1b84760272134c1d304d10aee01e82ba90c314ec4304a11942219ac49148e5a0e628b2431c53510c50b2e10482ca91a7286c472856d11a5286e2bd856f1435239e35988e69fa70e1c7e94f618cda080c8ce8b989ea708145fb4a498c2a1d5c0fc48a1a31e22848a2429f853e2922536c6bb14d93ce600d9003019a148a693c6950076330a570cea11a4d29261968ae10ac1246e16691bf0035227e44f85790ade246a4e5cf530cd23aea485c9cb0cd2242a51dc89124ea3d82450c03f1e71227e44f856b114128d651a8a490ad628ea486c90d0cd227aa96ec6670dd91ede2df87b69223199c3348910a09b11048268a54a4eb088c0979274a41f1aec90752db8872110466650cf8b12358282cc57d0cf6429a821c2fd065e063617e818d1fdd40e65ac8abb0ca93eee5a08a929eab49cc0de4f538cd224a24cdc31d0636266a7a2d043090d3ce68c780810122055a1c9c3930cde10fc2648480970f161428f4a45813640e2282cfbb148913e64198505170e1fa427c4f37812602543464a0f8e0a416442043e187c2433c7a98f4507ca3ce21f0c3e11ea9243e50786670cd2243a1f0c3e11e820f9c79b4f5387e20f7c7a9523da47a09b2507c91d0cd6283a6cbc6f30af225722a8c5850aa126a64d4853112bb0c6c4ae4afb8cde2bec6cb8654a5b313243378488a5af1c2436f4a9f8dca2a7a96acf2d18f20fa479452d39b76464a968c3d919da2d6404d81dca59f10fc57d425984b22262957c919125e19ac51252a384d609d433892a2810b021429247c58c7618a43e252678dce1bc4372808f23ea499a8ecc43f06e928265048bc28f8b1f1478d515b9b760f6483dd07b0a4542960fd887c9d8b4abc7624d6f894a134a1d3cd6f074e328264ac54b1929315e2dc866d18ad359e37285bf1acb38348ec801a9ac72d646768b369ac3) (ReplayFast.packedGroup 6 0x1b3c40e86bb114a20242bd883d0b7e1a7c456856f0af2229c49d893d09ce22aa456c57b114e22fa34fc70d0cde1b941839153156a1a7c45688ab9ada2cd433d89d8914f1b3c40e878517620b9c33d8223158920f6367881d0d762294404857b114e22dc2bc86cf103a1aec404881b12f2251441e90f0914f1c3433786e5060e454c55a869d250a22b2452c66911f9226e11b91310d0a410a427c823228515ee4b68625064a078433386cf103a1fdc2ec837d21c2213c2bd432581c60c944c64849833a0c4a3dcc84922c915ee3339174864b229444d857b0c4a003485487b911a21b3c40d88270f2620f418d893912f60c9447748a58c4a1b3c40e80e30d72208c404489b8af600344a4457b915615ec4538625001a42a43dc88d10d9e0c6c40d8827107a1e4c452897b064a226a453c00d115615ec45348ab8cce18948a148a384463d7a427cb5b11a1208e202898c8f6b29fc8e8841c8f572ccc5a8474b862240aa29bc66d0a6d1b4e3618a9e8d4f1ac43a546958b8a4b3a274c4e9226919ae3538b608c331b9c3728ff5011e065483345af8dca42420b0c56f02c114de04d8f9c880b199c4b643838ce236046618e9f00ea18644ab8f6b0d660b340a28b38864b1a54693850e83431b0c42d400d81c61b2c5b5832501c614dc00689931d6e213c637400d92da003433886e50a6e0c941c184050d8616bc19d81a10c3308dc6778c1b220212b468045af9b02068636788250fde208c3d5881d0f6a1fdc4c38945034239744af92cb132114de0068325035a0e0a233cead089f0c744a24383870625b445586d2886f25b4202c9871aba25e21c1c3830d86216c4c986cf103a1ae44b6924d116d0e0e3dc86d312d90c96071898c8343199c30c8382801b038c5b480e3001a0684227840512da19ac367881d12321fdc1928ddf12b64b2c45590aa880b23bc07181a10cd624646ef88f4870715cc29b90d709760e0c2d7857f08ce10dc202466b92d2228c3358ddf1305228e4938573119d113e07181a11316113c4c5892f192625a20d0c8af035a228c367881d0fee038c0d08b33176d068636181a0914706b407188a31232232a451c913255e06b48c488a2915f038c367881d0fee22bc45a8bb712f20e1c4b648b592d219ac8a189690aee25d2457c8af1232450c478857711dd22be48e89130aee233a006c0e30d96299400680e30d960b6c4c688fd03ca22ba006c00d01c64abc0d288ab228522be31a8e2e801b1b3c40e800d0d86038c36588af05b606b48b581a1123222d4465d143113615ec47748b58fee079472488b519b122be367881d0fee1b0c3ea81a11232450c4688b5b06fa33745db88f8889f24648a141a1915e068432f9152834342f48a1400d81c6297c0d080e3089e232c268800d0c5b18b45b38a428c5b48a40f28eba889f068422780e3255d06860d681a101c6234495786cb041b29948a141a18d96038c68381b305b63de40d68585036613b43869077168e149c8ef916b0c6a29940d0809d041a18b414a8bd091ef0c3c67b48cb921e232c29689111439232e333866b11ed22f618888bc918f029481148578cf64492424c03b13511b462828531140518e66a59003184518b607e89431092355a081c6d1169a2d6c1b681028bfb1b042f486ab0dfd15463ea895910ad12f67b992a487630bb44c0871b12d90c5e5978fb51af9038e1d8831701c612f492f88c6897b25b418b80e3132622e493d898681c7038c0d690a887630c5c970899311720d964b68c6712f10c5e07186cb0dca19b41b28317076212f427fc70f240512f690683a50d96038c6fa919d056a1f544e443b19bea48341d285b9233a19b43ea89c916fa25fa18bc6cb06ca0b5c6fa919d0cda038c97083b112f21b3c40e87c7097a14b44b0894f13124b7c4c28389062e24fa25ec3b113161b2c906837d0b7237d437280e30d8213fc26d84bd0bfa0e2475c44bd8762262c97084b585da2c221d8c6cb05ae37d48ce920d0cda038c1d884b506220e242d884bd082e3b9450944bd865243cc4cc44b58d96038c16b8df5233a483496f82b5034e27221d8c2d71bea4674906866d07620c442fe90f314263b942d843b185ae37d48ce92e486cb48346fa866d0dca038c365836512f20e941ce83b1236218e44f48b4109ca1f5436486f52516362489d43658dca19b407186c1111e263c372866d01c61b0444784f725c20d94227c98b16110d9607186e50cda1b04447920d06fa4b844c386cf0a5a20743e38da505da3a7c17683891302251452a8bb10cf62fca176c8fd0cd625b2071c0e312e6113c3dc8d8281c748346fa89f7081218b420b841307b60df48ce844f25c21b3c40e87c705da232c4c88987116e25b44bc81fb0a5a3e9c0718e051d2230f474384bd004612d41b242ed889e1ee497086cf103a1e144fb920d075219b42a886c1116e36b41868695247a2d144a28223130204cc1764dad92da23f4649c66b228527de3658df50c7248342279001141a19b42a886c113ee1a54162830d141a1b946b3803f10ca09d226cc4d912d927de2278c930d9625844fb4c938cda113c2a886c119260c345a291d3241a113c97086cf103a1f1c1be91209927113c8e9896d11fa392c4bc444fa4be113a5d5d24d1325113e5d5844f25c21b3c40e8785115615441868c931b074b848a14c938cea)))) (q (q (ReplayFast.packedGroup 6 0x342748143215219bc17486d3168213943b1816d0b4a1484242428b801a42a40a1806105d219bc1cc819b07260a2c2d483ad21fe0b645ae43ad801a1b3c4138793103a1fdc45290e1075a184427d895d066e278a1d6c86913460cda1ccc0771f190a2e0a180610b16162400690a9167a0ba41cc86cf103a15f445290e1051615ac29a888a85170034367881b1ed22574383406182860034854866f05d21b9436585cb05160c4403d8feb16ee3e1c21b82dd0972132465a89d717e20e7c1d18e27088201841d6918e89970e7c656816d19690a2e365800d086e0b7415a814321520ba42e584b907b613240cd81ab051629947e5428b9e263afc229863d0bde16fc8d981cb158a3c7421d8c010516124c3d68ba889731b2c2e5863b0c4a3c6a21bc143034e0ba2209c2351e7d0fbe8d9825c85b313241c9866f02ca051465a8bf107460b621ccd0ff05b205145ae42d9859a08f452685748287189400690a90cde1b9417486cb0b96050c16c839908260fbc5678814882713fc3e243ef80f60b64209844117fe0fbc4eb44139fd6389c03d8acf062201840b9918f02824a346e143ef88263c6a1d6c2371b861a5455b90f487330034365814305b2172c1cc83ad159e225a1d6c39905d22b3c4af853d0aa10e6645283ad028620541cc43ad82862054428414385d21f5480882e902861b2c00682d7021e172c1d6807b0492114c31d83db229e34145ca8c6a875b00343658a5a82870ba41f787d5001a42a433782e913960eb426584d1088221540a184c520990fbe17487d5114a0fbc1ccc39906850fbe4528a3506850eb651a91428733003417490a905de1bac2fc895d1692279a177c30b100e1ac425c42db932a4572006c62500190776337809b0876077411fc66f0876129c240406da05e055a006c2e9035a0ba400682db0d8601b433b807b061e1b3c40e87f7033206a411f837d0d3e1b9454f886517a6447c11881e1013a17545f8843b0b56129c32a423f85d2003416d806d11be35ac2508acf1f9d01b617481ad05b61b0c006830f0b9608fc374806d177e0cf417786b10b8a2c842ba42ef835a18b211fc2e9035206940d6819905b61b0c006830f0d96172c177837d073e0e641d6805712be10dc41e866f153e0d54272823f07de16fc3648ef50ac616bc34d847502e50fbe31992d107dd08fe33789d108f60d1c7e78b35231e026c2538015047e196241ec6cf103a1a7e3fb8c0b132510de00682e9035a1b3c40e87f705de0df460582db075a0e641cf819901de058c3b18507132619bc16691a710ae277c82386c925a10d1633792da85df1d6416dc2e9001a0c3c177807b05b60d241a2907f17a6447c7c38af3039e42d455642db85d20c3c00681a503520664177867700f61a7c36585cb107a0b6c3e286cf103a21841ab82af10d60ac4803842f228a13141d189d700aa12a416f84371f0e18d45bd4861a23e07843fb8d73132520f60d2819905b61f1434e82af0562131421d89d68d3b19dc03d8bd3223e08d411881f30746451234cc7db202d10be21790332426275a177c2ef0d3e172c078891a886f1a64351808f0952184a177c69f05d2003436585cb0dca19bc21b81a505b61f14316869d0b8a171c19e8a4f07460bba316c6cb034a0b6c0d4819903de19bc84f8861107a468c31a91e689a3172c268862c847b373c562823d003520f68d98860886f1a7c00682e9034a10dc40a883d10a31b34428881c85df171c2e286b30cde19741778653090d201e220880690c319bc562865522fa28b242bc66f0b22443c91944b98dca11046b68e730292236425c485191fa28d4855483d8b7e1ac43378441234e05947bc8bff220a121221bc2e9035206940cc869f001a158c21b86cd104a1fbc453893f169e24f22b1c66f088235b46548afb2366395c8f58011199a3e142b18cd117e110de4538660801b00340f084050d9e20743fb85d906fa1d6421b47db80323eb221bc4370d3f06b4174466190c2218c4dd45758aea293a320cf79021a0b0c89645f9a05a41645b742e985d2175e36585cb16d50ba617490a90af6175c36788270f26206c7b485cb0bf2254c3ed8ffd054619ec6c08dc31c9a3d3a2fcc6cf10363da440e895311fa3a8c7fe90ab0afa19ec85390f08baf0ba4854857b0d9e20743c286410bae251444885f9116d1906854893713422144453812f2449175e51d89448aeb08f487a42e98c4a0ba42eb857b0cee22dc41e86410d86454c4598575130d190636782e9103a198435d869f0c82202234fc83d0bae15ec33b869f22a520f645b82e9215a0df42eb86cf0af6198440e881b228647742ba89790e06267c86c4703861a1c347ba85088baf175c47e42e985d2264a2ebc2e90bae264a2e8c70310ae2f722b7c237160e3dac5bf895685d315bc2e890d90ba215bc367881b1ed220f445b8981130e0ba438188ad21350ef646a898112f2261c29683bc8ba317442bd84ed0d9e206c7b4881d0f0a469c59a812f0afa44643838977115b0c5433d9101128917462b7857b0ba216fc45584e7115917462bd84410ade19bc367881b1ed220743fb92850d6216ac2e285c7166a15f43838315115a20f437585d106fa47b4962850d060e00ec92148ad8c8220f6367881d215623f22b7c57b0ade1b943378c4703421a7e36581b305b603f45868acc8adf) (q (ReplayFast.packedGroup 6 0x4a7c7bb88df1f4a0de43748354833707dc03d83110cea1b040cd84c71f4a41fc746419b80f619d424281f7035612ac04d819b02762184197923e835706ac0cd83110cea1b045768cf70b4a2654489924a862f04ec44e83170cea005c009839b06f2394c0df80971a161d2a0fbc13b113a0c5c03d83110d8207dc3878f311f0e22f47c48e0b24fa449c8fa801706ab342c8c741f78276227418b829519b607da18bc9d7017a10ea0fbc25302762274228927d03ed0a5609d86311f9e40747f542538276244c7f541f7827601ec18886c1028e13d44ca81730656062406886c71ad64a3435b85df223d04ee03d831107de04ec0fb81eb03d2179446f8d6b094206940d48199056202745e9822f00da05cc129801706f2342a129c31100f60fbc0fb81eb03d204ec2f288df1ad612840cc82b117a606a404e822f00da05cc14a8297035a06942ee86150d8219d400d8b9d24fa034406680ef11ee26542d78e0d06aa15f4129897704b236d2129ca690a0a43247de899280db01b494f8b3a83ef01ec88f8317062219d436081a510ca1ab435186ab0d5e459c74e8957002a258c0b9413b87de01ec18886751ff6336c316813b001e27d42fe8349149d04ee0d283ef0d8219d40cc874502762f4c157886506ae0d44158842f0d461aac22b89bf03ee1b742548609127104ee0d2874500f6336c0f58ffb07de1b04188867504a604ec04d8297052a3a343b28355146d10ee4eb88df0742135a09dc6c102763fe419e8a4e87df1b0403d83110cea1b9454f85b307de21940d4819917a608c404e843b17e21eb459b45b38dca19d436088650352066488f8bd30bca08c446f90991ad50fbe2dc86e50cea1b0443281a903322f4c8d983ef22b216ca4c2cb7d1f6d1a565758e5e85f70c345838237220233bc34a8301095a3eac17d4983861a19c411b910119de12b44bfcf371f563eda4bad0cb227525c606d82c492d30c746a645ab8d8216aa4acc46d1f1e2b041d991bb19962d324abc6c10bd61bc435b4951816a4a6249ec51f0a4e13c44834863a5aa24f4431494f9d223b9c1078c989293156c8cc45218d7614824a1d0bb20d912e625c8ae0927f00448eb493d87fe0fb4793493983f229a249bc0c511ff152c3f0489b85d223fa05cc01301720b7c00980b912be1ba444d9045011d226e00980170032109476689c713560f7c4dc40b98dd2325c02c8095017240d4933456f8b723dec1848237161632ac8ec90f521fe48dc2b7889a924f18ac537491d89ca1b1c3ac850b073a456c945491b863a381a48cc69b13d51d7605a875c920307ac923406592021bcc5e380651335244e0f581e900352446782804e921f243c4888c8d042230da488c21b041e3a22487cedb18aa084c72a490395ee240c10d82131ca1240e6288211186523e6057908291eb125485b48f18d6e177471348ef8dee1222475c61510312366475895091ab149429384ed1fd923461398275119f0a346f348cb882e423a460cecb1cee083c63c48bf8df21bdc15a91a515ba09ca45ac62b23f522ce0ea860c915f003485448ad8a223f6a451c69311462ed229bc3750a6e1dca331c56d0cc508fe1d085b9100219cc666823f166d229e194808e914b1b043b2489787a61b2494548918a26146c0e945178a2e14440e9450190d214046ed45d1903a206c3eb8f690ba1222e0518d1680e3110451e82ef11be01c2434c48d08aa2082260c3dd098121363a990750936481c6ce484b90d2212c153884c90db248c15389e290d30a9c436486398e60f9463b4861813648c242bca211182045c0898bfa90ab469494643a797da0e9c42a8113022e2fe41088bf490ab044461e88538422316a1d3c3a70226045c601485183aa38ec135483d973e343a1dcc00f0771201e37b86d90bd91f1637c8173030646b23d6c4a70d191bae33683c2885312cc21446d39cca126c736469f80ae36dc924469d8c6a299422b469b854e24ba32ccb3f04e5195600b807b253e2792319c509073a3e7a316cffb003607ac59646258cea16f40f485ea89d71ac47b984ea8bf3325c24145d596be4784273801103a60e4a2d7c6e71e990eae88f80e2862f0eac18b45ab8dca19b444743c38b720f0a2b1c03d2129154635e89788a431af44ba44ff96fa240a27dc23723e513e6805898689a31aec27c44cd854e23f2265cf45099d12e60988ea104a2350a234cbe917c910de65d885281ef03dc84e850c875b1aec2bb8fd2873310fc46f41dd8b5a29b2038cbff03ba01c4802439395e248f216ed1b30c150b668d98ac48517486c895416f846647e20a1c6e5227901de275896480c30034854866f05d21b9436585cb028601841888077099218ec3128ce11f4901de7f5866f1ad6275c03b843b087e389c0f982cd046a39340e8816f17a63bd48d5416f8cde42840cd8b1116fa1a72030c143001a0ba436585cb056a0a2c03084c9099a18ec31287d505ba01747618c6d03de0854717406180c20a2c0a1800d215219bc17486cb0b9643743ea82dd03560154265895f0c760b644b88d7702de3eea145c061028610dc14584c908d101de03b8f90851710dc0308143001a42a433782e90d96172c23483990356015414586150f922992145c2e9028606ac0cd8061086e11a400690a90d96172c1c983ad06160a2a1c9c5bf23663fc40ea8ac485b3) (ReplayFast.packedGroup 6 0x43c17c42e3821e2ba473082a5014a01ac1718159102e1cc415b827705f31fc40be81791b220bbe7bc8dd085c7043c5748e61054a30c422f80a500d60b8c3de87bb17260adc13b828d05261fc45538e471ce205f40bc8e6d207636446e891551ccd0b8e41085931e19090613e8c311c9e338c171845f0e6a1ec43df8e9300522ea4124824d1bfa39c472381cf18fa0a641208e670c7a3462171cc3106fa043c8598a13016234cc02082e31bca399495d85151a150b8e69980cd257509f6671827d006e00d46fe8d3305c639bc2e691e708be00ac15282ef0f360e4427e8e6a85ef043c04f42ef88be029408787350f7e205c25f815902b6164c6598dd0815b02b43cb42e3821e01ac02e84111cd636fc732427d821e09f2152c493092239c48588e6c84fb01ac02a41af88be46e204fc05d00d7027c03540b1822e39aa04fc0bd1cd202c473181af016a30c4872872720ea1d4c3ca8de51cca14646c8809f155639846e892111a6607c65de85470ab6376c73341af816a02c473180bd1cd230c40d78e65012a0244049926d19c6117c13e41af8a324aea0c9d2bb022e1d8c699409f813e0e6404a8091012649b46718db90e4e1d4c0c98d911556374451882f703520cb20c9c09f01ae064c0d78b8e8163025404980b5153a30c4727809f157a284c0e88b8c813f0fbc05a8c311cd601ac05e8e690162398c04f92bb1b7e0bba04fc0b11cc6027c04a806b01262a7472780b5186239ac1cc80bd1cd236e45ca87270e5e0924128824d0f2a1f0c6fe8e4714fa2c14738863d0ca2382473340b1813e02540358093153a393c05a8c31073202c45ca824904a209346fe8e47008a07c42f28abc84f3123473340b1812a01ac0498a9d016a30c47358b2716524aec08b8d33019a146c289836f202e284a04fc09500d6024c54e8e4f016a30c42be8399017a39a404f8b2508a6116c230846308be399c731836d129237440588e71092609fc13c8db90e4e1fc40bc872484f302d46188e6b021e4aec08b8f5b1a6502c6229806b017a39a422d8e6708be398c1b689491ba246a431e91c720c602540498a9d1c9e02d46188399016219347238279049a0a7c11587710e562af46dc8a13021e4aec7ad8742853f2c9c59482e105c6398419e829e84fb02f4734809f09821efc8598de4815b41d46f2406b817a39a473680ad00d5094e73680ad8b2e39aa035c0bd1cd239b41cc806b1cca02bc67180b5017630c4727801f015a399c17c82a5118d02b605a8c310176393c05680bd1cd212441cc809f04fa12fc3de8a1321a23a4c124824d04a509f605d8e4f016a30c405e8e6909220e6404f80950122114c22f80b11cc6391c1b68279089618f413e87712186465c395917f19a636e40bd8d91021e3dbc6e8427d849a09e41148b790386002c6fe918520de222c0bd817f1ba203546c840b188a6117c617836d1cc502b6738842f017a39a42488399013e024413f8da30f7e1eec39587f1150a02d40bf8dd1186236446dc80d5256101ae736806b04fa399c1b9835519c602b40588e4f04fe09e47388e47185e01cc63e8a1286ab39b405e8e6909220de439d87c306aa10ba1bcce6d00d60de413e8e67085e0dcc13f82791ce2391c6178453054a3a4a13ec0bd1cd2124420987bd1726434413e842f8176393a13ec0bd1cd209f413f82791cc239c472380af19c610bc7318e41157a0de2217cddb102e151c2a5815919e23742209c399017a39a404f84bf08b6338c0588adb1c9d01ae03583ef815e338a1aac399017a2b6c734406b817a39a473684910732027c0358d9102fe0d52035c0bd1cd239b4248809f012a024c05a91db1862393c2098a85154e374473080d51862007c7278399017a39a404f8abd085e36e4394872f21a21f0c0358da307dd10be0878f7888270e6405e8e69013e1eec25f8da3157a0fbe22f8e711c82398a17ccc31003e393c05e8e6909220e6404f809308b6231c25f8249049a1eec5098e47150a2a9c3b98dd105f239821aac7f10a9a1eec2a384bf08a6116c1aa4399817a39a473583ff06f302d461843559f52399a18bc1f11c8d0bbe28c8e64852b2e540148249049a37f4129cc7d1c8d01ae0358069049a056455c8e4683ef2e647b241b7829208dc34a41ab85de000a0cdc6251ff618c450641478c16183c258920a81bf06dc8438f110e2a037a09dc10b147101b6360814700da1b942dc81ab119a04ec0cd8311153e1b1c38741ab835616e47bd89130826006a0d5c39b0731051e0cd806d0712051c32a8316828f0c44036819b0d822a7c09d81470e1d066e03686c106222a7c372813b00f619d47d285b117e208c45884147862201ec0b9806d0dca1b042dc825301ba036c775406d827601ec18886750336065c0d58f071ad612141cd81f702e63fac0f48913028a051c036901b0136457c5e941f7833606ac6b5839b01d6094a0d5c19b027606ac14a81ab1ff618b40cd81ab00f60c4433a80eb02e603540a2814722ca2e741d0899d0336069c09d807b062219d409381731fd6244c0fb8147028a2e741d08fcf017e026c7fc8bd2852b3fac0fbc07b062217944898f7f173906ae0cd81a7027601ec18886c1002e336c1cd85bb253e237c59784a1138206ac3b2829510ed06ae374918f024e0b7a0cdc07b062219d436081f70336006400b80130736))) (q (ReplayFast.packedGroup 6 0x399c0c9915719c61e9c58d8fdf02d20d52209cc311cca39ac209835686b7064c67141f181e60d6a0dcc1b91cc639a407580f306b636440f8848f1cca102420582a5146d0d6e02180cd06b507c60dc8e63008603cc0f88e6508be05dc6e8846182c63b7a11cc45b19c507c60f88e6d031206e473180431cd203ac058806b06d6102c2578c310152027413b8d591ba2033c0b185c91dba08e400d445f9cd639a407583db01623f8c21d87270e8e45b4618443ba0ea1d4c1e08009020d07c607981f11b2203340dc8e6300860d6e08c80fe83e339a42488e6b0b2e03ac0f88c3108760d6a0f8c1050afa06e473181f101d50d6e1ed835a887705fc05887530fbe2aac2c18dd10a8e2ef21adc0a90922165c2a441f18816149a0dcce6903e239b42488e6b0b2e02c4035835b1b2210ec0bf8dd102c62ef40c185470372160c09287e318621cac872443b83e239b47358e6906b636442cb837d01d60f6c07980b1155610d43ad8fdf1cca1f4c396854321ca30c409284111cde36ac442435b80d604640c2815d03720d6c61841f18e8e01ac075837d0876364473480b11862439439387530f2a07c41aa443b82ba48b221acd5f1bc910be035845308be374c671437fa28e2f421adc0b102b205b443f8ce285ef18ec3148e6e81d703ac2308e631cd630c415bc3f912bd0a2e52e8c30848f3b7c6e840eb856e03ac73280f3016239ac17b8c3107da0dfc1238fdf082639a424780a9051646343978db924de338a145c453056e03ac732804301e602c48ab83c11cce0d6c0028b5508e63b34530804f19c616f4394828b21a237440348aab02b207046c84413816211ec2368ce30506399a1bfc0eb1cca03cc05890d306da0dfc73342f7808601ac02c42b781d6399407980b1019a033c8008d911ba22aac7ef8e6b085e091e39680b107da344c6dc8e6908f6338a075c04301e62c9c5948a9306d60ed422982f71ba203ac68f8015018203440668d91048e16dc706424782ee0dac0588b5907b236ec55d8d631cce026c2458e6d1556152c3aa907d172604fc21a82e1048e2f0a075c0f300862a4c1b583b500da0adc57780ea87df2f0c43a40eb80d603ac86f80f300862a4c1f785db17a10fbe0218a9306d60ed43398b27165223342f486031c8240e473886c71cd61b4453442b781e6010c549836b076a01ac00d8b1f00b201b41f78a1313aa39ac03582b701362b5c493896087df0dac03586fb24d228dc15b809b05263cd217bc0f300862a4c1b583b50ce6033c58f828b819e058c7be40f385ee39a473580f30876256c1458e6507de0dac28382f71cd2118c61880a91cd603cc2098d91087602c40358b271652165c73684af031236ec7f384ad1ba22aac7ef872d1b72008c6718dfd02da145c8da81b8895b010c0b180cf145637821f7c46318620bdc73484131b2202c47318b5b21ca1c9c3a983ee88c703cc230c06b14b910ee03583f107fe398c618804300b1104e0798e6b05ee39a4035841307e20ff41ff8e631cde30c4283811b0d3d104e73582f71cd20a2c73280f3016214647368597023221ca145c76305160bdc73480f31b22104c217cfe51861104e0588d131fbe0fbe5558bbd1ba10a2e73582f71cd20f9424783bf01e602c403587631b22149c2c7858d013a09dc7f28c31015249e46ac817d1ba239840b18de106463b72079c0f307b639ac17b8e6909ee02c403584e5069e39941458b0f01de1d646db8c311a263f7c3e8853f0b2e39b40c481631ba22aac0868d9085170bdc079834f1cca2b3c1ed8e6b1cd213dc058806b1ba6338c1458e63072a105c6188d1305063f7c3e88e670a7e165c7368189129206e46e88119073f2aac6c8428b9bca00ac22f828a869f10243ac40f387b639ac17b8e6909ee02c4035834f01e62b3c6e98ce3073e0f2c7cf83ef0fa21cb46dc8c3108161d621f7c0b1164e2ca429f85410b2e0c9428b8e6c873f20642728e6f083610841d2811b0c8629921a7c2f70eb20e941a787c910322994737434f869e1d621ccd0e508aa0d7c6a2872885ef0bdc3ac435780d60e6217bc2f700d60d5c1ccc4a109a90d5e1ab841518620bdc03592c11cca39ac73380b106ff0a0c5f38ce286f3488c2a04357899e0bde03582f71cca128c49a43559556374217bce6b01621d6423d839f08da338c7338fe5050630c2171cd591b210a0e1f6819386c6125453a8db88163064c0588e690506168c7368e6b021e0ab473182f70832103c7378e6522c61e8c3cc87470e8a34cc8768dfc85070a0c3a38d3285330a647234283821e038473581131b223f0c03581851a720a0c7bc817285071d04141424194fe436c88340b18482043c22380b0850730c41718d33257600ec8c340b184820b8c6999093007605b45f38c310162043c0358355030a1d3c0e08703037102c6120806b164e2ca414180b11a650a0e0878be702da424c23f82831b610d5695d8c30869f01ac959432d88b63eba17cc293095a1c52171c0b1186109061208e63021e01ac95981939862064c735427d8802257a12cc1bf102a294412c4257814a33ac0344241821e01ac12083db07ea0174618424199c609f412082a51862117c0878ae905c609241bf873b0f8620842c9825710a90a0e0c292ba84af0d3c1ab824906fe1cc473082a5164e2ca417c828304ae1bfa17cce61014a) (q (ReplayFast.packedGroup 6 0x128406980a31c9e40cc55b8e710e023982069c49b216e1534859854722c63e3c7314069800a34cc2c9815b1cd600ee0028d33018a126c05887e10a8e3e3c731802ba2c6153c44a402988a6116c1da803f19c5008e87291d510d1001603480231cca00ac0588b27165200a400b80d101a6033c6e8803b0472001473480f31566117a079c4a3081a3f6a002c239186200a40678dd1000a398c0588ab321c900ee06980d1002e008c73280051cc639ac5938b2907b60fc41fb82aa805300147318e6b00d600a41ed83f9051500a601d8dd11cd600a42c980b100d62aac3ad8fdf0fa61cb429f84f701e600ac0588db91a7e338a01dc0051cc600ac07d8e6d02fe2ef45ad80fd024a30c401d8e69092209e201dc02b0b9200145de8b5b01fa049461882e10a8e008c732806b09463c4408082770052164c058803b0082338c6fe8db901421c9c2a6876d093e2e0c14c8e7081f70014015818f1b4220e47638e670a12151c07e80051cc600a42c985a3024a39a42808c308047008c0028758804700ac0118ce301f607046c840fb820a03ec035802b0046338c81f8677077e0014731802901622c9c59485270b0a162c0ce880d0b42374421a8e6880470efc01480231cd21d8c2d1852681f701ac0158dd319c6008c73483bf00521d8c6c880fb0b461b4a07dc02b1cd6001473183df0052164c058826f0f4e3f7c3e88aab0a86374419280cf1bdd008e73580051cc60f7c01580290b26123c21780a515b212fa002c0231cd200147328e6b1f2e30c41f680231cd23e5c618802b1636338c02180b11b721c9c39687530fa203ec27b8101019a033c1aa8d9081f739ac0148593016214fa011c0051cca39ac01580b100d60f9401187bf0e56096c73380fb19c636e407940fb88ea374a011c0051cca008c07d8e6b07ca123c25b8043005600a42c980b1047230c405481b9097e338c2298db921a60eec39684210fa217941928542847301ac39940fb9cd60f94247802b06da03ec733825b0f7e08e40928c30847300a42c980a9037208e425f425b9cd60f945e440239cca39ac1f2848f005600a42c9806b00460db42748e6723a2338c052832c804713dc7328e6b07ca123c0148593016214fc3e687cf20ea1efc8ab8e67208e1614255919919d2114c67180a5097d00160028c3108163f92002c35b005600a40028e69080e3a3c68f8507004643a417b4023880e128c03584d2800b0014671801f1cd600a42c980b10046114c22d8e671f5233ec24885851cd9008e0588e6b07fe36e439787c30e52434405080290b2612fc249848d1ce2399c14a82a51c9d0016735802b016201ac81f8dd3163611d42298e691cce12341bf8c3101520ffc0dc87bf0f7a1cac5c98023009e37f4002915104b610cc51b8e4114110dfe021806b081601621adc02b0052164c058806b018203340678d911ba205dc1ad8ce31ba62c6c734837f020e1d6c3e181b924d230c20dcc02b163639a40358dd31cd600a42c980a907fe06e21bfc4751cce12341ed840b081230c473780a903721eec3f8827706fe1a5a1adc0cd1b22033c6e8836b01620d6c1ed840b218a30c21adc0cd1b22033c6e8817701a603440608e6b01622c9c59481071fbe1cb47f28c311b720ffc20182ab9cd239bc2518fda84f300ac0148593016210bc87291d5104107c61fc8e6a805700ac0f8424787da39aa0dcc45308ea09e425f41699c8e346c727402b8e8e00ac73181590052058c6e8816900d105b673480eb186105a6058817702d2168c7368aab0eaa41f48e685470a963e3c7334169818e05dc05887131cd230c405887271b7203ae1ff8e6a805700ac0508747186100ae0158e6a8117128c897402b805601a63b18d90805700a40158159016203ac3d38737011601a4732845308ba399c7d4854702c637440bb82aa81d702c41ad408ba2c2458c73485a31cd900a6058806b01d60f6c0dc81691cc605b40148159048e114c2388ce300560d5c618840f02ba39946c8808b00d21cd43988779109a2aac7368dd71ba1022e07581b901620f6c0148159048e114c0b6847119c605a4731802b06ae30c42078e651cd601ac0ae8d91011634343d3835b82c63f7c1aa43579b7202843bb424783720d5c0b6402982da06e4035802908e2374a014c06b005203ce3998c308053338c01480cf1ba203ac1ed80b11b721c9c3a980cd073d00a60dc816d094203ac0798def07b6338c0588db90e5243440358dfd09aa114c5ca80290492311472791e515b905b6735816d19c603cc12381c102da07c20e0c0cd1a7d05b60b68e6f00d603cc123815d02d203ac6188e631cce0d7c1ed80b11056028422e81591aa617346fe8041038105b6035824702ba30c473381b901d60f6c058840d1cca0d6c0b6803b01e60704123ce67037203ac1ed80b100d63644123840d083239ac7328c310826064c8ab8ce30f4e374c7ef845315562e846e8854703062032123ce6b048e00d40208bd0848f364473381b901d60f6c0588247081e39948ab87a71fbe2aac6e88163016203ac1ed81b9081e39948ab87a71fbe2aac6e880f3024a4722123cd911cce03ac1ed80f3016230c4209845f0e4e1d4c555824688bf30c40588db9146e2f448a88ce2882705a473180b102b220ac0f8c16d19c505a60dc80eb07b602c420a8407186239940f88d910826) (ReplayFast.packedGroup 6 0x39941f68db9014637440ad88fb01f600240698e628147009c61880b11cd6017c73283ed1b721cb43e887290f321c9c83a8425047239b40028d330ab6028c7c78e6309fa0d7468683c50a820e3c24e86171285028e2128027047239b42ad8c311cd6017c73283ed09560284734800902b245547eb825b1b21017e2128027047239b40c4806b153612ac6188e6b000a0dcc02f8dd10ab61f04956800902b23d9c0a8815322aa003c06d823b025a470406f405f86e602840028d3302b623ec0d281691cc5009e73580051a6602c40358b27004e0dcc0798e6309fa017c2078f93037207d41268d9101ba37440518d7a81bb3fd42df818322f6037416c823b1f65017e01380f30952017c0028d33164e39a4004815902b637440c182571b22096413c8e6d193e1f042ad92d90b2109e60528491020109661b984a91fce03746d089dd02a103761b984a91fce2d6400a800f01ba036c2918d670f8103ce035927e804f39ac0028e65004e398c0798e6907ca0962013ce651cd6009c01c8d91000a34cc1ef827904b2015e4e88e6c807339ac0028d33016201ac08f80570072398c287926a804f399473580051a6602c41ed8259096e03cc20c8e631cde13f40138d91023e0a1c73691630f46414c6bd82ee850f047c1958a510a1e22240fc800d0eae220a013ce6506ba001469984fd004e02c45928279050e34340468d50850f13f401387a30f4e1e643e8838b0a7e15cc232859c84f333f47f0916284b3399473580051a6602c47348009014a05640ad8dd104ae364412d8dd71cda165c12c425b891e02c40358b270b260964736855b153616946d089ed04ee005c38f91991fa205f454f82f11cc10966247884d0a91095e8aa8fcd168e3f0a126c11f013d07d60028d331cd62ca4593806b037211b473184fd08de0dcc2548fe7084a07d473689dd162e135c11c80d503163e942d3811f1c1e32c414342399862028403341f58a8e001469980b10a32156c6c88dd102ee35fa0dcc4a909a506be238921f081a103c7378c31014e393c15d8bca80cf39ac73380051a6630c401080b100ce4a9c7344181986239ac73480051a6602c401092a680cf39ac618806b0942019c26a80051a660084058806b164e2ca4229847108da11bc6718e6307f2013c1ab872902b2056c8688dd11dba219419e8e4f1cc20a54034c7011ce1019e7358c3100ce132423682b71cc5019e618806b030205d41a38a3717a2101c15d8e6519c6019c0348dd08303164c73580051a6600840588e6307f213f48e1416da442013a004c239030228dc0c08e4f047230c400481f5008a02c42f2816d1d6209241268316830308e40b6823903720924618800903ea01140028d33035e03146e880c31b22030473480a5004e02c403583571b72114c22d872b1cce0db47668949039e39b4723849105f229e47388e6103022a5211cc00903ea01140d78005047234ca0fac0051a6600240fa8039035e08e606191151b2107d611c81b9986202c40b68eb0835f00240028d33004e02c40d7836d02d206e461883571b723ac422987290492414c07384f704ae08e402281f5076a17942104257800a34cc01380b1001206bc0b481b9186236e4394905301ce13dc758824906ae114c8358239008a07d42ef82571c9e09348c08e4684af19b403590888473092402f806b14262a2c62241b9801201ac93f81b883830db46c98fa8837339a40048e6b035e05a40028d33004e02c40dc84530382039c3a4875101921f4c11c8e6d0b2e14fa11cc36d000a34cc4a491c7225237442a38ce502f20a6c73041c19cd202940d7800906da399424781b908a600e427b83b5082e07047348e65091e00240d78169014a001469980270162130c3df874d01c9070627b84531cd602c403585930b2e39b454d8189129209dc12c8dd1023e0b8a0dcce691cca123c00481af02d20014699802704ad06be73580091cd200146998027016201ac733845b035e30c40dc83db24d106e600480b1000a34cc0138e691cd6399c22d81af186201ac561927f1cc906be1ff8356801339a4731800907e239aa004ce691cc602c40028d331cd6205c39a874d014a13f444a8009035d06960028d33004e02c46dc835708a63ea44a4854701f637420bdc005168201ac002817b007e11d41b683bb197239ac8e88afd016206e40d281c110be3ea44a68527227639348c1868101c6042444c41c189da05942b041a580d611d457e803f06da0eec33a91d10162252483191c72252374452a838904622fcc72385b1053e06943308866837301ac23a8afd23a200140d6817b197200fc05881a71b52341c42f85b1071a460c1d5889882f72d045aa416987b60db4035816902f60d1c734417b896e0f6c0028d8f02d905a61ed806b08da49a40b64101800a34cc058806b018605fc82f82771e2103ee0028d3302b6031439387290192434409c80051a66056c035817b02f239b473084ab18022adc0b440f386da00e420a8d9481a7151c7c740a395621d22033c49b0942164c0028d33016201ac02f802703063c4473582770146021c0c0817f1cc2364414b8a8d156e03547238e4f049a034c0338159029e0b843d48c3107da2444393876d20ea248411340d39c8e39ac00287350e6242cc3b691631cc60db47c787e708da2d3431e913b16f2495c6fe40a39cd6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1472782551c8d019e0bb80051a6602c46cf405f880639aa01dc0c51ba100ae2a38450804f025c7348c31015201ac00e8e6102fa28dc1528add2526391a00ecab7146d001e002802719c60074019802b000e398c23a840b0381001e02f8159003a002c6e880071cda001469980c5004e338c73580b1112a00ec3a4405f804e338c00e8033000e39b473580051a6602c4035807f08e211d47348e6307e2165c27e853f000a34cc3e6803b8ea633f4041402b804e338c00e80331cd60014699806b1cca00ac03f845308e211d473480ad1cc500ae0038e6d1cd639940028d3300163744062802719c602c40ac802b02f6398a00ec0071cda002c6e8802719c639ac212806b1862019c05180a71cd2393c2508471035e0aec73283ed003a056490e803a803b001469980b116360c9473184fd06f2458a003c0051a66009c6718e6b016201ac5938b29000e114c238847508ee39a4731805f00f6007461890e50e521e648a58e65031236c428c812c803b001c0138ce308ea398c2388e6908a639ac0028d33003a02b4732408386b2364200ec007004e338c02f807900f600146998e6b08ea398c27e802f08e239a41f8850f08ee114c00e800b1ba203140588373010637f4043889511921d44208879f1cde17341c840879cc639ac73483f108a601ac5938b29031236c408f8d9102ee021c2088a6b1b12393c5a18e70810f00146998dfd1cd6398c27e850f00d639bc2f686e30b9a29044de81f9026640145194083800e009c671805f00f600146998e6b08ea398c27e84711cd20fc42878477095601ac5938b2904ce20bc73781891b621694371811f12be291c2c884ed0c86187a02fc0051a6639ac0138ce3000e11d473184fd005e11c473483f108a6002c6e880c5016201ac02f807d02b222543a8879f0722172c0f78005004e338c00384750a1e398c0358d3300163744062845308e239a402f807d02b211dc5938b291b1a169427c80b11cd6225418f872d21ca30c401783f109fa1d443cf838b06c2452c73283910e9203242be8425164a37f42e785cd1cde3e042088139049a05dc6c8405f800a34cc73580b1006630c4872872920a637fa003c4ab000a34cc0058dd1018a009c6718e6b016201ac02f8e63000e020c040904902b2004c618889511f611243a480870a8e20da003c0051a66017c731802f00163744062802719c639ac058806b0492001c0098033007a44a46188dfd0c7a0fe454d82770462391c0e282290ee21cac38b90e5009e0d7473481af1cc9001e02f8e63003a12ac0028d3300163744062802719c639ac058806b00fe056444a87490192001c226878b0a8e04e404381770cfe36443d48c30800f18f418881591ba201ac5938143153608c472380071cc20d24194405f804e05ec671401d8016009c6718e6b000a34cc035805f0aae007404684fd1cc611d457e803f01a5007602f85570016009c67180051a6601ac00e802f1cc611d457e80d3a3524684575408d800a34cc0058dd1018a009c67180b100d602343b0872b0e9a034c0738e6302b248aa069c06b1536017c25580051a66002c6e880c5004e338c73580b1112a05640698c3121ca39a423885a309a9034e019910714fe08bc21e90ff060502360c4806b1536017c2a382e1000a34cc0058dd1018a009c6718e6b016204fc09e808d02ee05e40ac8d911cc20a441918eb51f9a06f47348c310b2633ea02fc4ab004e338c73580051a6601ac6748e631536017c7fa888d089a39947348453015b02b48a5405f8c7a00146998e6b004e338c2558ce91cc613f401782e10016374406280b100d609dc11d8e4700be039c3a4876d000e037c1158e610386071412484591bfa44ec80a405f804e338c035815900be01fc009919880bf002c0138ce302b210fc02f86b321fe3724019803d1425017e11d806b060a2ce47f7845905220c8c2b186f92276393c6fe89191722226a005c02719c601ac0698e6d0956156c0c7809d001605646d08153002a003c00b80db00fe01f46448b0708ee08bc184845905222fcc8f9400b80be39a4735802719c6034c73684ab0ab633a473183f1000a34cc27e802f031e01ac04e80b101ba364406188950e921d443b690750f3e45847328fa90f82114c1c5800b01be05944f640df8c7a09dc170823b045a391a06ec0d31cda009c671816522a9034e0138ce302ca034c0138ce3084a017c73480a31cd600146998a7f08ea398c28784fd11b5034e0138ce3084a017c73480a31cd6165c24880051a6602c40ac8a7f08a611d4731802f09fa0fc406984bf0f7e1e6c3e7839105d21512069c05f1cd239ac0138ce302b210940518a7f08ea398c1f880051a6600bc22991070b2e124409780b10156393c12b825522a236447238dfd038a0d4c2708160814730c4054806680bf009c671842500d62c9c59484a108e2017c73680a302b229fc03f89251862019c00980a70896393c338886504c63e9476e40a38306028c0028b4d16522c9c035802719c6017c7368471094239ac2128d3301a629fc03f89251636420c6188067001e004c7318325014e053c22584fd11ba393c1848671201a2b92069c02702ca338a051c02719c605948a4405f88e2156c0c78949111a452400b80130b8a05ac0ab80810ce22c2c2d0910e804f39ac0028d330162009c61880a100be) (ReplayFast.packedGroup 6 0x8646fe801d0e5236e422f8ce3146e05c43af82bb0fca11f200ec0051a6639ac27e80b1006630c40038e6706be00b4004802107b60e64734840d1cde08646fe806b0f32414c1c5845308ba338c841815902ca00ec44a4009806630c40048e6303e200247318033005a001c73380051a6602c40358e6b0a1e13f4438812d0a3a0074229845d19c6008c22a8ac91cd1008e22992d7034e27e447c8324803b02c400280090a1e34cc7318e6b09fa21c4019812d021249cc0038e67003a39b424b835f186200841c587970f3e1e54397843100c636e42a38dd11b4e338a00ec0091cc600cc618802d000a34cc05885190a2204b4735850d09fa0fe44384009807200240138e69000e399c016801d1c8239c424c836b006630c40588e6b07fe015c736859713e221cc01187d50051015e0138e69006630c473583ff007200b41b580071cce001405885190a2204b4437850b005100e60198c31004e39a405480071cce00b400e8e411ce212641b580051a660084058806b08a639ac1ff804f0e5e1f0c5d484bf1c9e165c73681890a3212bc6dd812d15ba072c1f740098072009c00e8007000a34cc36b8b4100ae338c24280090bc205640ad83b91d56374202bc0050072164c0138e69000e399c016801d1c8239c424c8d33164e2ca423f805702b236340b285a51ba224dc73640578b2600cc61880eb004500e60138e69005a00741b580071cce00145a08e8f00521bec1d980e3145d009e016806b0946134c5948b2700d600b401c8ce30946001c733801d1c8239c424c80051a66114c23c80271b22146428a8e6d0abe135c2c98fa500ae37440b38fe880af03140ad88fe804f01ac016803919c6128c0038e67003a3904738849900ae00cc61880a1000a34cc01080b102fe04046cf8dd10eaa056c90a401d806630c4016806b1cde009c734801d1b2200e4671805f000a34cc0618033186202c46dc87270ea6041c908817f1cc239b44fd8a36807311ec541401d805a00cc0c28519003a00e48198a36807339840348e6c803b00b425180330039009e73780051a6600cc6188021005a001c73380b1091a02a4200804f0e5e1f0c0138d910a32094c2614027816200cc6188e6f0802001469980210152013c39387530e5612dc016806b1b3e2aac0bf8dd11cda12bc0138f10806700b40798e6b006639a401680071cce001469980b11cc600bc1af83f108aa13f41c587970f3a1e543e88e090c7a00e42088e6f03f2150201cc0051a66398c0038e67006639a422a8e6b09fa0fc401c85f913dd00e6002850e80673e5c735802d081e001c0028d330162398c27e80330072364408f8fc31a12143c36b8ce3108e3fa40ad8dd0807339ac731802d081e001469984fd005e030c05880e90e921d4c67e8056806700b401981a713a500ce016840f013d00b60038e67000a34cc0588e65092a00b401981590072019c08f82ad1cc639ac68687a320a6225406087a880cf39946188247000a34cc010803302b2001c7338e6506c602c40c9911119c6414c0b28dd1018a039201cc067005a39941ed80391409019e01981590012338c734802d010602a40334083800e399c7329157231a1cbc01981590012338c01680051a6602c4595806786b230c2019c02d1cca001c73380051a6602c40198e6900ce3f0c6188a05004202a40b64067806639a401681851cca001c733806b164e2ca42c98067023e090467180a508b648641ed803880cf00cc73480071cce399424a8c31140a008a019c02d1cca001c73380051a6602c401985930b4639ac7368067023e30c414183ed19c6455c58d87a71cc61f445d74067800e399c0028d331ef22d0436b8dd10a961a92019c02d000e399c7328363000a34cc058806b1f8630c40108e6b05060fb4671915722222c6c3d387991cc61f448a584fd08a6150484183248047001c73380051a6602c401080a90046013c731872f0f8612fc229845b2586338a016ce65000e399c1b184951b2200cc04383c9005a1d545c984330c7a019c2f7868680cf39940038e6706c612546c88033010e0f240168755172610cc33e8e70805b001c7338e651b2200cc043915707b60d8c24a8067000a34cc06180b100d6367455592111cda374473081351bfa00b404184330f621c5c0e28af31c8d020e0358459000e020a043c0051a66030c0038e6706c61254058806b0f461e9c5c98fdf0866367455592111cda3744730845901072bcc5e140679b2239940038e67000a34cc0588c310042019c041915680cf30c41238e64806700146998d91000e399c73284950162114c0338e6308ba338c0198c31179a00bc13780838f4e46347ef872f219a367a019c0051a66030c0038e67092a02c40198a7f1b5205646e88e6b02ee0f7c44a843b0e91019e6c880671cd2114c732806b0106338c0438c31082a35bc2934087800e399c05882831cd5020e6c880671cd2001c7338e65092a001469980b1164e2ca458d81651ba205dc0418e4f1f2e30c401080a71cd60fb4027843b0e4d020e58d803f09c61d7a033c453000a34cc06180071cce39941b180b100d6116c22a8ce31cc600fc9618afd1b5205646e8817700ce02ac727825504be39ac7238dfd1fc60714565406782ee001469980c31cca001c73380670eaa1de483e88f5027209dc2a58e6d031249b42598e7104fe)) (q (ReplayFast.packedGroup 6 0x17e21c83070d8219cc8a9805f00ce018458b809d056215f4039870704ea0c544804067860e08bc191830080bf19cc3608c4922a6053402f8093013608bc1578323142e197448986b30736347421e837b09ad017e0a683070d8219cc8a986e700be018492389130676489a030cd1d087a4a7c26289c521f1017e3398013075e01e47bd862d228a0eda01dc6730dce1b0403681ab111e42a2016c993001a19cc37386c1001625e44a290a9005a01b444788fd044a261a016c945057e07e44c9800b174e1b34584831d103a361c816400d931a00344c38b6900be257c01d899120da2634006898716d2017c4af803b132216b40058979103a1fdc660802c80bf002c4bc8531070a1b3440e87f70f8e3d646089121236e25b201dc3d30d9200344c3803b130213b45c3403b931a2da435c80610d9e25b4411881f0e350036006898d001625e44798d5d005b01844b6400d801625e4296898d001a254c016861503f240f43db867b0c9d00b600589790a5a26346ae86cd12da20743e3805f0b7e00b41be912109da22aa016c05f001625e4296898d0d9a20943f7881d0f8e35744b68571005a3cac1c284db0b324482016c05f001625e4296898d0d9a209c3c988250fde20743eb87c70d9635744b689530ae200b401d88b72032167c63a8a87067100ee01d807b17fe260202fc00b12f214b42b8805e801b00344c6405f9d6e2c2201fc4dd0ba1002e01f896d0016261c2b9805f109e019c92f895e80cf002c4c3803f09b1017e02f82e900d2263202fc05f131a019c034ca49074a442a033c03f00be2634071800b130e1b3c40d8f6900ce01a40f4838903d6251418e8fa3213615f416d898080d3002c01f896d130e15cc6d64067807e25b400589870ae625cc324405f807e25b400589870ae61f5442e853b0bae1b3441287ef13fe166c4af857d0eb244741be8b511321002e033898d007e002c3ea857a8017002c02f885d0a7a4b244af4067801600fc07185b70eb22d04364839d0bca420437286e703f210ac8738bac801700fc4b6899100161eac4c6400b8016017c92f895f0a7a018e0d9885c8017264401f896d0d96018c2738b5b169a341c8f8837d019e2d444c680e3073a006c0e682d70dae07ec00540639322017c01f86b91302018c071875924be0e744af853d0c3a217436791b5103e07a41d84063807e25b42b686cb1046083202fc05f130200fc03180e321724a1c032c9532152193c18d866d0b7219ec5b88657189e15f411181cf0036403c838894480c7017c4c084e7131a003417489531ec6207440d87851ed23a8c18d857d1662378c626894480bf00fc4b6856d00be208c1a1405f807e038c2a386b91ec6207c02f83b103d21d642ef84bc80bf3d8c40f881d0a8e00fc4b686b9116e017c1d881a11755017e810895280af264c75b806d0cc900fe03090e3131900ee26e829c80730a9c18d8d2c806700fc549402d931a3db40f782b512a6133416b8e10804f301c6e2820f1b8d008e0118027194e085472240278436085c61640239de2317c10c8e20803b06744b5400990162064363870b00120074016918a803b002440c880b0dee00740118d2b0be217a2011c81910161bdc00e8123004600dc02a80910219008e2f685e907522c7a00ec00910161bbc37b86c70e1620648cd841f08420e8400e85270242192a00ec41f07520e8421086c1094a135446a8397163e144c0e985e880132064363801d0012277458b80d5120d008661e88531941002600e83d3079e202c37c86f70d8e2d84385919b00423fd40118009004e148c7e484db09e21d9c2f485e70f1e345420582b5125a13e44ae8df70d7a0df441a87cb0a060384450916b00c900b608482d48047202c385881905aa202c37b83cf07a6008400e83cb0df21c2c40c919b0046201c2f386b31f9204ec08480299226000a011c80b0dee0f3c1e98021003a1b1c1d480230a2a042487783968047202c37c86f70d8e466c29191931f9213c42f4878f10224604001905a801300741e983cb10161bbc37b870b0d8e206401182d5005a102c1d480090a463f2427885e90f1e37dc014400987961b0428a81090036074c004402d8dee1c2c40c88070bce37dc7e481090246244c014c2b51205009e405870b15a62062011c80b0e160ca2010c7570b722a246b0401d879e466c7eb8819003a17c440585110b1e1b0436383d30dde206492e9173003a145c28c83cb079e1be437b870b2336008421183a10752177c1cb81ed0d6e2f0446680db06521594225802302e6372c5e3890317da1bcc0ad89450f06254a011d2c3230616c2010c6c11f361d9c359802120e62dcc5714021807a2b8c4d990b51bae121a00ec51107a60f3c40586ef0dee1c2c8cd85ed001237d46cd840b075200748cd88190d8e1b048b980210b1e372c5fb40218b2246945fb401d87960f3c7548fd6801316f44b3400781260a4c9174005800e00147364007803a398c0168009080e00cc0c04005800a114c00e8e63005a00242038e69000e399c22d8ce3007e02c40198c31015236a46e8848d00d60624257809d0a3209dc1714005816200cc618800907b600146998021005a007473184071cd202a4027872f0f86001c8cf8e66803b39ac00483db000a34cc0198c31004200b40038e6701622c9c59484fd073239a4251840d1cde) (q (ReplayFast.packedGroup 6 0xb4c84786c702c22f6c69e8d37027f0fb44af407180aa2d5c169807102b204fc4af4161820603f20acd2651a12305c662924f1a6204c407f82511a4901c6038805d80ba016c04a927080e3257c762873d197634d45ed83f91a79015602a8070829f17fc30285fb259a184a0a6c9070297035c706407193222d5c169885d0e161b1c36d8a730c56257c4c6804d00e22e041d989790ad214cc48b8c8280e32d5c4c6895f05a6217438586bf00e214e40a64071922e01c47c381ef1eda30a207fcd3b026234dc5528d34819b0d045ab400f802a003c8048bc0814703342e988cc80e3245c4dc405580e2264c07f88430bde015438586c70db62d5c16981fb014616ac6de898d03de3db470240a392da07ec3638987029e028c0a5414f92be133c25d8e90814715cc0fd86150d8e2174318898d0b5a3d641c380a30fd63a044c0859b081214a207fc70b0d8e1b6c5ab82d301fe05360d6898681ff1b1c07f885c829703644bc407196ae0d0403840ff8a7214bc4bc895f01b31d64272850b0812040a038cb570cfa17bc31e868700aa0c3c169870b06a206640d481ad00e23a5c7778209041e390c2f88ca280e3261c2da863d0d8e1b6c30a885d0bde14bc038890701b24154320850b1276141418e904a80e3261c29785ef0d0e01c428281fb1b3207ec2f785050d0e044c08a80ff06d23502038c6c70d7e1d642728b4113be058c0388cf681ff17bc343850503f6310202ac70b0d8e1b6c5ab82d310ba1afc300820704060814008801500320764049809b035a280402a890722e6261c27684e50566114407f899305ea2e6c64881130a5e14145f7413fa4c24ad41fc83ed1cf504f64958bc5112502e605c8e8c822304446a38c5a82233324088413b97be2f6410a820f1a4904e66908bd7041e348a099c027181a0824604412390b210a208fcd7518d1041e390821c8207139494541018b7234a41e18f37130903ee6f5902514ce03ec30887f9145e1c6c52940fba04a289c525866314c503ce3028df681d7336c3ed40e989ce1e0408140e78cd62472072c6f70cb101ce384807281c718040fb40df9bee214206ec8cb03b502ce059834a81ab16dc45a40d38016265a067c68304b903261b984a924fa20a2058c6e71c6d02162778084815b105c6cb40a7808a3a6a052c38112bd028e2978cc1070e1ff204fc3191145023617d8982810f04cc3c382ea810720e491d40798dea09ca039c70b13cd01c6273856508e63012035c30d028501a650390c0801318c4004406596fa0b1a030c06112aa37ec4a340638cfa48043fd8ffc80c319f44c9405f8b7617aa01fc6c120a100ee2749254805b482421b400da36644c2005c00b12f200b44c0856b00c200344c986650c91003601d8945063a00fc006803b00c22514005897900c614c429a895f10ba019429b8425034e017a031cf6311da207433d878512e90186030800b12f20034035867b0e22018c1be80690a6233d44af406b80c207e401d846680c701840fc86cf103a1f1c4c9800d0cea002c4bc802d130215ac3888bbb12be14c4890838112da01b402f863f0685018601d8945001a018c59b867b00c229245d84061801a00ec4a2800b12f20df4034853112be282c0304069805a002c0344063884a00ec4a2802d001a1b0401f805f10b616c44a9806d01c63ea40f491e90fe61854459910880bf00ec4a2802d1302002c4bc88b702662bd43ee8789223100ee016800d0076264c2dc805f19563dac585867b0ade41747428ce71f521aa452489770afa147a02fc05f0076264c0058979007e018c29a81a710b900fe01f800c80bf00ec4c9800d001625e4031853112be017c032c8c501c5017e0358953001625e4031853112be017c006803b132616e401689810ad601948a182ed0742200496c8aef007a01f479b823c80cb257c0058979005a26042b5800d0d72185452c806480d7017c006803b132619b4360915280c700b4006800b00c629241be806996464482031c8fd0d961b34413879300c6254c034831512f501a64a982d706363be2031c00d005a002c02f86e912f226042b586c10e1a0c1c3b284b480bf003401d8993007f16e4336800b12f200b44c08987202200fc7b1403b801600ec808863d03f200b436688250fde017c03180570779018e01d802d1302002c4bc90110c7a07e4366881d0ad6446a02fc00b0076261c4bc802d13022c044b6403b8c7a42a431e802d001a1b0437483070e1a1d9445c800b12f226042b58648805b00ec016897303f2002c1b2403b801a00b4071806300161b04336805f061a2d148088f6312f225b44c388250fde206c3bd803b128a48e425d895f1416246c4c84063801625e4016896d0aee017c1768343001625e4808853500c5017e0058979005a25b42bb86b912a6017c032c2ed20f1017e006802d01c600ec4a2805f12a6002c2be90eb0b0a404202fc00d005a038c01d894503d207ac279800b12f2017c298895f210a018672e899080bf003401680e303d6019201dc5b9195607a40f59241088a006a016c03b005a110400685b919521b9c360823f00e20ebc1cd84ed068a2e5c364908b0d6e2bc44b8403b967a00b60058979005a404429a885d036642a2016c1f91326003433986c10d961ae4016803b116e42a48a989870d9a207440d8dc11ed223f402f814b0b0d) (ReplayFast.packedGroup 6 0x333c5348c1881bb40d483291d1174a09aa011c7d5159e0c941e783d30d1e102c20484e5032a064429186c714d2008a058cacf033a139437486e50de21b9c285875921ce023c4fe903701ba1f540588dd304ea037c92540b18dca1b9c873808f0dd202c483280df9362102c58c40dd8dd21b9456786e70eb2439c0478329001e1a8c272850b204e225c081840b0d3903663dc80110725034631b8818819b195c461865a81473db4497408d82de000a03fc045006e1072033c6c9059d01566428e83041e3b52011cc191c76008a026c1d51c7609b200bc0932329003e5ab82d30e16015400786c50db618bc48b8b5705a6005c5a08b0d16ae0b4c42e8067009a005c5a08beb0a6625e2033c70b0d8a1b6c317895e802f2d5c16986c5059e1c2c36d862b0c5e1afc07e8103102617ec00b895f16ae261c169885d0a72019a00bc5fb01fa3d445a5801680cf2d5c16980fd0d7e26e44668b4b01f1005e49f83d709ca03e406888cd17823bd40648619139e3a32007c01716ae0b4c38586c710160364007405d83f62642007c00f16ae015416980fd0222005c3858b6310160d44033805d00fe111c465841908223f040088203011a09240fd80fe811b03f40b0407f80aa005c088800f16ae1c2c5b182d301fa0d440338341011a07bc09d82070406004484a807e811b01540078b57002e1c2c5b1811105a603f41a8808d22f2019c02e834d07b6028c6fb8139019a04c40fd8d3d1a222f6c08a90c4819b2d5c38582d301fa0d441a680a30f421afc13340a38276081c101820501be1dbc008928e80cf241c26f808c80bb2d5c1a882d301fa1c2c5b1880b0d8e017404b80990312060c10285230a4e1ab427784110812103409d81ef02d6033202ecb57069a0d4416980fd0e162d8c40586c70d7e019c963893d0a4a34ac276805d03de028c06e85a30b1206d454f87b51c3e04dc09d88cb02e104de8d182070565037688691e3040a04ea051cb5703de1ab426d834d06a20b4c07e86152506028c06e813b040e080c7ca8011083a0df484a813d0972247c44f897d1261028e33c8b6480bb1b1c033852516ae24f416980fd0e16202c6f6928300ba111c465841901ba05c202ec6c70a4a13b45ab893d069a0d4416980fd00ba04ec103820501be3e543b780930f6901763638b57127a0b4c963870b16c6017492b841d00d712942d189b280bb1b1c29286ad16ae0d3433b900d11aa0172033c6bf16ae0b4c363870b10162d8c07e835100ce0d341a08411081210341e583cf0f4202340518df703de01ac0f982c5007a033413486b71522194c241842710fa04dc4da40cd96ae0b4c07e85111bda2afc0664137863a215a035c70b0d7e073c28b806b0d0e2afc150926d019b1c740b840a38f420f3c1e586c70d7e04ec8d182070406081480f8ccf0022076404991e309da010c63082b31fea037c21384b91229023600a8e27040604ea033c15502a645e40bb84ed1c4e10448b9813a801f2d5c02a82d301fa044400b870b16c6202c36386bf060e05b406680a3026e1044204840d07960f3c1a08351011a04ec007890702b2019c0a889dd0b5e156c47c817080cf019c936871d20d605c62138a2882b306240c1919305fd04de5ab870b16c60d0418386c716ae0b4c35f808d026d028e5ab834116ae1c2c5b181ef02da0c1c16980fd10161b1c35f815905fe19747bc8183014604ec208910d016a04dc2938589143505665ab870b16c607bc16980fd02da202c36386b505860562066cb5700aa0b4c07e8111002e03340b84137a58e003c09b86b509da0bfc7f492be82e32d5c1a0817082ef3de40bc417196ae1c2c5b181ef02da0c1c40586c705a61afc0b8817705fe3de4051813b082205e695b852682ef1ad435982c3058204dc2088409079604ec5e0838d008d05c65ab870b16c607bc0b6830710161b1c16983010cba036c35a8159826e10440ac416d840e075c771865c82c323f40fd81ef252e3492066cb5705a603f40b0816d019a02320b6c9930d0e19f40fd8d4082c3081c0eb8ee3209d044602a8110802f015400b811196ae0b4c0708b41161904362768f66802f01545ab82d3002e081c0eb82031dc637dc1028e3b0022005449f865d0126025c02d810d0086037c03fc4b910ba215c03ec31d11d1010e03e807f033a1dba00bc055002e2d5c1a8804281470d445ab407189e227ca021cb5705a61b1c0b089170f421c2c36d86bf0276010c038805d8d8e2d5c16986bf00ba24f2038c5e30c6d01761a68fa08087058409d87a10122010c08684f101ae23c2021c13b0f42149435a84e500ba010c4af405d8bca10b2021c0bd08d1005e363805516ae0b4c021805d002d010e65d80fd07b236ec272907a802f1b1c5ab8043002e06745ab870b0db6005c3d0870b176618da00bc907002e2bbc1ec81c90275010e0388b5700860d041a888570222083c1648bd480871e8402a804316b201c45ab82d30d7e0d4409d816b01461cf425180bd067e40a20b5c03d212a3d3447c40a3884e120c85240438e161b1c36d8b5705a61afc56b836b013212bc02187a10146043429184e50df605661a8813a814713c429180d7229a3852021c93f00863ce2038c6c700aa2d5c16986bf00e2423c48481591f360dac0b580a323dd05ae5ab82d3211e2f6c69e8d3b02d30ffc4af415996ae)))) (q (q (ReplayFast.packedGroup 6 0x8e3ac86ef0046019c36381ef001e0ad42728141255620640d9841714250506377802300ce1b1c07381ef001e0ad427286d9023a04a432181b317ed039e363800f02061d64204925a80cf019c0a880e680cf054436391390c5616dc03386f70dde05045a041518d8e097489c862b0dee1bbc0a88b4084bb1d641ce84e516821b1c335811920ad096e288822a813b096c12e809c853b0a7478742a5801e034a150cca5192a305214fcd031d7a0944714429d9e2a152c6f44293935a0a4c4db429b9a9604fc6a44299843a08ea027c3db009d09161ed8244852f0f6c1e0429587b60f1a149c3e712bd0a2e1f1895e850f0fa44af428587ea257a025c04b12bd0a0e1fe895e84ff0fac4af42798c42257a137c62712bd09b61f9895e84d70fec4af42698806257a133c52b12bd09962a3859082af151c0ab42638882260212ec58d1301096e2c7898084b316144c041498292260210ec4ed130106960d2821c829713c40a540f78cda03da12bc7091701001e04b800680af015c4b940e381c63d8212ac6c9197d094e09082a8849f2e5c2c8424d8b2a41e2123c3091079020e37480828113099404441dd8d5e0772120c57d0481055620d83e112bd00b600c802c8017002c0aa42458016150207dcc97138603ea120c57f047d08c633885bf04622df434282a0827b0254374813c847f49dc4c0414b8296190a032c67104da0194139423b8abe260211ccde31301027e7b4809e846b06740c9422d981e152c63f422b910210744af4229842a38020bdc9810dce06da0a6c17b0299052e0bd814a80e305ec038422582f64942041c17b010503260bd80c8811305ec044421d82f622b2106c17b0c4507f60bd8516828705ec0a141f982f64502042c17b010907de0bd92a283eb05ec7ec41f182f62a7a0f6c17b1acd07a60bd8d6483bb05ec62141db82f609120ecc17b22d1075e0bd8f3083a705ec66a41cb82f6333a0e4c17b03f907060bd8b84837305ec57341b782f63e1a0dac17b1b1906ce0bd9172835f05ec51541ad82f6407a0d5c17b19ad06a60bd8af0834b05ec1bb41a182f60dba0ccc17b03a5064e0bd86fe82ff128c7e740e38cda038c0bf4191870a257a0c7c17b1629018635d866700c23e2c5d18fd50e461a4c16541818b8e00540088e4d047a0c4a0bfc1d5240905f61f8895e82f71afc0694179863a25020afcbcf0ed2057a0bbc6bb0cd2235a07bc309071203da0b8c553130d04565dc81150c8e33ca0b7c1ef17ed05b625383d0820f0a9c083916e82d705fc82f416186123bfc5118f111079056633a85b9248208dc1ba878f16a5055627c900d0661054e36c8ca082230c2c2ba4021822200820a8d0411f3e16f40a0c5e7210217a209ecaf924cd04e678085e51c5101366fb804c826f13ac319850a82631b1c2778524824b28541e9896f10b104565dc8a19049e3842088c111041e086c74a41119cb63bb206bc0d7120d04061f2895e81ff0f7c4af40fd87ba257a07dc0771fb903e6299895e81ef08dc2b7810080df03f436191ce80c31aec96e400d80de01d403d81b70282051411b8d81001a018416684fe81df44e448c40e990c6257a06fc6e9114d03761b590c080d301a406940d980f6132c6b540698faa008c27286c30d8e2d04007928b00d21ba437786af0652202c064808e80d31d643ea8b4109ca1b1c945836b01de067440280f700461b0c00d806b202e2bc479f806901aa039a066c19d11c6008c5d98b80816304547894077a32209d2011c0d30eb2008c272800f0d8e2d04945840905aa1b82011c0230eb1018600c86710b8e0182011cb4100460e5445891b5004619c41ca87d501622b3c0ce86c3046a393432d80cd08861754364897e80c308d4066402380c206cc5a08acf0faa139495c807700460e941928061001e2394074837d064a003c46990251fe6190c5338a65241e0372011c061001e1f545678077064a008c1ca83a509ca4ae40ce910321ea43fc9238fe90466190c6ee8a670d0e29a4532863503f63a62030c023072a139495c819d01be49140308b410faa139495c8ff280c32d043ea80e9159e01dc19283a506fa02c40ce84e50d86190c030852501b2102437b880b14ca03ea030cacf01d20c941d286c711a6018453340df872a46d203bc023072a0e9427292b9033a01dc76b90f480ef02c41d284e525721b0c3d786c90d8e2b3c3ea80e903c20e94812807711a6239453380df00c32394812806081bf1b243638a670faa2b3c46983a506fa06cc0ee80dd94ae292c4b489cc80ef22bc0fc88e11de501ae00d90ff23f9008e3ea8acf00462c64035807713fa037203bc02300d62d04076839509ca4ae43ea80b11f3e43fc1198ad51fe634ac77181de80d70e5427292b901621b0c03586c90c86074c084801a80d72d04076806b072a0e9405884e50d86159c80b406b968204941d284e5004603b436180b10d321aa4567842113c201dc035852680ef0e9427292b903e6073c076802316320e540588acf033a1b0c44892a11cb237640d9929a8047061c011840b08122b3c83580b1033a1b0c03b801503a2145c0e681cf25423fbc8328b41024e28da03bc4e512c9008e56787d5079e008c06e83d30d1e139495c807707a62b3c27292b9033a10241ca90ff0faa0c94205906b01621b0c00a8233247a0c0c37b92a11016) (q (ReplayFast.packedGroup 6 0x7c3178013033a080201ec0d30006007c318898c804b46ac75e82092346001200fc81901a5004e06980032556034c0098003003e3c5c3188e2703de09240218f15004a3c2403f85271f8a126c0f9818b043a070c0e781cd02ae3a9400282e102a20a04113877121660a5c14a83630be63c3c91b8f18804b034c00780030d8e007c78b863100262dd420484111e0231a401281f3033214542308f1300b6355409684fd110d009601280031e26016c01e80411a06355405084fd009e032c122404381a6000c5c886f71e263a3c363800f0c62004c5ba805b1bae3c3c02184090a3207f42888f01090207cc0dc803d197a355467f887a808707bc124801300062dd4784807f092a0d8c0f982970386073c0e681990f463a94002855921860a04809401f91d6034a009c0d31032034c15280030c62007c714801300630ad446c8ebd1eda1a6a009c0d3003e000c95580131d4a081c002802f854a38a4104811f119e3af2009c2a50492007c7148003002637a40e2802f000a082408f8ebd00a6105c2088de700863c04784829100620d7477b87170ee23aca017c0d300064aac0178035833a0132017c0d300064aac33886870e223c6200fc0d3000618c43ed8e2703de00d4035801b0386073c0e68ea5003e0a9406980030c62389c3ed80350036073c75281c303de01ac12480131bd2014c20b84111e023c241ae8043005e1c5c3b88eb31ad100be01787471aa9010e06380c51b6605746aa401f854a09240018de900b631a486a8ebd234a097c8b88d031dee028400f8eb3246a013a01ac00300263c4c6f48051008a00f40208c691e02340c0218d55014223ea009c05b10b9000e06982a500061b1449386df0dee1be40098c97006a234406982a50006249c00986c50dbe1bdc37c80351c52325c96b8f13056a48a414f8267001e248a01ac0fb03dd004e00780d3000629bc7898c69027e3c243028005056e3c0437d811e8007034c789811316ea02b40078b59002631a415b82691e023c5c7cc86fb012a026425786c705320a7400184f10212036c042400381a60a945c886f90dee3a3c8e2815702ca12141d98c5701ca000a009c035015a004c0698b910dee02541ec8f9900be034201ac0d3015a2d640078f131d1e2e4440c86f7105e1bec2408c9701a23cdc67f8b371e3214141338fbd143d004e06980ad001e3c4c93480591e02004c01a8ced1aaa034478c84fd241a1412056cf131e1204fc6348c971e2609fc09f8c6901fe3c0468192691e2e3c044188ebd01263cdc31b8f19027217941288209000a081c05686eb1265044e789811302b63c22089c0d3054a044c0af8c691a123a3c5c88fe50f89057e06982a502be3c4c15b8f011f32025404c8e8f037d057e0698f1314de249c48b8c69056e04fc7808f090c0a001408f800f155d056e09f80ff18d2423c7804113854a034c74781ba816311fc0da405b8162016c63440b18e8e137c6aa8db302263c4a02dc0b11b661d8c02d8d5482a300640a0d0ff0466413a094c1010c71048e15281ba823b1aec718907882373a3c069411984f22642085d0fb099d040e069820503561ac47df40e78526115a032c0650206042c08c826b01ce304a08ccf3b0a9637c2085c27d04da08b2081c10304fa09b46424103993609ac7a14065854237cc1428064801b0c2c338823719860e0c006830081eb288c01d40ed821a2d72042c08503ea415a070c0d30c5e448a04fc6bb0dda20b45d18789013d023e04784ab1d1903766358f0305163c2a066c26309090276131823f1f060272041c19504c901e64dc862b0c5e26b408089b712b2037a037d1f3039a285a034ca8f235e0eca01fc21d007d019e10e8259237a08ea032cdf91eba152c7ab405b822e3c4a021cd031bd2056c6aa402d802a0b047ff81cf031a4712007c0d3001e2d02011c1691839003e363802d0206008c033800f09ca47c416a805b05be20640dc86370bf61814037806924e900ee0c48264805b008c033800f007600b438482571ea2063c0668589065202e2016c03b033a03b407a84e5161e008c03386c701c2010c7fb929d15be042c5c886f70dde06e406e8759005a093c7668c8b00f100b642c819d0d8e13944d78083035e00b491e404381c203b407a84e5161e1b1c1ea81190a46010c65b81af0eb1010e27286c70232148c0078067007603841ea8f9f07ae03b407a8859033a2c3c011806b06523a340dc81a900ca010c127906b0eb219dc64582728087067404b8091234a010c0fb40e181ea1394587802300ce1b1c070802d20ae2b7c06840e7991e152c64d40e18046019c36391cb01a1037604d81ab024500ee01d81271d1d00ee27280e101ba003c0338b0f007623649148dcd02be42fc097857d0afe08e206ec00f056900ee03381ef01ea008c363800f09ca00ec08d812900b2149440c8b8f14ee1cfa01dc06703de03b401186c709ca1e940a080e701ba06ac0d6803b06cd037601186c709ca2fdc509811d0db2148c29284af034a1d6425784e5161e008c033800f01ba11b423c89db0326093c17983128283019c0f78141024e284a0a0c7a501ea139458780230d8e06cc0d68f9f04aa0f5456f8e250202331a073c4e50046019c3638e29184e38f470c811d04d2083c2928e3f1c06181431b40238d8e039c272802314e2202c08e834f0a49) (ReplayFast.packedGroup 6 0x64008803521fe00b405a9263141a005458f86f9022e014c94481cd149a08f40e68019002243fc00a8b1f02262c648778ad10052034a029c02d0022006437c8117220601040ae4035805a004405a926300b2283400c80ef01d2062c01a807301761ab4351808f0a3d00d605a9263005a004402c8a0d0ce626e401a8ffb173203040104035805a004405a926300b203bc0748a0d0bca022471d86730316014c01a8073017500d671d81d501a230a46258c5b049600d403e40d1850e3b6410a8e3880a7000c54080bb00a6326205dc0f904ce06a40e281a703ee2292044d2630bca00b40088059141a19cc07e8a81017626dc04440bb81de00b4008926300b2283433980d1089e02ea068c101135a022607380d1051a0304044921681fb000c01f8878817731e41438f28816b00b4008809580b208aa020c01900220102049c0931e523cb407e8f248127024c79380ff1e45024e0be81011e4102164a580731c4501c608b806591de05c201fc16902023192016c0af01760254038801900ca362403586f90dee01dc007803d09f20f64049868b0c0e005400888591fce02f409e80b5025217a47dc87ed06ea07840cc803f084a136c28a816f0eea00b40978163034615543ec876b030a00841d38207010a09a4774418580420e9c103828302d208820b7c071003202540328d8907b201ac05d80b5001e181c81a815792060084039c07304ce062a094c6f90dee01dc0b740658032025403883d9015e02d405d80650c0a031c094815102ae06c4056415780ca067400c809500e202f405a83d9018e003c9318093030a055c0e881cf038605e60b8817882af006404a8071017602f405a83d90c0a031c007926302ad061604a801900e20f6403280c7001e06740d680bb017a02d430292630cee06120e5c2671a91067600c809500e202ec05e80b507b21814063800f24c606740c241ad80ca025400c807107b202bc05d80bd016a1814063800f24c601dc0c2c1ef02af352402f817d02d230846298209186904a637b86f9150201dc0f78a1280cb006404a8071001e3f9c1ec80af017a04f405a8091002a004403592a90dee1be40ea8b99035a072c0c290f5240a498c10e8157157e0192038c129017a02d411580af012a024c00a801100d61bdc038868d0d16044435081f9035e13949314071801e1bdc115926313aa283403884848253091c09480bd016a08ac00792630bca044c46a8015016a02ec0498205120e284a123c129012602f405a822b001e498c2f280bb036208fe10280ad142504a605e80b50456031c007926281cf08fc0948d4880e308ac02285e50bbe039c089801f00e23b340cc81cf0d4e24f2122c13f193908fe4a78639027e353a0bcc0ef02f23d04791818b04ce07120bcc0ef02f23cb415b8c7682f3062c0c8817881eb0a9434440ed854a03d2069c2a501d901a603480d284770a941724079854a01e4069413d854a04f211cc2a51ea90606152818082c30a940b0415382a6034a119d13901a5089e53980d281bf0a9406f407380e6034a06ac0d501a5066e0cd80d284370a9445f4219854a2462109c2a510c10846152915e84170a944364207854a212a100c2a5048d07f649380d2817f0a9405f41f7854a21220f3c2a515fd07961528fea83c70a9448641cd854a29120e2c2a513cd070e1529042837f0a9451141bd854a3bfa0ddc2a521f906e615288a8835f2c7406941ab854a0c9a0d4c2a50f65065615288d883170a944ae4189a35e034a0c3c2a522ed06161528b8e82bf11ac069415d854a3b720adcd7901a505465c880d282930a9453d413994de034a098c2a5101d04b61528312823f1b6c06941178e12034a089c6c701a5044636280d281f70a944f140ef854a0ca2072c2a50379036e15289ea81a30a9415c40cb854a0cba063c62b01a5031631780d281830a9415a40ad854a0b52050c63101a5023636f80d2810b327461d821118b1020e15282b503de3862035c80b01a5017e007803080b7179455740098012034a021c0d3054a03ba018c02500610106088808c806300c40358f2d0082099c4bc404180d6017c42e8f2d00060104797812b0085010606982a5006201ac02d8d5b0106002436385931e5a000c5c486d912f213f479184170812010429388d5026207bc92b8189036e06f2041c2a500d6016c01885930006020c0908daf030a2174320844f1ab631dc08b8f2c81070a94018859316da000a035c2a5000601ac5c7825280d700c40358085054a034c09783150b260ca452281490afe020c84d883f0fae1b1c29184db1ee10216042803080d700c40358085854a164c5c7868880ff0a9444e406b80060a94194830b030e00045ae405f854a017a02dc2a500b6017e08782d50005016e001812710b9014e71e82151dcd013e37e8488808731dc134821b0426010476491371ce9010663b80d31c66085410582191d9239d4797862f1c7500c60188986807b466c0694031854a254c0698709162616a2017c1911545009618d8013854a254a001c05b10ba034c1528003003e18bc0098e29006200bc0128f188063034c1528003003e18c400980311c5100be0698003003e18bc0098e29007a3b3c388867b03ce078c0f286711c9a0104002802f023e3a9432b8051082e104477d82cd1e023c243b880c106ba1c5a020c0d30006))) (q (ReplayFast.packedGroup 6 0x3db470e8e1302ea0ee401a8e170532067c0d3854b238a371a00ec007002e031c10581ef0006001c0628a81008606444e885ff154202f42518fcf0c0a25440638111003a081c0908127033e069c03383d50a46464c0868027227e05d4059820d0056011c0c081ec804f037c09d802908f611e40c9812d05c200c4013854b0076337c5c58d8a804f009c10a8132806330941148c3880532aa402a822d0a96083c73e401d81f2352200bc003000e03144e881111279005606289b900f226ac07f89ac802303ec10590ae800f044408f86f9022e00440038131037e06f400b80290d16005400e40299b8608dc830926c803b000c088811f022e00d4008802d001e005c00381bd037e04c437c86f702561bbc34581dd0c1605842e180af017a09d471381c1084625e44c382670041005e088811f022e001c0de81bf002200743458017002b044400a401d8006044408f8117006a001c00886f702421bbc00b81af1ff606240ad81eb01c6089409b80e10b7e06f40df80691f9e02740f480ed2325005e001844f000e00d40778111023e045c098812b002200b448140159ff616dc92940078022044401a81a3032e0054151821315d2084492c828d000e08c435985c10b6e413c22785210222047c08b84f91d6e3e2c00940158006044408f80350346004437b812b022e005c03a807b002a00b45cc8137035e056c96087c9158d00560018035024e0044088811f0242005c0b2807511ce01ec0cb81a30256045c00a860b0c1e12c454689b3001e044408f86ef0df21bdc473860f028e0c041128a17003a056c489814b07690076088811f022e0f340b8805e802f00d40cb8111023e1be40d180110dee09c40ea8015028e16dc2e08003006a044408f86f900221bdc13881d504ea01dc0cb812b022e07cc022801d02aa107c3068017218d00760018111023e1be437b8011006a09c40ea81210346065c00a81470d62190c0018111023e1be437b801104ea01dc01a81f3008a09c40d1812b022e036426583d70daa08bc0bc4015822216fc16e4011801e044408f81170062004403f801d022e048c37c80148023000c09580310f92000c09080310222047c08b8011013600761e980288023000c095803107a6044420f801d0222047c37786a103421bdc0d781d503fe040c00885c3222e0eec236865a8063044408f81170dde00c47e78017094e128c081860c80630444001811f022e03044a880410062082c4c38267023e030437786f700420134136827d042e00dc6418c290fda2bbc0e4404d8006047c37786f702a60a146c28f4915de30fc0e4404180820134774826918b101360b4828318b9010662d8ee704fa3bb201fc0c50bfe05b4115403ba17e065201bc1ef0432006c1378c2a806b02b4001402d8df21bdc0ea806f051e44dc11d401f983e07ba00ec60d06661a0c88b401ba52e028a00cc13520522bbc01b802d0035002e10c8d2f01b5001607492690125000e0a886f70df2000c00281d5001601340fe806f04264a04435400b800607540a886f7003e046c00780c1003200ec0298267003a002c01a81151251002e3028637040601040054035992e016c01f8034803b098407980a70039014e00180c103aa23f467c9097160500ee0078978803305443778003022601640d9821d0236001400f89870afe081404d8265018218540368ec0800b024404b8003003e046c007820503fe07f406286050022498c4ed80948007001400c80530076000c08d817f00b7007406e40538032046c0a886f7003e269c0018c9700c9006600f875d003e003c00c805b1425006600f81510236003c1098005017e000c029803b0032016c0fe83b30182079408d813080a7084c029400580e207ec002407180b22642020cf9b008101b678f80a103de08647b68e2c80b3031409c4053816e270c64b821a8083128c5ac810a807700ec0be816918c500ee781828518d500d654b80028053044c29285270076087200ec01d18ca0adc77e401d81fe04fc6314019803231ac14282871e063e64785401982fa05a40808c631f32319200ac7630375002e0148019006a004400590ff03a24b4c1ec809b0132032c10281130426035c042808c801700a400c803507b2026c6dd8099019600b400580150082039200ac1170b51002e0148019006a16f45ac80df02260f6404d82051ac6014c00a808d003a090c0ef85e50bc602b402c892d00be05c445d81a700161544404883f1326113c767870480b32d64240401d833619dc11a401580a600d4014801907b2026c10282131ac62d64016801100b2005408b8a8100e2244c0cd801d00da34fc11c823e80e32a0400186f70b7a004412181df0bca1204040807080a700a400c803507b2026c04c80cb040a084c016801100b2055c0354035805a004402c85bd002a044406382331ff61bdc37c80c1173217a47dc92a903a200d417e8156806b1be4077818d029100a602980c1006a00b4008805900520084487810104fe0912029c0291ff500d6016801100b208ac5068673173200a6063802d0032005400880b524c62834339803521fe00a4348806b0bca014c0c780c10b522f840398da11dc6038c6ea40538052004405a9263141a00d400c8053028203043488073037a0812039c02d002201640734053806a02d49318a0d00521a4401680f48053) (q (ReplayFast.packedGroup 6 0x2445b4017801e000c00280071322089c4bc8615002e074c5d3801c802b003c4bc8003000a001c4c882270322004c30a85cb104625b42bb8aa3132619c400b809f12890036000800d089e251400a8990801b003c4bc8003000a18540068991075a063c4b6400d801e25e400180050c2a089c0c8801913262a8c0068ba68033000c00283090285005e33d800722622642006c00f12f2000c00281d912da0e1c30a8c0b0fea3da47fe80128017113c4c8805d128a001c15f8a0e801313740434003802e003c00989790012002c2a8800303c215c4006896d080a0e1c12684d0801b003c4bc85710026002400590bf04820472004c00f00060304006803d130e006432f800914210066007803d09f2154400984cd215d0036007800303de19cc0608979007a261c004cc3f15de07bc089806b00121bbc00c8267004207240ad8df68017002c00d898d000619d47fd81eb001a004c4c8805d0636001c3828a0f10821a4c15e82bf0ffe17d44a28279252a0514100401b801e002c4bc92bd0aa2000c009898d063600344c8805d000e20ec5078973057e05644a2400d801e07ac33a815b035e0dac00483b48017000c01a80eb00262634489800b022242fc27881090f19002e009831b1322001c42287048007003c00685cb000609bc00d822702be002c01684f9004a004c0bb88fc8037186c4c8400d803600344c6401b931a003c6fa8551004a000c4bc811913261c446cd896d117215dc41d400d9ae21bdc035400b806a04941e98051083e41a45fb83a303cd000e01e800f000613e40058013063625e44c6817711fa0034574911f12da0e1c030400d801e13e400189870016004c18d898d02ee23f400d8551001a3adc1268f328037003c4bc803501de01ac0168f3318f639e41338051024a0172005c013001e37d4001855109f2264c02b8063215e264406a800a800700d40008131037a000c7a94017807a261a00ac61b0b5a412a008c0070071002e2668012800f004c33e85ef0cf60c6c00382491326002c153805d018209e419a90a3020e1e444c681e10ed63d8459b821f16b2012414d400b800e0024851898c800f19f433d800713260c6c47e8e4d001619c418d85ef0b960174101861b1cf22ba4077830909f5001e33e867b000e0c6c4c9800b931a44ec2dc88fd04462c2c4a28e070efa0b9a003c1fb0636001c16885ad03f6185418d800b0bee0dc4401400b820a0efc5898526800f0c6c3bf8791066d000e0958002800b2a040014001801e000c0028017000e03144a880c7076600fc11586050bf6002c008801b003e000401180c11f62084c55b828d049209dc118906b002a31c4164814d17f900560b48f471e463abc79d81c70c8a126402580148047314c0b48ed0803f39fc0b48c348003000c0088007018a254400b80c7000a0ecc115827b041e320405582091842007c63883d70001007e0018007018a254406380050766005c008803f190e002c1158701190a096c0fa80d705922ff2000c003000e03144a880c7000a0ecc00b8011190200fc6438493001608ac71380ad120e043c0938bfd00022f8c061816b034a321200dc0030022001c0628951002e031c00283b3045618146418e810036083c769401b8006001c0628951000a031c1d9803f00223d2c00b822b0c0a3a041448f41190602a424982a301823ec41098ab7120a09241188f25038e41ac79e8645002b0c8487b4011800e031c0628005004d002e4dc89b702fa26aa002c003002e001c0628951018e003c00286ad0d5e26e44db801502fa03244d580330e31001600180110016005c00380c51502044400d85a91f8e00d40d880ef089e00140fb851103e2064c0c3867703b6053a00dc0030022002c0078017000e03144a88131037a06ac4bc80c5018e261c133801b0456181422788c080372abc93181ff1a91002e001800f000e2a04005818f003500764c9802f1319006e47e8003000e005c0628951000613e406380c5150218544bc801b003a010c0c887388017000c00380c5001e005c0638a810c2a16a40c7857d0076002c47e401d83de030400e8082801714844bc800b032219a42ec87e9116e15e441940118006001c540801103ae069c0564011800602b4001800715020044058800f018a031c1dc9263036e029c1be8017034e065c0d182c509f2031c30a80ef130e006c00f8fd51319007e06280c70cbe03c40f1890b019a033c00f83190afe069471a401f822219bc8d98e8a803b008c70d4011800602b40018007018a254400b822b0bf6053454081b7001e031c0888127034e065c00f858103ae00446688167090607c42ae87c10a4500460018127002e004402781728023000c0038a81002e069c00780c7036e031400f8951045606d432f84f9018e148430280c1018a261c0e58010802f003c00380c5002e133c00e81a70069009e2b48a25014a28fa00ec003000e031405e80170116133c4e88a810372149a00bc003017a001c0628a81002e128c00e8caf031e03bc05c8234803b000c0038aa1018a2544063801d004e07bc00d8e1b056e3072013c003003a001c55080c703de009c0149297125d00a60018007018a25444d280bd13a2031c5408e1d1c2605d423c83b91c2e064c14c854b1b8e060c0b391c4804f000c00380c7003a07bc0628aa1017a005c2518fcf13a2) (ReplayFast.packedGroup 2 0x288fd00060004063801300222642002c0030002031c30a80131322018c4c980f7001500064c680010026001447e90a3132100160078003000a172c4bc800d0cf6001c4c88015002e25140048ba70ad605ea004c00f0cee25e40018005044e064400986151546264c3729205153206dc111842504c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38975 : (runProg 6 (evenMask 217) (s38975,get4 s38975 0) p38975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h110 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38975 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5695 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1837,Z6759,Z1837,Z1837⟩,⟨Z2646,Z7495,Z2646,Z2646⟩⟩,⟨⟨(R Z296 u69 69),Z4861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),Z5956,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u110 110),Z6858,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2848 u56 56),(R Z7608 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z491 u90 90),Z5222,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1497,Z6268,Z1497,Z1497⟩,⟨Z2159,(R Z6995 u28 28),Z2159,Z2159⟩,⟨(R u63 Z3231 63),(R Z7743 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z6572,Z1723,Z1723⟩,⟨(R u63 Z2415 63),Z7202,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5735 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1869 u108 108),Z6798,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u20 Z2676 20),Z7521,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z335 7),Z4929,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z6020,Z1177,Z1177⟩,⟨(R u71 Z2007 71),(R Z6879 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),(R Z7643 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 Z578 80),Z5273,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6404,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7055,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z794 80),Z5514,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1750,(R Z6640 u108 108),Z1750,Z1750⟩,⟨Z2488,Z7233,Z2488,Z2488⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u69 69),Z5777,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1905,Z6817,Z1905,Z1905⟩,⟨Z2723,(R Z7562 u108 108),Z2723,Z2723⟩⟩,⟨⟨Z387,Z4981,Z387,Z387⟩,⟨(R u121 Z1279 121),Z6092,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2053 u56 56),(R Z6897 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R (R Z5334 u26 26) u90 90),Z628,Z628⟩,⟨(R u80 Z1638 80),(R Z6456 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2266 u43 43),Z7106,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3385,(R Z7808 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z810 80),Z5560,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6714,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u121 Z2547 121),(R Z7288 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3694⟩⟩,⟨⟨⟨Z263,Z4816,Z263,Z263⟩,⟨Z1115,(R (R Z5857 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1939,(R Z6839 u28 28),Z1939,Z1939⟩,⟨(R u62 Z2777 62),(R Z7588 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z440,Z5030,Z440,Z440⟩,⟨Z1447,Z6192,Z1447,Z1447⟩,⟨(R u57 Z2100 57),Z6960,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3121 u108 108),Z7720,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5361 u26 26) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u1 Z1668 1),Z6512,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2344 u110 110),Z7146,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3445⟩,⟨⟨Z864,Z5612,Z864,Z864⟩,⟨Z1821,Z6739,Z1821,Z1821⟩,⟨Z2598,Z7348,Z2598,Z2598⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R (R Z5705 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1847,Z6766,Z1847,Z1847⟩,⟨Z2660,Z7500,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z305 7),Z4866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u110 110),Z6864,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7616,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z523 107),Z5231,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1535 126),Z6292,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7003,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3302 126),(R Z7749 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5401 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1732,Z6584,Z1732,Z1732⟩,⟨(R u107 Z2432 107),Z7209,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u5 5),(R (R Z5744 u56 56) u120 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1876,(R Z6802 u108 108),Z1876,Z1876⟩,⟨(R u20 Z2686 20),(R Z7526 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4940 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1194 20),Z6032,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7650 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z586,(R (R Z5295 u56 56) u120 120),Z586,Z586⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6412 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u107 Z2241 107),Z7084,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3352,(R Z7778 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z798 80),Z5519,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1754,(R Z6660 u108 108),Z1754,Z1754⟩,⟨(R (R Z2501 u108 108) u110 110),Z7243,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4768 u26 26) u90 90),Z141,Z141⟩,⟨Z1076,(R (R Z5820 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z1919 u69 69),Z6824,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2740 u61 61),Z7572,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z404 1),Z4992,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u27 Z1358 27),Z6124,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2067,Z6903,Z2067,Z2067⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7700,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z635,(R (R Z5341 u26 26) u90 90),Z635,Z635⟩,⟨(R u80 Z1642 80),Z6470,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2304,Z7117,Z2304,Z2304⟩,⟨Z3412,(R Z7813 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5569 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6719,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2556,Z7312,Z2556,Z2556⟩,Z3712⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4833,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1121,(R (R Z5869 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1948,(R Z6843 u28 28),Z1948,Z1948⟩,⟨(R u62 Z2790 62),(R Z7592 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z5194 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6212,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2117 121),(R Z6967 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7725,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z683,(R (R Z5367 u26 26) u90 90),Z683,Z683⟩,⟨(R u1 Z1678 1),Z6528,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2351 62),(R Z7159 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3452⟩,⟨⟨Z897,Z5636,Z897,Z897⟩,⟨Z1825,Z6743,Z1825,Z1825⟩,⟨Z2608,(R Z7357 u28 28),Z2608,Z2608⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R (R Z5714 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1854,Z6773,Z1854,Z1854⟩,⟨Z2664,(R Z7512 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),Z4887,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5992 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z6870 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7623 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,Z5261,Z548,Z548⟩,⟨(R u126 Z1546 126),(R Z6364 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2226 107),Z7040,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,(R Z7757 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,Z6600,Z1738,Z1738⟩,⟨(R Z2451 u127 127),(R Z7217 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,Z5761,Z1053,Z1053⟩,⟨(R Z1893 u5 5),(R Z6808 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2706,Z7533,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4945 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z6052,Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z6889,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7663 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,Z5303,Z606,Z606⟩,⟨(R (R Z1605 u91 91) u127 127),Z6426,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2256,Z7096,Z2256,Z2256⟩,⟨Z3372,Z7790,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z802 80),Z5534,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1758,Z6680,Z1758,Z1758⟩,⟨(R u57 Z2515 57),(R Z7251 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩⟩,⟨⟨⟨Z182,(R (R Z4788 u26 26) u90 90),Z182,Z182⟩,⟨Z1088,(R (R Z5832 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z1923 u69 69),Z6830,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2761,Z7579,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5009 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z6146,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨Z2078,Z6911,Z2078,Z2078⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7707,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5346 u26 26) u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u80 Z1649 80),Z6484,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2318 u61 61),Z7126,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3420,(R Z7823 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5578 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6729,Z1797,Z1797⟩,⟨Z2581,(R Z7322 u28 28),Z2581,Z2581⟩,Z3729⟩⟩,⟨⟨⟨Z288,Z4839,Z288,Z288⟩,⟨Z1126,Z5898,Z1126,Z1126⟩,⟨Z1954,Z6848,Z1954,Z1954⟩,⟨(R u126 Z2807 126),(R Z7596 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z477,(R (R Z5198 u26 26) u90 90),Z477,Z477⟩,⟨Z1476,Z6232,Z1476,Z1476⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6978 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),Z7732,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5374 u26 26) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1695 65),(R Z6544 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2360 62),(R Z7169 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3521⟩,⟨⟨(R Z913 u84 84),Z5656,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,Z6748,Z1829,Z1829⟩,⟨Z2629,Z7372,Z2629,Z2629⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z986 20),(R (R Z5729 u56 56) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1863,Z6793,Z1863,Z1863⟩,⟨Z2669,Z7517,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4901 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6006,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z6874 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z7632,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z5265 u56 56) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u63 Z1557 63),Z6380,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2233 107),Z7047,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,(R Z7762 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z787 80),Z5509,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1743,Z6620,Z1743,Z1743⟩,⟨(R Z2475 u64 64),Z7226,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1060,Z5769,Z1060,Z1060⟩,⟨Z1899,Z6812,Z1899,Z1899⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7548 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4950 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6076,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2031,Z6893,Z2031,Z2031⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5329 u26 26) u90 90),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6440,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2260,Z7101,Z2260,Z2260⟩,⟨Z3378,Z7801,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z806 80),Z5543,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1762,Z6704,Z1762,Z1762⟩,⟨(R u121 Z2538 121),Z7260,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4794 u26 26) u90 90),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1107,(R (R Z5844 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1927,Z6834,Z1927,Z1927⟩,⟨Z2769,Z7583,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6168,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2082 u120 120),(R Z6949 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,(R Z7714 u108 108),Z3115,Z3115⟩⟩,⟨⟨Z652,(R (R Z5355 u26 26) u90 90),Z652,Z652⟩,⟨Z1654,Z6500,Z1654,Z1654⟩,⟨Z2334,Z7139,Z2334,Z2334⟩,⟨Z3427,Z7836,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),Z5596,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u67 67),Z6734,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2586,(R Z7328 u108 108),Z2586,Z2586⟩,Z3737⟩⟩,⟨⟨⟨Z292,Z4847,Z292,Z292⟩,⟨(R u7 Z1132 7),Z5930,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,(R Z6852 u108 108),Z1962,Z1962⟩,⟨(R Z2821 u120 120),Z7603,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z5203 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1487,Z6252,Z1487,Z1487⟩,⟨Z2145,(R Z6988 u108 108),Z2145,Z2145⟩,⟨(R u126 Z3203 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z6560 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2367 62),Z7182,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550⟩,⟨⟨Z917,Z5670,Z917,Z917⟩,⟨Z1833,Z6753,Z1833,Z1833⟩,⟨Z2640,Z7390,Z2640,Z2640⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5699 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1838,Z6762,Z1838,Z1838⟩,⟨Z2647,Z7496,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u69 69),Z4862,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1143 7),Z5960,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1972 u110 110),(R Z6859 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2863,Z7609,Z2863,Z2863⟩⟩,⟨⟨(R Z492 u90 90),Z5223,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1498,Z6272,Z1498,Z1498⟩,⟨Z2161,(R Z6996 u28 28),Z2161,Z2161⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7744 u28 28) u108 108),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5397 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1724,Z6576,Z1724,Z1724⟩,⟨(R Z2423 u43 43),Z7203,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5739,Z1023,Z1023⟩,⟨(R Z1870 u108 108),Z6799,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2680,(R Z7522 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),Z4931,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6024,Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R Z6880 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2954 121),(R Z7646 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z580,(R (R Z5274 u56 56) u120 120),Z580,Z580⟩,⟨Z1581,Z6408,Z1581,Z1581⟩,⟨(R (R u107 Z2238 107) u108 108),Z7057,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3339,Z7771,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z795 80),Z5516,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1751,Z6644,Z1751,Z1751⟩,⟨(R u80 Z2489 80),(R Z7234 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u69 69),(R (R Z5780 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1911,Z6818,Z1911,Z1911⟩,⟨Z2729,(R Z7563 u108 108),Z2729,Z2729⟩⟩,⟨⟨(R u1 Z389 1),Z4985,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z6100,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2055 u56 56),Z6898,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7695 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,(R (R Z5336 u26 26) u90 90),Z629,Z629⟩,⟨Z1639,Z6460,Z1639,Z1639⟩,⟨(R Z2267 u43 43),Z7107,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3386,Z7809,Z3386,Z3386⟩⟩,⟨⟨Z811,Z5561,Z811,Z811⟩,⟨(R Z1788 u3 3),Z6715,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2548 121),(R Z7289 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩,⟨⟨⟨Z266,Z4819,Z266,Z266⟩,⟨Z1116,Z5858,Z1116,Z1116⟩,⟨Z1940,(R Z6840 u28 28),Z1940,Z1940⟩,⟨(R u62 Z2780 62),(R Z7589 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z453,(R (R Z5033 u56 56) u120 120),Z453,Z453⟩,⟨Z1461,(R Z6196 u28 28),Z1461,Z1461⟩,⟨(R u57 Z2102 57),(R Z6961 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3123 u108 108),Z7721,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5363 u26 26) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1672 1),Z6516,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u110 110),Z7147,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3446⟩,⟨⟨(R u20 Z868 20),(R (R Z5614 u56 56) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨Z2599,(R Z7349 u108 108),Z2599,Z2599⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),Z5709,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1848,Z6767,Z1848,Z1848⟩,⟨Z2661,(R Z7502 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4880 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5980,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R Z6865 u108 108),Z1977,Z1977⟩,⟨(R (R Z2875 u120 120) u127 127),Z7618,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5232 u56 56) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1536 126),Z6352,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7022,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5404 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z6588 u108 108),Z1734,Z1734⟩,⟨(R u107 Z2434 107),Z7212,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1047 u5 5),(R (R Z5747 u56 56) u120 120),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1879,Z6804,Z1879,Z1879⟩,⟨Z2694,(R (R Z7527 u28 28) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4941 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1199 20),Z6036,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z7654,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 Z589 80),Z5298,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6416,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2253,Z7089,Z2253,Z2253⟩,⟨Z3353,Z7782,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z799 80),Z5524,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1755,Z6664,Z1755,Z1755⟩,⟨Z2507,(R Z7244 u108 108),Z2507,Z2507⟩,Z3656⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4771,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1077,Z5826,Z1077,Z1077⟩,⟨(R Z1920 u69 69),(R Z6825 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2744 u61 61),Z7573,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z405 1),Z5002,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6128,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2069,Z6904,Z2069,Z2069⟩,⟨Z3071,(R Z7701 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z641,(R (R Z5342 u26 26) u90 90),Z641,Z641⟩,⟨Z1643,Z6472,Z1643,Z1643⟩,⟨Z2310,Z7122,Z2310,Z2310⟩,⟨Z3413,(R Z7814 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5574 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1793 107),Z6720,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2560,Z7314,Z2560,Z2560⟩,Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4834,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1123,Z5874,Z1123,Z1123⟩,⟨Z1949,(R (R Z6844 u28 28) u108 108),Z1949,Z1949⟩,⟨(R u62 Z2792 62),(R (R Z7593 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z467,(R (R Z5195 u26 26) u90 90),Z467,Z467⟩,⟨(R (R Z1471 u30 30) u61 61),Z6216,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2119 121),Z6969,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),Z7726,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z686,(R (R Z5368 u26 26) u90 90),Z686,Z686⟩,⟨(R u65 Z1689 65),Z6532,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2354 62),Z7162,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3510⟩,⟨⟨Z909,(R (R Z5640 u56 56) u120 120),Z909,Z909⟩,⟨Z1826,(R Z6744 u108 108),Z1826,Z1826⟩,⟨Z2611,Z7364,Z2611,Z2611⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),Z5715,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1856,Z6774,Z1856,Z1856⟩,⟨Z2665,Z7514,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4889,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z6871,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z7626,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z550,Z5262,Z550,Z550⟩,⟨(R Z1547 u90 90),Z6368,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 Z2228 107),Z7041,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R (R Z7759 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,Z6604,Z1739,Z1739⟩,⟨Z2454,Z7221,Z2454,Z2454⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,Z5762,Z1054,Z1054⟩,⟨(R Z1894 u5 5),Z6809,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2713 u120 120),Z7534,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4946 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z6056,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2023 71),Z6890,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7673,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R (R Z5304 u56 56) u120 120),Z609,Z609⟩,⟨Z1606,Z6428,Z1606,Z1606⟩,⟨Z2257,(R Z7097 u28 28),Z2257,Z2257⟩,⟨Z3373,(R Z7792 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z803 80),Z5536,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1759,Z6688,Z1759,Z1759⟩,⟨(R u57 Z2516 57),(R Z7252 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3668⟩⟩,⟨⟨⟨Z185,(R (R Z4789 u26 26) u90 90),Z185,Z185⟩,⟨Z1103,(R (R Z5835 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1924,Z6831,Z1924,Z1924⟩,⟨Z2764,Z7580,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,Z6148,Z1439,Z1439⟩,⟨(R Z2079 u120 120),Z6919,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7708 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1650,Z6488,Z1650,Z1650⟩,⟨(R Z2319 u61 61),(R Z7131 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3422,Z7825,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5581 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1799 107),Z6730,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2582,Z7324,Z2582,Z2582⟩,Z3732⟩⟩,⟨⟨⟨Z289,Z4842,Z289,Z289⟩,⟨Z1127,Z5910,Z1127,Z1127⟩,⟨Z1956,Z6849,Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z7599,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z479,(R (R Z5200 u26 26) u90 90),Z479,Z479⟩,⟨Z1479,Z6240,Z1479,Z1479⟩,⟨(R u121 Z2126 121),(R Z6982 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z7733 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5375 u26 26) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1698 65),(R Z6548 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2362 62),Z7175,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3522⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5660 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1830,Z6750,Z1830,Z1830⟩,⟨Z2632,Z7375,Z2632,Z2632⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3858,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u20 Z989 20),Z5730,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1865 u108 108),Z6794,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u20 Z2670 20),(R Z7518 u108 108),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4921 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z6008,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6875,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),(R Z7633 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z574,Z5269,Z574,Z574⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6384,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u107 Z2234 107),Z7048,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,(R (R Z7764 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z788 80),Z5510,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1744,Z6628,Z1744,Z1744⟩,⟨(R (R Z2477 u16 16) u64 64),Z7227,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R (R Z5771 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1900,Z6813,Z1900,Z1900⟩,⟨(R (R Z2718 u84 84) u120 120),Z7552,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4966,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6080,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2041,Z6894,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5330 u26 26) u90 90),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1634,Z6444,Z1634,Z1634⟩,⟨Z2261,Z7102,Z2261,Z2261⟩,⟨Z3380,Z7803,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z807 80),Z5544,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1763,Z6708,Z1763,Z1763⟩,⟨(R u121 Z2541 121),(R Z7261 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4795 u26 26) u90 90),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1108,(R (R Z5847 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1928,(R Z6835 u108 108),Z1928,Z1928⟩,⟨Z2770,(R Z7584 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5018 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6172,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2083,Z6953,Z2083,Z2083⟩,⟨(R Z3118 u108 108),Z7716,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z657,(R (R Z5356 u26 26) u90 90),Z657,Z657⟩,⟨Z1659,Z6504,Z1659,Z1659⟩,⟨Z2336,Z7140,Z2336,Z2336⟩,⟨Z3430,(R Z7844 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),Z5598,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨Z2589,Z7337,Z2589,Z2589⟩,Z3739⟩⟩,⟨⟨⟨Z293,Z4849,Z293,Z293⟩,⟨(R u7 Z1135 7),Z5934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z6854,Z1963,Z1963⟩,⟨Z2825,Z7605,Z2825,Z2825⟩⟩,⟨⟨Z488,(R (R Z5204 u26 26) u90 90),Z488,Z488⟩,⟨Z1490,(R Z6256 u28 28),Z1490,Z1490⟩,⟨Z2147,Z6990,Z2147,Z2147⟩,⟨(R u126 Z3206 126),(R Z7740 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5380 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z6562 u28 28),Z1706,Z1706⟩,⟨(R u62 Z2368 62),(R Z7184 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3572⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z5683,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1834,Z6755,Z1834,Z1834⟩,⟨Z2642,Z7490,Z2642,Z2642⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5702 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1839,Z6763,Z1839,Z1839⟩,⟨Z2649,(R Z7497 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z298 u69 69),Z4863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z5964,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u110 110),Z6860,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2864,Z7611,Z2864,Z2864⟩⟩,⟨⟨Z493,Z5224,Z493,Z493⟩,⟨Z1499,Z6276,Z1499,Z1499⟩,⟨Z2162,(R (R Z6997 u28 28) u108 108),Z2162,Z2162⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7746 u28 28),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5398 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1726,Z6578,Z1726,Z1726⟩,⟨(R u107 Z2428 107),Z7204,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5740 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1871,Z6800,Z1871,Z1871⟩,⟨(R u20 Z2681 20),(R Z7524 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4938 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1183 20),Z6028,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2012 71),Z6881,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7647 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 Z583 80),Z5287,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1582,(R Z6409 u28 28),Z1582,Z1582⟩,⟨(R (R u107 Z2239 107) u108 108),Z7082,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3341,(R Z7772 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z796 80),Z5517,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1752,Z6652,Z1752,Z1752⟩,⟨(R u80 Z2490 80),Z7237,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u69 69),(R (R Z5783 u56 56) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1914,(R Z6819 u28 28),Z1914,Z1914⟩,⟨Z2735,Z7566,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6104,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2057,Z6899,Z2057,Z2057⟩,⟨(R u121 Z3046 121),(R Z7696 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),Z631,Z631⟩,⟨(R u80 Z1640 80),Z6464,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2268,Z7112,Z2268,Z2268⟩,⟨Z3388,Z7810,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),Z5562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6717,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u121 Z2550 121),Z7307,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3707⟩⟩,⟨⟨⟨Z267,Z4822,Z267,Z267⟩,⟨Z1118,(R (R Z5860 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1943,(R Z6841 u28 28),Z1943,Z1943⟩,⟨(R u62 Z2781 62),(R Z7590 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z461 u26 26),Z5034,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1464,Z6200,Z1464,Z1464⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6965,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7722,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5365 u26 26) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1674 1),(R Z6520 u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2346 u110 110),Z7153,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3447⟩,⟨⟨(R u20 Z877 20),Z5615,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,Z6741,Z1823,Z1823⟩,⟨Z2602,(R Z7353 u28 28),Z2602,Z2602⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3821,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u20 Z974 20),Z5710,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1850,Z6768,Z1850,Z1850⟩,⟨Z2662,Z7506,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z315 7),Z4884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z6867,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7619 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z5244 u56 56) u120 120),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u126 Z1541 126),Z6356,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2187 u110 110),Z7025,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7752 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z6592,Z1735,Z1735⟩,⟨(R u107 Z2438 107),Z7215,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u5 5),Z5748,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1885,Z6805,Z1885,Z1885⟩,⟨Z2695,(R Z7528 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4942 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),Z6040,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2019 71),Z6887,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z7661,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z596 u108 108),Z5299,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1603 u127 127),Z6420,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2254,Z7090,Z2254,Z2254⟩,⟨Z3355,(R Z7787 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z800 80),Z5527,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1756,Z6668,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z7246,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4781 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1079,Z5828,Z1079,Z1079⟩,⟨(R Z1921 u69 69),Z6828,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2748,(R Z7574 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z415 65),Z5005,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z6130 u28 28),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2071,Z6905,Z2071,Z2071⟩,⟨(R (R Z3092 u59 59) u64 64),Z7703,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z644,(R (R Z5344 u26 26) u90 90),Z644,Z644⟩,⟨(R u80 Z1644 80),Z6476,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2313,Z7123,Z2313,Z2313⟩,⟨Z3415,Z7815,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),Z5575,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z6725,Z1794,Z1794⟩,⟨Z2576,(R Z7316 u108 108),Z2576,Z2576⟩,Z3725⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4835 u56 56) u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1124,Z5878,Z1124,Z1124⟩,⟨Z1951,(R Z6846 u28 28),Z1951,Z1951⟩,⟨(R u126 Z2803 126),(R Z7594 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z470,(R (R Z5196 u26 26) u90 90),Z470,Z470⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6220 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6972 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7728 u108 108),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1692 65),(R Z6533 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),Z7166,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3517⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5647 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,Z6746,Z1827,Z1827⟩,⟨Z2612,Z7365,Z2612,Z2612⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z982 20),Z5725,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1857,Z6777,Z1857,Z1857⟩,⟨Z2666,Z7515,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4898 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z6000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z6872,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z7628 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,Z5263,Z555,Z555⟩,⟨Z1553,Z6376,Z1553,Z1553⟩,⟨(R u107 Z2230 107),Z7042,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z7760 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5413 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6608,Z1740,Z1740⟩,⟨Z2455,Z7222,Z2455,Z2455⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R (R Z5765 u56 56) u120 120),Z1056,Z1056⟩,⟨(R Z1895 u5 5),Z6810,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7536,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4947 u26 26) u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6060,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2024,(R Z6891 u28 28),Z2024,Z2024⟩,⟨(R u121 Z2963 121),(R Z7674 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R (R Z5307 u56 56) u120 120),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6432,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2258,Z7099,Z2258,Z2258⟩,⟨Z3375,Z7798,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z804 80),Z5537,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1760,(R Z6692 u108 108),Z1760,Z1760⟩,⟨(R u57 Z2518 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4791 u26 26) u90 90),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1105,(R (R Z5840 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1925,Z6832,Z1925,Z1925⟩,⟨Z2766,Z7581,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z424 65),Z5013,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6152,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2080 u120 120),Z6921,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3102,Z7709,Z3102,Z3102⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5350 u26 26) u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u80 Z1651 80),Z6492,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2320 u61 61),(R Z7132 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3424,(R Z7828 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),Z5588,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z6731,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2584,Z7326,Z2584,Z2584⟩,Z3733⟩⟩,⟨⟨⟨Z290,Z4845,Z290,Z290⟩,⟨Z1128,Z5918,Z1128,Z1128⟩,⟨Z1957,Z6850,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z7600,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z481,(R (R Z5201 u26 26) u90 90),Z481,Z481⟩,⟨Z1484,Z6244,Z1484,Z1484⟩,⟨(R u121 Z2128 121),Z6986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z7735 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z705,(R (R Z5376 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z6552 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2364 62),Z7177,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3524⟩,⟨⟨(R Z915 u90 90),Z5665,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,Z6751,Z1831,Z1831⟩,⟨(R Z2635 u59 59),Z7383,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R (R u20 Z992 20) u28 28),Z5732,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1866 u108 108),Z6795,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2674,Z7519,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4926,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1174 71),Z6012,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z6876,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z7637,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z575,Z5271,Z575,Z575⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6392,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u107 Z2235 107),(R Z7049 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,(R (R Z7765 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z790 80),Z5511,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1746,Z6632,Z1746,Z1746⟩,⟨(R (R Z2478 u16 16) u64 64),Z7230,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,Z5772,Z1067,Z1067⟩,⟨Z1902,(R Z6814 u108 108),Z1902,Z1902⟩,⟨Z2719,(R Z7557 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4973,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1235,Z6084,Z1235,Z1235⟩,⟨Z2045,Z6895,Z2045,Z2045⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z5332 u26 26) u90 90),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u80 Z1635 80),Z6448,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2262,(R Z7103 u108 108),Z2262,Z2262⟩,⟨Z3382,(R Z7804 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z808 80),Z5545,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1764,Z6712,Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z7262,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R (R Z4796 u26 26) u56 56) u90 90) u120 120),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1113,(R (R Z5850 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1931,Z6837,Z1931,Z1931⟩,⟨Z2771,Z7586,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z431 65),Z5019,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6184,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u57 Z2089 57),(R Z6955 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,Z7718,Z3119,Z3119⟩⟩,⟨⟨Z661,(R (R Z5359 u26 26) u90 90),Z661,Z661⟩,⟨(R u1 Z1663 1),Z6508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z7141 u108 108),Z2339,Z2339⟩,⟨Z3441,Z7846,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5605 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z6736,Z1819,Z1819⟩,⟨Z2590,(R Z7339 u108 108),Z2590,Z2590⟩,Z3741⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),Z5942,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,Z6856,Z1966,Z1966⟩,⟨(R u63 Z2836 63),Z7606,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z489 u90 90),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1495,Z6260,Z1495,Z1495⟩,⟨Z2151,(R Z6992 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3208 126),(R Z7741 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5390 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z6564 u28 28),Z1712,Z1712⟩,⟨Z2401,Z7185,Z2401,Z2401⟩,Z3574⟩,⟨⟨Z956,(R (R Z5690 u56 56) u120 120),Z956,Z956⟩,⟨Z1835,Z6756,Z1835,Z1835⟩,⟨Z2644,(R Z7491 u28 28),Z2644,Z2644⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z5703,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1845,Z6765,Z1845,Z1845⟩,⟨Z2658,Z7499,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4865 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5968,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u110 110),Z6862,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7614 u108 108),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5227,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u126 Z1530 126),Z6284,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2171,(R Z6999 u28 28),Z2171,Z2171⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7748 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1729,Z6580,Z1729,Z1729⟩,⟨Z2429,(R Z7205 u28 28),Z2429,Z2429⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u5 5),Z5741,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1873,Z6801,Z1873,Z1873⟩,⟨(R u20 Z2682 20),(R Z7525 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4939 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1193 20),Z6030,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2013 71),Z6883,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z584 80),Z5292,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1600 u91 91),(R Z6410 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R u107 Z2240 107) u108 108),Z7083,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3351,Z7777,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z5518 u56 56) u120 120),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1753,Z6656,Z1753,Z1753⟩,⟨(R u80 Z2500 80),Z7242,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3647⟩⟩,⟨⟨⟨Z87,Z4741,Z87,Z87⟩,⟨(R Z1075 u69 69),(R (R Z5786 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1918,Z6823,Z1918,Z1918⟩,⟨Z2738,(R Z7568 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4988 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1352 27),Z6120,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2058,Z6900,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7699,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z632,(R (R Z5338 u26 26) u90 90),Z632,Z632⟩,⟨Z1641,Z6468,Z1641,Z1641⟩,⟨Z2295,(R Z7114 u108 108),Z2295,Z2295⟩,⟨Z3390,Z7811,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5563 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6718,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u121 Z2551 121),Z7309,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4824,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1119,(R (R Z5866 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1945,(R Z6842 u28 28),Z1945,Z1945⟩,⟨(R u62 Z2789 62),(R Z7591 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z462,Z5040,Z462,Z462⟩,⟨(R (R Z1469 u30 30) u61 61),Z6208,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2115 121),Z6966,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7723 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5366 u26 26) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1677 1),Z6524,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2347,Z7158,Z2347,Z2347⟩,Z3451⟩,⟨⟨(R u20 Z880 20),(R (R Z5635 u56 56) u120 120),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1824,Z6742,Z1824,Z1824⟩,⟨Z2607,(R Z7356 u28 28),Z2607,Z2607⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),Z5711,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1851,Z6771,Z1851,Z1851⟩,⟨Z2663,(R Z7508 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4886 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1161 71),Z5988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z6869,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u127 127),Z7621,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z546,Z5258,Z546,Z546⟩,⟨(R u126 Z1542 126),Z6360,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7026,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7754 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5406 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,Z6596,Z1736,Z1736⟩,⟨(R u107 Z2440 107),Z7216,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5750 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1888,Z6807,Z1888,Z1888⟩,⟨Z2700,(R Z7529 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4944 u26 26) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1210,Z6048,Z1210,Z1210⟩,⟨(R u71 Z2021 71),Z6888,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z7662,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z599,(R (R Z5300 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),Z6424,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2255,Z7094,Z2255,Z2255⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z5529 u56 56) u120 120),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1757,Z6672,Z1757,Z1757⟩,⟨(R u57 Z2512 57),(R Z7248 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4787 u26 26) u90 90),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1082,(R (R Z5829 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1922 u69 69),(R Z6829 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2751,(R Z7578 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z418 65),Z5006,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z6136,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R Z2077 u120 120),Z6906,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7706,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5345 u26 26) u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u80 Z1646 80),(R Z6480 u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2316 u61 61),(R Z7124 u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3417,Z7822,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z5577,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1796 107),Z6726,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2579,Z7321,Z2579,Z2579⟩,Z3727⟩⟩,⟨⟨⟨Z287,Z4838,Z287,Z287⟩,⟨Z1125,Z5890,Z1125,Z1125⟩,⟨Z1953,(R Z6847 u28 28),Z1953,Z1953⟩,⟨(R u126 Z2806 126),(R Z7595 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z473,(R (R Z5197 u26 26) u90 90),Z473,Z473⟩,⟨Z1474,Z6224,Z1474,Z1474⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6976,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7729 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5371 u26 26) u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1694 65),(R Z6536 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2358 62),(R Z7168 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3519⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5653,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,Z6747,Z1828,Z1828⟩,⟨Z2613,Z7367,Z2613,Z2613⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),Z5726,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1860,Z6778,Z1860,Z1860⟩,⟨Z2668,Z7516,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z4899,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6004,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z6873,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7629 u108 108),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z561,Z5264,Z561,Z561⟩,⟨(R u27 Z1554 27),Z6378,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u107 Z2232 107),Z7044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,(R Z7761 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z785 80),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1741,(R Z6616 u108 108),Z1741,Z1741⟩,⟨Z2459,(R Z7223 u108 108),Z2459,Z2459⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,Z5766,Z1058,Z1058⟩,⟨(R Z1897 u5 5),Z6811,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7537,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6068,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,⟨(R u121 Z2964 121),Z7676,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5327 u26 26) u90 90),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6436 u108 108),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2259,Z7100,Z2259,Z2259⟩,⟨Z3376,(R Z7799 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z805 80),Z5538,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1761,(R Z6700 u108 108),Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z7259,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4792 u26 26) u90 90),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1106,Z5841,Z1106,Z1106⟩,⟨Z1926,Z6833,Z1926,Z1926⟩,⟨Z2767,Z7582,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z427 65),Z5014,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6160,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2081 u120 120),Z6926,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3106,Z7712,Z3106,Z3106⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5353 u26 26) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u80 Z1652 80),(R Z6496 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2332,(R Z7135 u28 28),Z2332,Z2332⟩,⟨Z3425,Z7835,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),Z5591,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),Z6732,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,Z7327,Z2585,Z2585⟩,Z3735⟩⟩,⟨⟨⟨Z291,(R (R Z4846 u56 56) u120 120),Z291,Z291⟩,⟨Z1129,Z5926,Z1129,Z1129⟩,⟨Z1960,Z6851,Z1960,Z1960⟩,⟨(R u126 Z2818 126),(R Z7601 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z484,(R (R Z5202 u26 26) u90 90),Z484,Z484⟩,⟨Z1485,Z6248,Z1485,Z1485⟩,⟨Z2136,Z6987,Z2136,Z2136⟩,⟨(R u126 Z3201 126),(R Z7736 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5378 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z6554 u28 28) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2365 62),Z7179,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3525⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5669 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1832,Z6752,Z1832,Z1832⟩,⟨(R Z2637 u59 59),Z7386,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5734,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1868 u108 108),(R Z6796 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u20 Z2675 20),Z7520,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z334,Z4927,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z6016 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z6877,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z7639 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 Z577 80),Z5272,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u63 Z1569 63),Z6400,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7052,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3328,(R Z7766 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z791 80),Z5513,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1749,Z6636,Z1749,Z1749⟩,⟨(R (R Z2480 u16 16) u64 64),Z7232,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u69 69),(R (R Z5776 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1903,Z6816,Z1903,Z1903⟩,⟨Z2722,Z7559,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4976 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6088 u108 108),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2052,Z6896,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5333 u26 26) u90 90),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1637,Z6452,Z1637,Z1637⟩,⟨(R Z2264 u43 43),Z7105,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z809 80),Z5547,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1765,Z6713,Z1765,Z1765⟩,⟨(R u121 Z2544 121),(R Z7279 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩⟩,⟨⟨⟨Z247,Z4813,Z247,Z247⟩,⟨Z1114,(R (R Z5854 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1937,Z6838,Z1937,Z1937⟩,⟨Z2772,Z7587,Z2772,Z2772⟩⟩,⟨⟨Z436,Z5029,Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),Z6188,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),Z6956,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u108 108),(R Z7719 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u1 Z1666 1),Z6510,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u110 110),Z7145,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3443⟩,⟨⟨Z859,Z5610,Z859,Z859⟩,⟨Z1820,Z6737,Z1820,Z1820⟩,⟨Z2596,Z7347,Z2596,Z2596⟩,Z3750⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4856 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),Z5950,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z6857,Z1969,Z1969⟩,⟨(R u63 Z2839 63),Z7607,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5206 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1496,Z6264,Z1496,Z1496⟩,⟨Z2157,(R Z6993 u28 28),Z2157,Z2157⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7742 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5393 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,(R Z6568 u28 28),Z1718,Z1718⟩,⟨(R u63 Z2404 63),Z7187,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3575⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5691,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1836,Z6758,Z1836,Z1836⟩,⟨Z2645,Z7494,Z2645,Z2645⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38975 ok38975)
