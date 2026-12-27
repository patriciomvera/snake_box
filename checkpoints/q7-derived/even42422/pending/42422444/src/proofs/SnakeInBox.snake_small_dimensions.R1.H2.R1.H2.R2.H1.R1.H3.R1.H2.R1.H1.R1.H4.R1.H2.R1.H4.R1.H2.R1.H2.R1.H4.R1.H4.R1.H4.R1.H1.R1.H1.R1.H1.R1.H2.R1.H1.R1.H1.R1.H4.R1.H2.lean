import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 94563637493800) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1035933474257207360) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 7674611227969055965204) (lf 7315742821) (lf 7315742821))) (node (node (lf 79791760605869319544422404) (lf 9328820264) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695749628042) (lf 17046683688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 17046683724) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 8560172043696106668064) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 102260219002891) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 139646432886836) (lf 3691405347) (lf 3691405347)) (node (lf 8120967193) (lf 882795695173042212) (lf 8120967193) (lf 8120967193)) (node (lf 3227925) (lf 891817192172601406) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776339) (lf 1138784) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028256) (lf 128649974612022) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 8191291192222633558024) (lf 61029942616135) (lf 61029942616135)) (lf 3244351))) (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 102258474139688) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729259970569) (lf 128655746220096) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361574202983892762670) (lf 8781343815899115896854) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1663115) (lf 94563637493767) (lf 1663115) (lf 1663115)) (node (lf 96768634470540) (lf 1144008871808253996) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972615) (lf 1144040757645852756) (lf 14966972615) (lf 14966972615)) (node (lf 208915397509228) (lf 7674701308757696561188) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10268876933) (lf 1144019866924613643) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578646) (lf 6040485940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 7674512142180183867400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 999913478834339920) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 128649974775862) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 8191020978444014092300) (lf 135805324288167) (lf 135805324288167)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1144019866924613672) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 109957605965896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007735) (lf 8781532967083465801750) (lf 1007735) (lf 1007735))) (node (node (lf 385055) (lf 5637570571) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 11543347244) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 17046683738) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 125353654517836) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454634) (lf 15301640244) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 828752500516749320) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 8560226106682844512324) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 10200973336) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 1144050653250650166) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 8560054939110678544396) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 837753102903230488) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 6443188264) (lf 58827831877675) (lf 58827831877675)) (node (lf 128656485138570) (lf 688204) (lf 128656485138570) (lf 128656485138570)) (node (lf 1728691) (lf 7674701303260138422298) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 5637586955) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 11543511084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577716375) (lf 139653278580836) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 909828291207708714) (lf 3293449) (lf 3293449))) (node (node (lf 88520954912905) (lf 136347495596039) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405487) (lf 105558217064502) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139018789) (lf 7305703361494888349704) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 3422855203) (lf 1035911484024717336) (lf 3422855203) (lf 3422855203)) (node (lf 125357748953220) (lf 1053944574500356154) (lf 125357748953220) (lf 125357748953220)) (node (lf 136355080093896) (lf 7674521155976508391444) (lf 136355080093896) (lf 136355080093896)) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1053936877918584872) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1144019866924777536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1044936278552674324) (lf 7315693613) (lf 7315693613))) (node (node (lf 900803497552822404) (lf 125351036780555) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 24741897609229) (lf 94563637559340) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 737364) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 8781695102167609573408) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013756563) (lf 1026922976333217803) (lf 12013756563) (lf 12013756563)) (node (lf 102266595197074) (lf 12885426228) (lf 102266595197074) (lf 102266595197074)) (node (lf 1549304248956157976) (lf 127555697860712) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3211543) (lf 1071961177267748926) (lf 3211543) (lf 3211543))) (node (node (lf 1319067) (lf 15301927012) (lf 1319067) (lf 1319067)) (node (lf 106115691323553) (lf 6443139126) (lf 106115691323553) (lf 106115691323553)) (node (lf 65428391780423) (lf 5682263784414951669772) (lf 65428391780423) (lf 65428391780423)) (lf 3375425))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 126450682740776) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028745) (lf 109956800544840) (lf 7047028745) (lf 7047028745)) (node (lf 140203773485263) (lf 7010501420816051503126) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017446539126980612) (lf 94567328907308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8412580083304722071596) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 17046683732) (lf 53331750412365) (lf 53331750412365)) (node (lf 14093884496544902529086) (lf 828755801064947750) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30238650343447) (lf 109957605818375) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417560) (lf 688180) (lf 12886417560) (lf 12886417560)) (node (lf 12913288357382577569822) (lf 6051225685288554807304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326241) (lf 1071984267011932264) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 17046683659) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1035953265466703926) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 6272586616372495335436) (lf 127008828350631) (lf 127008828350631)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 13422362664) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249731208) (lf 1026930672914923592) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007715) (lf 8781370839695903424538) (lf 1007715) (lf 1007715))) (node (node (lf 1302667) (lf 125351036878859) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1026915279752036396) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 1117018059967332448) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 7674728331454972461094) (lf 3260675) (lf 3260675))) (node (node (lf 1677910025) (lf 136348502523980) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 15704342580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181459491) (lf 6494001586253917896712) (lf 7181459491) (lf 7181459491)) (node (lf 3162411) (lf 8560226107782356140102) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 8486340027006813945880) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021381) (lf 105565599039546) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738633) (lf 909828289194442764) (lf 66527500738633) (lf 66527500738633)) (lf 3178841))) (node (node (node (lf 581639) (lf 83572212531224) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 125351037239336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 737356) (lf 59928551710789) (lf 59928551710789)) (node (lf 958549) (lf 8191291202118238208026) (lf 958549) (lf 958549))) (node (node (lf 5435957257) (lf 125353386082358) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132547092496) (lf 9371972904725949218860) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 135254830104726) (lf 139653412798566) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244301) (lf 891813893100847152) (lf 3244301) (lf 3244301))) (node (node (lf 720660063086346376) (lf 139646433132555) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200686117023) (lf 12885426230) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076771388835266596) (lf 882806691161735176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506485)) (node (node (lf 11476967587) (lf 1026904284635856920) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 9371972912422530613306) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 6051252713483388846100) (lf 61030076604459) (lf 61030076604459)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 3624304680) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028807) (lf 1116998268757999680) (lf 7047028807) (lf 7047028807)) (node (lf 69826438324303) (lf 7674728321559367811092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1138699) (lf 1105960) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1116987273641361452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 128649974775892) (lf 7449862223) (lf 7449862223)) (node (lf 16712122552) (lf 7674593222366639472676) (lf 16712122552) (lf 16712122552))) (node (node (lf 46732801122323) (lf 1116994971229945914) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461588500) (lf 109957605818420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002650) (lf 6272523563778688778248) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326231) (lf 1044942878038360132) (lf 3326231) (lf 3326231))) (node (node (lf 10805747853) (lf 1117018061242564708) (lf 10805747853) (lf 10805747853)) (node (lf 106115624206496) (lf 688182) (lf 106115624206496) (lf 106115624206496)) (node (lf 108203214782563297027211302) (lf 6272559594774731063308) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 102260219002920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 1053952271081635912) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983758) (lf 7674638250666331865110) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 139275) (lf 11543863340) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 900814489917128748) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 136347495694426) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140204310388927) (lf 7674638259462424887334) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256632915856673923078) (lf 13422362631) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 128649974726708) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 7674539163777948139528) (lf 6510338129) (lf 6510338129)) (node (lf 3227941) (lf 8191291221909447508030) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 10200875032) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 15435874358) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 8781343810401557757964) (lf 135805189808295) (lf 135805189808295)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 125351037075496) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979623499) (lf 125357748158536) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 828753601236353050) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 1138740) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 1116987273641623596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 1117021358502264928) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 8560199068592405823526) (lf 3449251) (lf 3449251))) (node (node (lf 2214797321) (lf 9060483156) (lf 2214797321) (lf 2214797321)) (node (lf 69823350956087) (lf 1144050653250650164) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 8781695125257353756746) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919787536) (lf 900803494398197784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115943860034904068) (lf 102260621803578) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282128667113555558440) (lf 7453376395475658784780) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342681))) (node (node (node (lf 1630343) (lf 1035911486239457304) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 1053967664244621352) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162573) (lf 136347495694412) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147495) (lf 8560036935707285307424) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 442379) (lf 1204243) (lf 1204243)) (node (lf 12886352046) (lf 136350985551916) (lf 12886352046) (lf 12886352046)) (node (lf 6510256201) (lf 139654620758136) (lf 6510256201) (lf 6510256201)) (node (lf 3162383) (lf 7305793455477668479024) (lf 3162383) (lf 3162383))) (node (node (lf 828750302635262088) (lf 737291) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1144019871287689390) (lf 1026930672914726966) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 128108474179749) (lf 1044936277747367944) (lf 128108474179749) (lf 128108474179749)) (lf 3424567)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 9371999934020294885434) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 6125057704176870785044) (lf 131407411962059) (lf 131407411962059)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 6442876968) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874309) (lf 125357211287616) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538450182190) (lf 8191291198819703324692) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 614411) (lf 94561490010123) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 94564442882092) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1053967664244621396) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 7305703376888051138596) (lf 1007723) (lf 1007723))) (node (node (lf 10182981044251920580612) (lf 12886007872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65425170161703) (lf 1117002666804314164) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 1071965575314260038) (lf 3244315) (lf 3244315))) (node (node (lf 87971266199692) (lf 1144040758518464614) (lf 87971266199692) (lf 87971266199692)) (node (lf 4765294659) (lf 128649974726710) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 7231790286609372577804) (lf 135805726957799) (lf 135805726957799)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 1144016568389681192) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 1026930672914825288) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712428351662) (lf 1071957876451164182) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 253963) (lf 109960223064116) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 94563637755948) (lf 7449468967) (lf 7449468967)) (node (lf 1712334) (lf 15704342618) (lf 1712334) (lf 1712334)) (node (lf 140204243271870) (lf 891813892429758502) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671546515) (lf 1117002667811340360) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 786484) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457250336) (lf 7674566185375712411656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 8560181070686570725444) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 94568200896536) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 1117021358502264886) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 7674593209172499939340) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 83572212170776) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 126450682986536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99740291233317385788735498) (lf 136352864600136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 7453250302382673575962) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 102258474139659) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 11543461932) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967005335) (lf 9150621013826612281444) (lf 14967005335) (lf 14967005335)) (node (lf 3178761) (lf 8781587019075087368230) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 126452897726548) (lf 101715094462613) (lf 101715094462613)) (node (lf 96111964126363120197550110) (lf 1026922976333217846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 7231889363602151653384) (lf 15772442819) (lf 15772442819)) (lf 3178801)) (node (node (lf 105563922088088) (lf 10201169944) (lf 105563922088088) (lf 105563922088088)) (node (lf 109964384813188) (lf 12482936890) (lf 109964384813188) (lf 109964384813188)) (node (lf 136904835915977) (lf 8781695091172493295628) (lf 136904835915977) (lf 136904835915977)) (lf 3473755))) (node (node (node (lf 22541666230281) (lf 109960491499560) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 15435874344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 15435874380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986798647) (lf 1071957877122252832) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 136347495350283) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 5637586996) (lf 3959857203) (lf 3959857203)) (node (lf 5704851481) (lf 936831194120192022) (lf 5704851481) (lf 5704851481)) (node (lf 3293455) (lf 8191291214212866113584) (lf 3293455) (lf 3293455))) (node (node (lf 10404368998033136959498) (lf 126452897726560) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1144019321196232862) (lf 5637767222) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 125909249589412) (lf 7674728314962298044424) (lf 125909249589412) (lf 125909249589412)) (lf 3391803)) (node (node (lf 1351717) (lf 94561624227880) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 900825484228100160) (lf 15503794375) (lf 15503794375)) (node (lf 130857656139946) (lf 7674584206371291693076) (lf 130857656139946) (lf 130857656139946)) (lf 3539301))))) (node (node (node (node (node (lf 90117) (lf 3539303) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 94564442800168) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 12885524544) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 7674638249566820237332) (lf 7315742797) (lf 7315742797))) (node (node (lf 79791760605869320014209030) (lf 9328869416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 1144050653250650152) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 6443188308) (lf 6376005711) (lf 6376005711)) (node (lf 2089207) (lf 8781532972581023940640) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 102263910203450) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 12482723892) (lf 3691405331) (lf 3691405331)) (node (lf 8120770585) (lf 101166210785318) (lf 8120770585) (lf 8120770585)) (node (lf 3277077) (lf 909831590682116158) (lf 3277077) (lf 3277077))) (node (node (lf 837756402512576650) (lf 1035953267681312868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926222913568) (lf 622646) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 8560226073697495678984) (lf 61029942616103) (lf 61029942616103)) (lf 3277119))) (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 105557411676200) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 136352327729216) (lf 7047094345) (lf 7047094345)) (node (lf 140203773485287) (lf 828750302432985110) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1155085) (lf 94563637493771) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 102266124582956) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040714439) (lf 15704342612) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 7674728330355460833316) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 109960491532360) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512780695877238806) (lf 6443139124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393756454942) (lf 6124994647185017716744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 1044949475108126800) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 786486) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 8559955859918876213260) (lf 128108608413863) (lf 128108608413863)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 109957605818408) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1026930672914874440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974947) (lf 8560181045397803286550) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 9328820276) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1116987273641558060) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1035953265466703968) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 128652189450316) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454618) (lf 1117018059967332404) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913024067) (lf 7305649318299359805448) (lf 6913024067) (lf 6913024067)) (node (lf 3424553) (lf 8781587035567761784900) (lf 3424553) (lf 3424553))) (node (node (lf 14966841503) (lf 83568923951128) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715013) (lf 864793388674187322) (lf 55530236715013) (lf 55530236715013)) (node (lf 57731273498665) (lf 8560081960708442816524) (lf 57731273498665) (lf 57731273498665)) (lf 3424597))) (node (node (node (lf 73735) (lf 900803497418096664) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 126450683035688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576127045770) (lf 136347495596108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135255098540210) (lf 7674728324857902694426) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5435957261) (lf 9328820278) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 8634103141776224976940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577519767) (lf 128658296356966) (lf 16577519767) (lf 16577519767)) (node (lf 3326217) (lf 1044936280029069354) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349909) (lf 136348502523988) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 105558753935414) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304280644) (lf 7674638242969750470664) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391797)) (node (node (lf 2886000675) (lf 1053925882802634776) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 12483035194) (lf 1630279) (lf 1630279)) (node (lf 136355080077512) (lf 8559964871516177481748) (lf 136355080077512) (lf 136355080077512)) (lf 3293535)))) (node (node (node (node (lf 155655) (lf 3391851) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 11543085096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 1026926274868363328) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 1071957876316946452) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960357789828) (lf 126453166161960) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403964965) (lf 94564040212524) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 136347495645268) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456441) (lf 6494001601647080685604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 12482723847) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 1116998268757737524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 936853184352747582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 891820490707484740) (lf 3227927) (lf 3227927))) (node (node (lf 10403094669) (lf 15301640203) (lf 10403094669) (lf 10403094669)) (node (lf 106115288670369) (lf 125351037141046) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 442408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 109957203198024) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485231) (lf 7674584207470803320854) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797121270128132100) (lf 1026915279751708683) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1144050653250650196) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902398014) (lf 7674611237864660615206) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84022336846697872777953286) (lf 109960223260744) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 136347495596084) (lf 16644571321) (lf 16644571321)) (node (lf 17114587343) (lf 6125012661583527231496) (lf 17114587343) (lf 17114587343)) (node (lf 3359011) (lf 7674728344649111994430) (lf 3359011) (lf 3359011))) (node (node (lf 4228112407) (lf 17046790270) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1053967664244621366) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 7010456379322219577356) (lf 135805726941383) (lf 135805726941383)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 5637767208) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1053952271081799752) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 6125057707475405668378) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 126452897726516) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 1035922479140995116) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 15435874400) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 8781532975879558823974) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 136348770959436) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 1144042956669141044) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 8781587036667273412678) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293649) (lf 102264782405656) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926090784102505085681668) (lf 9150449853951027707962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 936849886958714892) (lf 66527500738601) (lf 66527500738601)) (lf 3211609))) (node (node (node (lf 1122439) (lf 83572212580376) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 126450683084840) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 126450683084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7674584212968361459744) (lf 958517) (lf 958517))) (node (node (lf 3288604689) (lf 125351036895243) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 126455380754476) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254024700054) (lf 136355146301546) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260685) (lf 1044936280431722544) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635278484) (lf 125351037190155) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200551866543) (lf 109956263641142) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304034852) (lf 891813890416492552) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522869)) (node (node (lf 12013838499) (lf 1035911484024815640) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 126456320278586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 7674566191972782178324) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 105557411659816) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528713) (lf 1144019866924875840) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324271) (lf 7674737328758622568468) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 106507) (lf 327691) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 1144008871808237612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 786516) (lf 14027448523) (lf 14027448523)) (node (lf 136905708339384) (lf 8560036937906308562980) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 46732801155093) (lf 1144016568389681163) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 1026930672914726964) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844702937114) (lf 6493884492663606050824) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490073) (lf 1071964475802632260) (lf 3490073) (lf 3490073))) (node (node (lf 1319061) (lf 15436144742) (lf 1319061) (lf 1319061)) (node (lf 869299194036617376) (lf 136347495596086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407277777123) (lf 6493920523659648335884) (lf 131407277777123) (lf 131407277777123)) (lf 3178821))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 102260621656104) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614601) (lf 13422395464) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983726) (lf 909828289865531414) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253969) (lf 1116987274648551468) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 8412616112101741101100) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 1053967664244621402) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204310257855) (lf 8560081975002093977638) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856606773254) (lf 13422878792) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 737332) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338081) (lf 6051252706886319079432) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 8560226103384309628990) (lf 3309861) (lf 3309861))) (node (node (lf 10805829783) (lf 7379472332187444281368) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1117019159478976566) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 8560027917512914272268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929636) (lf 622632) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 58829979639883) (lf 9150611991234194735176) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 7453232287984164061210) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 136348502523956) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1144008871808499756) (lf 1450033) (lf 1450033)) (node (lf 5704818709) (lf 16643981408) (lf 5704818709) (lf 5704818709)) (node (lf 3514795) (lf 8781559997477323096102) (lf 3514795) (lf 3514795))) (node (node (lf 10330320810210796666888) (lf 9328918612) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 69823350956063) (lf 102260219002934) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 7674593206973476683784) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 8781695128555888640080) (lf 3326251) (lf 3326251))) (node (node (lf 10805829785) (lf 900803494800850968) (lf 10805829785) (lf 10805829785)) (node (lf 125907571876035) (lf 102261024456762) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196222757367775272) (lf 8191264172823892541452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359067))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 15301640232) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 1053967664244621388) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 7674638256163890004000) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1138742) (lf 1543675923) (lf 1543675923)) (node (lf 12886352044) (lf 139649520484396) (lf 12886352044) (lf 12886352044)) (node (lf 8120967253) (lf 666609718516678668) (lf 8120967253) (lf 8120967253)) (node (lf 3211535) (lf 8560172052492199690288) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 136348502523994) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 1053952271081603126) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 127558718603460) (lf 7305766411889671651336) (lf 127558718603460) (lf 127558718603460)) (lf 3473719)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 136351925076026) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962027) (lf 6493992585651732906004) (lf 131407411962027) (lf 131407411962027)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 426024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 9371972915721065496640) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 8560226080294565445652) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 94567328546860) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 1026915279751790636) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 15301640276) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 7674638258362913259556) (lf 1007707) (lf 1007707))) (node (node (lf 10182981059645284720658) (lf 12885426187) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 65425170161687) (lf 5637767220) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825498701915) (lf 6493920521460625080328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 936859785516154954) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 737334) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 7305577262904345001996) (lf 131407277777095) (lf 131407277777095)) (lf 3342661))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 126455515504774) (lf 1026926274868150312) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595131529) (lf 1053952271081701448) (lf 128106595131529) (lf 128106595131529)) (node (lf 9372022478413690945710) (lf 7674701301061115166742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 385035) (lf 5100699659) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 94564443062316) (lf 7449600047) (lf 7449600047)) (node (lf 14027440328) (lf 1117021358502264922) (lf 14027440328) (lf 14027440328)) (node (lf 140204243140798) (lf 909828290939273254) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 711652314142883974) (lf 5637767179) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276699) (lf 136347495694388) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7674755369545411149892) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 900803493190074392) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1144042956669141046) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 8560036924712169029644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 774702708119928856) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 128649974677544) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 139651399532616) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023603) (lf 7453277323980437848090) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354269830) (lf 109960223064118) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 35737416605737) (lf 1026915279752134700) (lf 35737416605737) (lf 35737416605737)) (node (lf 14161600663) (lf 9371981942711529554020) (lf 14161600663) (lf 14161600663)) (node (lf 3211529) (lf 8781695105466144456742) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929289) (lf 128649974677515) (lf 88520954929289) (lf 88520954929289)) (node (lf 96114251527134608856825886) (lf 1035930175722176566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772442787) (lf 7674611221371986198536) (lf 15772442787) (lf 15772442787)) (lf 3211569)) (node (node (lf 1335331) (lf 1116976278525280280) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1116994970223018042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 6051207677487115059220) (lf 136904835899593) (lf 136904835899593)) (lf 3490139))) (node (node (node (lf 79790579942186610048679940) (lf 5100601355) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 15704342568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531337228) (lf 15704342604) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114800375) (lf 7674701306558673305632) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 136348770959414) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 125351036895284) (lf 3557187619) (lf 3557187619)) (node (lf 8120868889) (lf 909811795379175450) (lf 8120868889) (lf 8120868889)) (node (lf 3326223) (lf 8781587024572645507120) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 786439) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 6443073590) (lf 1581121) (lf 1581121)) (node (lf 127558718357668) (lf 8560172030501967134728) (lf 127558718357668) (lf 127558718357668)) (lf 3440955)) (node (node (lf 29139809902627) (lf 837764092583575592) (lf 29139809902627) (lf 29139809902627)) (node (lf 15503777987) (lf 109964048269376) (lf 15503777987) (lf 15503777987)) (node (lf 130857655943338) (lf 6494001592850987663380) (lf 130857655943338) (lf 130857655943338)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 1026915279751708712) (lf 55528088969221) (lf 55528088969221)) (node (lf 4899528773) (lf 1026926274868314176) (lf 4899528773) (lf 4899528773)) (node (lf 7315742765) (lf 8560081965106489327636) (lf 7315742765) (lf 7315742765))) (node (node (lf 110511187370117) (lf 9060483112) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 94561624293420) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 125351037190228) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 8560181050895361425440) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 102260621656075) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 105558753935412) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054011318296) (lf 101166210834470) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3326229) (lf 936853188446388286) (lf 3326229) (lf 3326229))) (node (node (lf 10805797013) (lf 1053967664244621323) (lf 10805797013) (lf 10805797013)) (node (lf 106115691389105) (lf 136347495530550) (lf 106115691389105) (lf 106115691389105)) (node (lf 65427989127239) (lf 8781587002582412951560) (lf 65427989127239) (lf 65427989127239)) (lf 3309887))) (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 5637586984) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416009) (lf 139650862661696) (lf 5436416009) (lf 5436416009)) (node (lf 131407411994831) (lf 7674566193072293806102) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9887652990688889487364) (lf 94567328809004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96768634421388) (lf 864785691555921964) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040845519) (lf 1117021358502264916) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 8191291207615796346916) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 109956800512007) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 125351037141044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658228184424664121374) (lf 828744803935240200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 1071971072872398928) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 16644137080) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 136347495694390) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1026930672914726952) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 1053952271081750600) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974931) (lf 8191291199919214952470) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 6040223755) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1144008871808434220) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 1053967664244621408) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 7674701309857208188966) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 622603) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155389082) (lf 1144039658134208564) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024035) (lf 7674584199774221926408) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 8560199086184591867974) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104918) (lf 1053925882802389016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 8412580091001303466042) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500754985) (lf 855785093665898508) (lf 66527500754985) (lf 66527500754985)) (lf 3490133))) (node (node (node (lf 188423) (lf 83572212465688) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 128649974726696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 6443188300) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 7453376403172240179226) (lf 991349) (lf 991349))) (node (node (lf 2214731785) (lf 9060483126) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 125355869110316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830104774) (lf 9371999958209550696550) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178765) (lf 8191291210914331230250) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 136347495596043) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117051) (lf 1026926274868150326) (lf 140200686117051) (lf 140200686117051)) (node (lf 107598678076773038304280612) (lf 8560081958509419560968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 87650737709102135901454371) (lf 10201235480) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56629748359235) (lf 1144016568389992506) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925227) (lf 8781325800401094754324) (lf 1925227) (lf 1925227)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1116987273641295912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 12885639232) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 7674701299961603538964) (lf 1957999) (lf 1957999))) (node (node (lf 900803497552822404) (lf 128652189450280) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 94564442865708) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 125351037239380) (lf 6375989319) (lf 6375989319)) (node (lf 16712122600) (lf 828753601907441700) (lf 16712122600) (lf 16712122600))) (node (node (lf 7748434236364146507923) (lf 12482723851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 109956263641140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 5460866824533992112136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 909834889216999492) (lf 3277079) (lf 3277079))) (node (node (lf 1269909) (lf 15301959780) (lf 1269909) (lf 1269909)) (node (lf 106115624272048) (lf 126450682986550) (lf 106115624272048) (lf 106115624272048)) (node (lf 108203214782563847118798886) (lf 6051198665889813790732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440961))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 139646432886824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 109957605851208) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452495) (lf 828753600967917590) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11610988677) (lf 11543085063) (lf 11610988677) (lf 11610988677)) (node (lf 4228259887) (lf 900814488574951468) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 128649974775898) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14093884496544365527102) (lf 828759099599880230) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256524826167014998022) (lf 109957605818379) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16644513944) (lf 6443188276) (lf 16644513944) (lf 16644513944)) (node (lf 17114587295) (lf 6493947543058389352456) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 7674737351848366751806) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 837753097467265048) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 15301640246) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 7453178237092054122508) (lf 135805726941351) (lf 135805726941351)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 6040420392) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 13422559304) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007667) (lf 6493992588950267789338) (lf 1007667) (lf 1007667))) (node (node (lf 1695883) (lf 1105972) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 1053936877918912556) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1117019159478976608) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163))) (node (node (lf 2214797333) (lf 139646433067019) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244535) (lf 16643981364) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 7010510420318724866056) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 8781695123058330501190) (lf 3244331) (lf 3244331))) (node (node (lf 10625612834976808763408) (lf 900803493458673688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681079912863791333380) (lf 109963645616186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 1044936278015803404) (lf 57731139051561) (lf 57731139051561)) (lf 3227993))) (node (node (node (lf 1237127) (lf 83571944194072) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 128649974775848) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551710733) (lf 128649974775884) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 828753601639006240) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 126453166161974) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 128654404042796) (lf 105564995961004) (lf 105564995961004)) (node (lf 135254830006422) (lf 139653681234026) (lf 135254830006422) (lf 135254830006422)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453))) (node (node (lf 828746454143238280) (lf 128649974726667) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866527) (lf 109956800512054) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474425509) (lf 909828288926007304) (lf 128108474425509) (lf 128108474425509)) (lf 3359031)) (node (node (lf 15235063971) (lf 10201333784) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 9371981919621785370682) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288176133265261609002) (lf 8560009907512451268628) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 5637570600) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 8486529200181396406336) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291535) (lf 7674755343157132083220) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221195) (lf 1138728) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 94563637575724) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 136347495694420) (lf 14027448519) (lf 14027448519)) (node (lf 16712007864) (lf 8560054952304818077732) (lf 16712007864) (lf 16712007864))) (node (node (lf 46732801122309) (lf 105562445086784) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680279) (lf 1053952271081603124) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696388194831515674) (lf 7674476113383164837896) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 936857586492899398) (lf 3162395) (lf 3162395))) (node (node (lf 1319053) (lf 15435874315) (lf 1319053) (lf 1319053)) (node (lf 106115221553312) (lf 139646433132598) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608643271) (lf 828743704692031500) (lf 128108608643271) (lf 128108608643271)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 95668720124038) (lf 1026922976333217832) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595147913) (lf 109957203263560) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 936849887629803542) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385041) (lf 1116987274916986924) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 8633977040986658373676) (lf 7449468971) (lf 7449468971)) (node (lf 14027440328) (lf 15301640282) (lf 14027440328) (lf 14027440328)) (node (lf 140203773386943) (lf 855785095410728998) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893331) (lf 13422362635) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909018) (lf 125351037239348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 8781587032269226901566) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 774702704831594520) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 1144040757645852726) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266394278) (lf 828753600296828940) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 9060024331) (lf 11074084997) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 136347495530536) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 99739700883462732043010058) (lf 126457259802696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 7674593216869081333786) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433759) (lf 136348770959412) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 94564443177004) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308434414017740820) (lf 17046683744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3547567) (lf 8191291208715307974694) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929301) (lf 125351037140999) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705591) (lf 102260621656118) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 8560036922513145774088) (lf 15504007363) (lf 15504007363)) (lf 3391789)) (node (node (lf 12953329823) (lf 8633977029991542095896) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 12482871354) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 8781559983183671934988) (lf 136904835916005) (lf 136904835916005)) (lf 3391835))) (node (node (node (lf 22541129293829) (lf 1116976279532273688) (lf 22541129293829) (lf 22541129293829)) (node (lf 129205167055019) (lf 1117018059967332392) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124497688531386436) (lf 15301640268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523800679) (lf 855785095008075808) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 136347495350279) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 666609718919331852) (lf 6510256153) (lf 6510256153)) (node (lf 3244303) (lf 8781532981377116962864) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 136348770959450) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751483038) (lf 13422362678) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 127558718603428) (lf 7674701293364533772296) (lf 127558718603428) (lf 127558718603428)) (lf 3522871)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 139650460008506) (lf 13893181639) (lf 13893181639)) (node (lf 131407411765419) (lf 7010501419716539875348) (lf 131407411765419) (lf 131407411765419)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 136347495333928) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047028805) (lf 126456722931776) (lf 7047028805) (lf 7047028805)) (node (lf 13503584176538449985582) (lf 8781587009179482718228) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269899) (lf 94561624227851) (lf 1269899) (lf 1269899)) (node (lf 96768634470564) (lf 11543167020) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966972619) (lf 1117018059967332436) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 8560081973902582349860) (lf 1007675) (lf 1007675))) (node (node (lf 83418980840614172431630340) (lf 12886040640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437260579116744491030) (lf 125351037075508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034719) (lf 828743704423596040) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 1044946176573243466) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 15704612970) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 125351037239350) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 7453151215494289850380) (lf 131407277777063) (lf 131407277777063)) (lf 3162439))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 12885426216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 13422461000) (lf 128107132035209) (lf 128107132035209)) (node (lf 958563) (lf 7674728322658879438870) (lf 958563) (lf 958563))) (node (node (lf 647179) (lf 9328754740) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 1026915279751970860) (lf 11879702699) (lf 11879702699)) (node (lf 1712328) (lf 1144042956669141082) (lf 1712328) (lf 1712328)) (node (lf 140203706269886) (lf 936849888703545382) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1253401) (lf 9328820300) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1035953265466703924) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 6272631650169745866760) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8781560013969997512772) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 83568521281560) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 16643981366) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 8781397853597086302220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753))) (node (node (node (lf 11074183301) (lf 83571943850008) (lf 11074183301) (lf 11074183301)) (node (lf 25841543503907) (lf 688168) (lf 25841543503907) (lf 25841543503907)) (node (lf 113263322349706) (lf 6443139148) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 936849887898239002) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 5100716043) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 1035922479141093420) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716423) (lf 128658162139236) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 8560081977201117233194) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 1106004) (lf 101715631349911) (lf 101715631349911)) (node (lf 96114251527134608588390430) (lf 12482723894) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 2617548835) (lf 83569326850072) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1144016568389894202) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080093924) (lf 6124994653782087483412) (lf 136355080093924) (lf 136355080093924)) (lf 3539291))) (node (node (node (lf 79791760533807327459983364) (lf 9060384808) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695816810634) (lf 1117021358502264872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 1117021358502264908) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 8191210140623480274976) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 102259682131979) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 126450682740788) (lf 3557187603) (lf 3557187603)) (node (lf 8120967241) (lf 792723702625468452) (lf 8120967241) (lf 8120967241)) (node (lf 3178773) (lf 8781695110963702595632) (lf 3178773) (lf 3178773))) (node (node (lf 12550660251) (lf 1106016) (lf 12550660251) (lf 12550660251)) (node (lf 35738356162593) (lf 125351037075510) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 29140078338083) (lf 864785690750451752) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503843527) (lf 105558754033728) (lf 15503843527) (lf 15503843527)) (node (lf 129207784521898) (lf 828753600833699860) (lf 129207784521898) (lf 129207784521898)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 1035922479140667432) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 12885590080) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 8781442893991406600212) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572078723204) (lf 9328918568) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941055131661) (lf 864785690750517292) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 128649974726740) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 8191291205416773091360) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 102263910301754) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1026926274868150324) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248150851608) (lf 936839990213214246) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3162391) (lf 1044939579503476798) (lf 3162391) (lf 3162391))) (node (node (lf 10805797005) (lf 15301640199) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389089) (lf 6040485942) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 5534689831825006821388) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 125351036895272) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874249) (lf 9372062987713613070400) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994799) (lf 8781370837496880168982) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887797105876965343236) (lf 94567328858156) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 864785692092792876) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 16643981396) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529118) (lf 8560226089090658467876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30238247673875) (lf 109960223162440) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184537) (lf 128649974677556) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913288357932668928030) (lf 7674521149379438624776) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277089) (lf 1044957171689521246) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 139646433230902) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 7453160222693544607756) (lf 131407143526567) (lf 131407143526567)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 1053952271081603112) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044949476249747592) (lf 13422510152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974899) (lf 8781695096670051434518) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 9328918580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 94564040474668) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 15301640288) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 8560145025396877279270) (lf 3252619) (lf 3252619))) (node (node (lf 2214797335) (lf 1138764) (lf 2214797335) (lf 2214797335)) (node (lf 102816283967642) (lf 15435874356) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181459523) (lf 8560027915313891016712) (lf 7181459523) (lf 7181459523)) (node (lf 3522857) (lf 8781560015069509140550) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 10200989720) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 8486367067296275890234) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273269289) (lf 882806691430170636) (lf 57731273269289) (lf 57731273269289)) (lf 3539285))) (node (node (node (lf 319495) (lf 83571944095768) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 737320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 128649974726732) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 7674755346455666966554) (lf 958565) (lf 958565))) (node (node (lf 3288473609) (lf 9328918582) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 9150611975841031946284) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122059885166742) (lf 136354877866086) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195149) (lf 855785096081817648) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349897) (lf 136348770959444) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117039) (lf 1035933474257109046) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678058756990325784612) (lf 855785093397463048) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473717)) (node (node (lf 11208532131) (lf 1116976278525345816) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 125356808634426) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030211084363) (lf 7674539170375017906196) (lf 61030211084363) (lf 61030211084363)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1144008871808172072) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 12885688384) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 7453367392674450538516) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 109961364447366) (lf 327687) (lf 109961364447366) (lf 109961364447366)) (node (lf 11068262641749675245580) (lf 11543150636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 126450683084884) (lf 7449731143) (lf 7449731143)) (node (lf 136905708339384) (lf 7305658340891777351716) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1220629) (lf 12483387450) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 109956800512052) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002698) (lf 6051162634893771505672) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293463) (lf 936856486981271620) (lf 3293463) (lf 3293463))) (node (node (lf 1269901) (lf 1117018060974129252) (lf 1269901) (lf 1269901)) (node (lf 106115624272032) (lf 128649974677558) (lf 106115624272032) (lf 106115624272032)) (node (lf 108203214755541699262988326) (lf 6124985642184786214924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3522881))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 864793387331960872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 1026930672914759752) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 7674593214670058078230) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 94567463469188) (lf 11543085067) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449485359) (lf 900814489514475564) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 786522) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204310388959) (lf 7305703377987562766374) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256632912558071889926) (lf 1035937874518523976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 125351037190196) (lf 1531963) (lf 1531963)) (node (lf 139652943691934) (lf 7453178234893030866952) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195173) (lf 7674755366246876266558) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 1026904284635398168) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1144039658134208566) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 8191048000041778364428) (lf 131407143297191) (lf 131407143297191)) (lf 3342667))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 6443073576) (lf 57727112224777) (lf 57727112224777)) (node (lf 50032947060803) (lf 8634103157169387765832) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 7453223280784909303834) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 425995) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 11543412780) (lf 16040583343) (lf 16040583343)) (node (lf 5704933397) (lf 15704342624) (lf 5704933397) (lf 5704933397)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 1677893641) (lf 9328869460) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956091) (lf 17046683700) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 8191291228506517274698) (lf 3260715) (lf 3260715))) (node (node (lf 10625756950164884619280) (lf 900803493995544600) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681115941660810297348) (lf 102260219150394) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 7453340366678639755276) (lf 66527500509225) (lf 66527500509225)) (lf 3277145))) (node (node (node (lf 1368199) (lf 83572212629528) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 786472) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 786508) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 7674593220167616217120) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 1105974) (lf 5436219409) (lf 5436219409)) (node (lf 11879694508) (lf 9150638997438796218412) (lf 11879694508) (lf 11879694508)) (node (lf 1108007568218308758) (lf 9372063010803357253738) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326221) (lf 7674701315354766327856) (lf 3326221) (lf 3326221))) (node (node (lf 828750302635278472) (lf 1106010) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864796144299262110) (lf 109957605818422) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 936849886690279432) (lf 125909316706469) (lf 125909316706469)) (lf 3408183)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 128655343566906) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288167125515646877738) (lf 8781370836397368541204) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3260783) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 6040223784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 8634103152771341254720) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 8781559987581718446100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 352267) (lf 139646432772107) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 94564040228908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1035953265466703956) (lf 14966989007) (lf 14966989007)) (node (lf 1040507) (lf 828759099465662500) (lf 1040507) (lf 1040507))) (node (node (lf 10182836929063844724740) (lf 105562445185088) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 13422362676) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 6051198663690790535176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 1044943977549987910) (lf 3195163) (lf 3195163))) (node (node (lf 1220749) (lf 15436177510) (lf 1220749) (lf 1220749)) (node (lf 1597507) (lf 6443188278) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 7010429357724455305228) (lf 128108608643239) (lf 128108608643239)) (lf 3227973))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 12482723880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 109957605916744) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696787118) (lf 1044936278686892054) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 647185) (lf 9060139060) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 14027440328) (lf 15435874394) (lf 14027440328) (lf 14027440328)) (node (lf 140204243271902) (lf 882806693175001126) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10671562903) (lf 13422911560) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 128649974775860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510223393) (lf 828750301493461000) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 7674737355146901635140) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 8633850929201975492632) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 15704342582) (lf 46734412128323) (lf 46734412128323)) (node (lf 8781695141208057757862) (lf 7453232280287582666764) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 83571943735320) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 125351037141032) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99740291179273090748661770) (lf 128656283091016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 8560036932408750424090) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 139646432870411) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 1053936877918961708) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967005383) (lf 126459138850916) (lf 14967005383) (lf 14967005383)) (node (lf 3383707) (lf 8560226090190170095654) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 125351037141003) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672799) (lf 102261024309302) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331)) (lf 3457325)) (node (node (lf 12953329817) (lf 109961363914776) (lf 12953329817) (lf 12953329817)) (node (lf 125357748953282) (lf 102260621869114) (lf 125357748953282) (lf 125357748953282)) (node (lf 128108608659657) (lf 8191291194421656813580) (lf 128108608659657) (lf 128108608659657)) (lf 3440987))) (node (node (node (lf 22541666164741) (lf 109960223064104) (lf 22541666164741) (lf 22541666164741)) (node (lf 129205167022243) (lf 1144039658134208552) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124497688531386380) (lf 1144039658134208588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800631) (lf 1044936279357980704) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 136348502523958) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 105557411676212) (lf 3691421747) (lf 3691421747)) (node (lf 8120868937) (lf 909804098395127820) (lf 8120868937) (lf 8120868937)) (node (lf 3260687) (lf 7674755358550294872112) (lf 3260687) (lf 3260687))) (node (node (lf 10404224882845061103626) (lf 139646433181707) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019871287591070) (lf 1117002666804314166) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1044961022799544484) (lf 7305793433487435923464) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359035)) (node (node (lf 15235113123) (lf 139648178307096) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 9372062984415078187066) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857656139978) (lf 7453223277486374420500) (lf 130857656139978) (lf 130857656139978)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 139646432870440) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 9371981922920320254016) (lf 4899512329) (lf 4899512329)) (node (lf 13503584176538181550126) (lf 8781695095570539806740) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1400971) (lf 900814488306286603) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1116987273641377836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 15435874388) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 1044936279626416164) (lf 1007725) (lf 1007725))) (node (node (lf 10268876947) (lf 1116998270033264704) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 622644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 7010429355525432049672) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326235) (lf 1071967774337515594) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 1117021359777448042) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 126450683084854) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 7674512144379207122956) (lf 135805324288199) (lf 135805324288199)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 1116998268757737512) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 1117002666804412488) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 958547) (lf 8560172038198548529174) (lf 958547) (lf 958547))) (node (node (lf 385031) (lf 9060384820) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 1053936877918847020) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 16643981402) (lf 1728595) (lf 1728595)) (node (lf 1148553160883421374) (lf 999900283486847014) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143619768341) (lf 6040420363) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816351084699) (lf 1053967664244621364) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 6493992579054663139336) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 8191291225207982391364) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 1053925882802372632) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181701) (lf 17046683702) (lf 42336097181701) (lf 42336097181701)) (node (lf 1908841) (lf 7453250294686092181516) (lf 1908841) (lf 1908841)) (lf 3293521))) (node (node (node (lf 13221666949) (lf 83572212285464) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 139646433132584) (lf 58826892337187) (lf 58826892337187)) (node (lf 128656686538890) (lf 128649974677580) (lf 128656686538890) (lf 128656686538890)) (node (lf 1859763) (lf 1044936278955327514) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 9060384822) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 1053936877919010860) (lf 35737416572945) (lf 35737416572945)) (node (lf 14966907031) (lf 136354743648356) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 855785095679164458) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 1138772) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 1144016568389681206) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930162520101) (lf 7231916385199915925512) (lf 59930162520101) (lf 59930162520101)) (lf 3309873)) (node (node (lf 2885984291) (lf 1026904284635758616) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 1026922976333479994) (lf 125357547602052) (lf 125357547602052)) (node (lf 128108541542600) (lf 828744804740546580) (lf 128108541542600) (lf 128108541542600)) (lf 3162463))) (node (node (node (lf 79791760605864921497911300) (lf 5637472267) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 16643981352) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 16643981388) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 7674728328156437577760) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 102263910137914) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 442420) (lf 3959873587) (lf 3959873587)) (node (lf 6510157849) (lf 101166076616740) (lf 6510157849) (lf 6510157849)) (node (lf 3195157) (lf 882809992917844030) (lf 3195157) (lf 3195157))) (node (node (lf 12550627475) (lf 786443) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 126450682921014) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273482311) (lf 8560181037701221892104) (lf 57731273482311) (lf 57731273482311)) (lf 3522875)) (node (node (lf 29140078370853) (lf 900814488306286632) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 1026926274868248640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 7674593213570546450452) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p33726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4326352835ea18f0a0c177412d80c6051409650c581aa0bba861c5e908b108d606a80cf0469430636e87baa17f094420a86c780c61b1a18dc6cf07dd0c5618d83150dad42f637880c6a1770a0c171421d843a08b2411c83d1046195285cc34f144142de0318241008201ea85ac33106b142ce36e875ca163018c021842100f942be1be82e6a07b14d4259500586f60bc239ec063207a1f9439e822b0026001c802503d80c61b84387903c8f0720643c150ad81aa0bc2855c28305d9404600c80c720221b0a3a8c7e50ea1405e04f90168f2f209c3cb50a983d20a82853c0fb20cd1e9e3c387a6a14b0e1417847358e6a031a851c059053242860f482128de71bcc0634f81818e3e04256509f818e12cc7c0cf810de1427603180dd014a01f484dc6dd0dd1426607c812a84c70cc41314ff180de3fc284bc09704c542561298745106141ee332907a8da31b443a150938716421a848c34f06fd423e0878168a11b212c3bcc83d0ef1422e38587248e9f20643a750898f821e1c37746ed8ea21f943765087857e0bc2366c6cd0f81421629784a109d5420e15f8234a1031a24350882b107a20ea83fc25320fb1d9c3a2c81f0e893fc615f8ff0a0f719bc344507990961f5641e87d4a0ef146427450758e161d32416c82f105941ce37c80c69fbf19ac17c830c8eef0dfc7ef8776a0e30be418546ff8dfe20dc36d506f82b6021a836c49901b541ae252852ea0d306ec1bc50578cd6415a833c06d037e04ea82bc2f920ad419603386f70e76031c30a8230a0c709943a5c0c720221d2a3a4c8350e9141861bd82e6a0bf209c39c505d8e4a1b7641386dca0b70194096503380ca40ca82cc0ef018d415e1858fd3066941564248776a0a719ac1858fe30d111d6e3a5875b05c51b9e41b86e69ecf3fdc17146d78caa1a847b388208d571b5c35550518cca1b5c7f25043812e019c0f1904304ca413e39b904d906e1d2a817c06720851cd637888350dc91b3e3d386cd818e1b3c37d46c18e6a1cf436086cd0db21e94817504b8dea031a363c0c70de21bd436086c70db21e84817d02f00fd41261cc80c707d61bd4823c8270f41411639e87e50f49410e0f1822ca083162c4fbc39d07e127ce4f889f70c1e27ca81fc0f9206940f603d8005025540ee02a8f8c8eb720dc3ad50398142124c06d5037a06e031a81ad035018d1c2e413870aa06f1c2c41386f4a06b1bdc7d3812aa067031c37a86c70e1604ca818c0c70df20b943afc6cd0ebd40be00483ea8e0f20d4383502d84062a3a805c065201540ae09e8086a053019402080e5028a409e03d8ff5818e3fd436c50258596408e0378234a043206438d501f8f3a1c82800d0010e6940760d2812aa037175c10c5019906a1cd238bc8370e2d405e0f482808f3b20d43ce5015818e1bd436387a107d1404e0638717202320dc379500f8d82403639081cea01703e4804c0c70dea1b1c385812ca00f03ec09d470d8e1a206439d5005825601ec801c707200320d436c4fff8e463ff641b86fe9f3302847cc4ffb8d9a1cf2405c84b107a202a10ec73d018e1b3437c4215842a008410e4183813a060a7fcc1e30455060e08181829fef031c3ac8ff5906a1bc27f9c06f05963fc60f38234811b01ac0464fef80de0b2c0f382369fdb008c01b82129ef3015c7bc4feb8cea211e35486d7908e1b5c41cc8390d413d6e04e81828eeb0f8c27543738cde3d6a1b8c37301aa0dc236ac6d50ee93f4e7e987769fd307c40f986629fcf17643464fe58cde3f5a7f1c82b0ec720f43b147e98d4214e43f4883a9fc33e6c01c4fdf8dae1e227eec6770d5507260e483809fb70e041908fd98f121db6424876c8fd320f43f44fd78d2e1aaa3b2c76507021b46368878c9fab211c7e9c8490ec13f461868f9d8d423e743b24fcf85ee089418f4825904a19523e1c82f0f851c4e33d86b88da71b4c38947d390921f4a7e6c7d3109220a27e5c6d10ee20c827e4c6550fae20bc4124fc786860d14182827a9f8b20bc3b24fc3858e09e27e0c2c504f53efe33b8351063d3ef600f803507b13eee1a18347013e07a4163827a9f730d941a14fb789be135c0864fb580d6021a276c3a909d93ece050849b0752118a7d8cc7518fe170463c4faf85c63eb639a88350eb11a4e33f86929f5701c434283fe8003002400280010902102c1f4812d1f531e8c7d3c8190e193e961ff859f8b2a167c3314fa3819a034c01c4fa18cce15ac7cfc6a10fe63e76417883e9f3707ac0f686629f3312742314f978cfe1a327cac4a501b53e4e32b865d09d13e4623f84b09f1f01ac0b380868fbf20d43ef4f8d80d610f40454f8b8cf61a427c4c49709753e1e035808a9f0b01ac21d808a9f070e2c1784f81906a1eda7bfc2c30c7113b6050849b08b9139e276865909cd3dd605083a31ee93df624a807108560e841ff4f7b892a3dca7bcc06b0872022a7bbc06b092a10cc1ff408980d610e40444f75892611727b9c43309753dc6350837f107620f43c54f6f89b205aa7b6c69b08a2180c7b5c50f1ed31a843e98f67909220e27b2c1ef04f13d8e33286890aca20ac3f8c83d0fe10a4614886a10eae207c4204f618d36114428a4f5f8b5e08f27aec6650cde1a5c2dc85bd0b7e18347adc6890d5220a47acc849108d3d5e34e82ff069a0cca11ec1ef058a08f27aac22504a5) (ReplayFast.packedGroup 6 0x8b28b2c22d22c71cfc3d383eca2bb03b48ae5161859e18e28afc4d30231457629b900d8fda40328adc7e50c3945268a4836ea2b31c0c364515780b202ba8aac1e30e92454e134832f06dd454636e807ea29f128c8a6c3a107fd452e32a8760a15f42bc3a65149859e1ada8a3c39907d5451634186b6a28703ec09d5141834a03e482d513f8f1e1a8289ec2cf2277128c06d5139808a029289bc3a1085a0f7289acfa720b544ce7cf8568a26310dc25a512f880212d2896c1651f6944ae1d083dca2531d441325127814a1bb4132510b8e16416a3adc2a903be1d6c13251098d421e3c1c043a5874e0e9433150f9870e43de0da81d8a1b701ec36c870720b5435e185831f21ab1db43b050d382c2430e0298fb4a17f11d43da883aa17b1cec7d38132a15f417c873509d828a4072832c70b0265416682283eaa0af03e4099473581261cd210ec06704391aae34b86aaa0a30ae48324fa580e23e92821c099217d1b3e24386ce8d8301a43605029833e40a281ec0672215098e04b82629fbb03a486d49f7890640f2424c2ad215d211604c90c28a5312442944843856e435a420c48913ed20fe34b9050907b024c84e43738d2e0dca41bc07121f120d603890f6825b067c096482f8902434a413c09321a92096158904290431a7482b481f8d2e3f7203fc06300fd01ee031807a8103018c040407d80c601f2041c063010517be34c85ee8bdb1a642f645eb8d3217aa28bc69b0a2d144e34d85128a1f1a6c28745678cce159a2b4c6670ad105de04a81768457019c11540a9812602a2055c0930155099604b826482f302540bc417b812a05ea1f6c06907d90fae03483ea814b024c05244578132115a1f4c06907d10fc603483f087df01a41f7423180ce08c2116c067045908be033822e82670194099412f80ca04ba098c065026104ae032812a88ab026422a40a78126029a187c66b061d0c36335830c862319ac18844d58cd21352185c66b061509a604b826888b3026422c46898cca1a22353c6970d4d0cce34e83328a2b1a6c28a45118d36144219bc69d066d0cd634e83348d531a5c35446ad8d2e1ab2133c09704cd15ae333856a8ac7199c2b145658cce159240ec06d20b1206e0ae9108903320bc41247ff905e1ffa3b8c82f0ee11d0e41787428fe720bc3f94811907a20823aac83d0ea91b1641386c48f9b209c3e64731904e1cc2380c8270e011fb641a90bc8f5320d44084791906a1ea23c7c7910f1d1dfe3c8877e8ed71e443b547478f221d1a3f5c7ed0fd51f6e3f687da8f8b1fb43e247b58fda1ed2407c81f101d200640f88008f67207c3d947f5903e1fd232ac8490ca9079642481e49013212440447fb90921fea3c3c7871039201e3c388068fcf1e1c3f347d18f0e1f423e0c7870f811e6e3c3879a8fcb1f9440d48058fca2012399c7e50e651f8640c87e08f9f20643e7472790321c9a361c8370d851e5641b87948e5f20dc39746a1908a1a8241dc8430d41208641d86a08e57210435046cb907e1a8232ac8210ca9079639581e480331b2c00c46c98d920062362c6c500311b0e3618018a24b0cc40d382b306b1439e03390e6a03b03e4032901ca22f067488b512380a23ed2841c06f210541c63359070a0df01ac8374fe78cfa3f9a890c67f0d213f0604f8fc09f87027c7e1445d81421172057c09b015d3d7e0378f5e88c30284230423980de08e211bc06f046d08ee037823a8503027c1404279813e09e213dc09f04f509f604f827c9ecb027c7b2427f813e09fa1ffc07107fd04ee036813a811f01ac04750a782b2429a11ec06f0479447e167906ca23b01b4028906ea23701b40d9815d0275401e0d9806d02aa401a88cc151039d445e04a80f502ed44562ac8038a22714cc0e847578ece207c3ab511180da06cc0ad813aa21f0ab4075837d05c143ce03681b302b643ca886c051010f01b404350ed847e0b8a85ac0eb21d94266028902b80d640aa7fcc1a700ce0c5c84c471b812a1c6a3a7c70b0f011c6e0bd82690e9e1c6a3c2c7e50f091ce615b8067034e42d439c8ff8a2170adc0d383311ff20d7c39cc739104e1e02719cebb062e38ca3d7c7870f5d43c602a8fb4a0b3014c878500f8dca1c5641a87148de303ac04c90590a6e403c378510980de06cc09d510783ce44161669022a2070afc17751018366036a87fc03707bd1d2e3a582688113015c044408b80d60154045450d8a1a1b5a37bc0511f1d031e37b80c6810f057c043505988fe416287ec0551f1d43ee014802121f310d404550f7892a036a87ac49701b51cd639a80a8a1e704ec00f906ea1e3055c04350ef85860bc2381c8190e0543b61be81cc8f43025c81946f5818e1bd441387a1219d43ae3ce86d88d9f018c04c86cf21a143a684581d0a1cf0ac47fc47ab906e1eaa872c09f057a036a22fc0a108bd438e03180c70de220d436c807f000e0872870c0c70de21bd441a88270db21e8403e800907d1118e0508462a1bf1edc25950dd80de0afc06d50db883612b286bc1a7012a435a86cc0d905dd1cf618b873ca1af03e418b9032a083031c37a88270f42410286ac03d01511be606386f90fca206c30f50bf81ce121c85f50d188fe018c1ce90d0a1a7018c868c40f07d5432e86580c6a19f018c20783eea19b0b2431b50cb8dea1b7403f46fb8df6031a294c6a50a51)) (q (ReplayFast.packedGroup 6 0x217c47384f511c5054e0a98d1f062e3462483c4f5120d1f1e3b587c6a137026c016801d013a048c0cc4fcb83ae0cb2781c02f0425164e2c986629dc30c9c8904d6d8e561fd42b145ed901e17b24cfc2a101960bc24c8c0cb013e026c17882a092eb121c9064967813e026c151894b803a00bc10c494391f61a224a0c943231e250248fc7790edd24767e5884c922b1dac95a48fb8daa20ca46ac2f91fa1231e28d8510917b00f403e909b104d226e487802d019204ec09288fb11aa226c46a802d019204ec48781250196026c04e834b06de075c0cc810f122e22f4461c8c309e6231a45ec67305fe0c3486a83209137226c0eb838e91370284332869d0136027c44d82a105460b4c0fc894b122a3714781837f0f163dc43b1846d20e222f248bc8e309e6239a48ac91509e6245a44dc8f3123a19cc17f809b013e02741a6891f1dbe371419081c70ede1dc40cc87630f1a043c1bf830d050e226a4a5c94b09e624541a688e29297245c1a688e6923f19cc17f834d1fb523ee04d809d02ba05640cc48d5805a032409d890f0d3a032c050809b11aa071c0eb911b06de44844a588fb12ce247c334834d1b8a3c0c1c0846d227d235601680c9027604f404d809d0332043c0ac81572242252c4ba896711aa1304050809b013e3f7c3b487c509aa0eec1e283c71322463c4cf84511b9235b4770826110794ade06582eea56b20cc34452b3857e4ab2958c05b015d3fae34b86050c1e3faa0fac1f503ee198a957c097055241ca956c1e7046d47561d091d4a557122c1ce858b07e14aa62c583eea54f026424487eca54b0adc0d7904aa547052409852a18a62149a94fc297015d4a7633a86a8a53706d406d529987160bca94bc2bd05dd4a5624a84b6a5270af414a929183d209e2947c1b505820e241b7528180da4a02946c53f0ad14a2e93680db013a0d1a944c46708ca3662943c39d090e104c942d1fb07d14a0e0a48d86a50301c4273520989461ada192d20907dd0c7618e8647064949fe2f4875aa4fb00f423380a68ddb0a1c376527b80ba048a376c0a50dda425a93cc5af046d49de0d280f902ed49d62608f6ca4e7426c052527188fe40228afc04d22bd49be2f4861ca4db027c16380daa4d717e47d9526989a6141237fc41f09a61bfc03e526782120cec7ad526581e603e46c446ff8dfe0462931c1091eb549863059108a0130194804525f80c215c410c525d834a442c38c8176a4b70aa40ef828504c94966247858107d5495e06c823700423e1a1f0c49b07c140de0cf9037026149560dd833d058e0dba929c33d1f8549462f6834b04b60d02927cfc50f19064e0c9838ea49b2d3450d85cb1681492e1128eb4a49314f42b252478ff61fba922c7eb10a1490e2ed8f96a4830b1c1bb43e187520ffa1ebc3d700460f8291fc05b07460f6291ec2f70ed60c2a91dc7c5107548863009220a4730bdc1a88320a46f1cac40785eea46b1dec7e28fdea46709cc1a352318a9a17da917c51b0a2548b62a8854f007148ae34186baa45309cc2fc433790720be482a8336a44f09cc1a0522585f20cda911c1e904f5488604c80970a7e17ba90fc4c10a2941a6163833d20d1487634186bea437019c3d290471ff6412c007822ca433026424587eca42f026c06d5215803e084a909c33106bd484602e8218a41f1b9c3cf520d873a1054905c3eb241343ac03f5207836e43d2420c06510823ea40995205855a0df41ac52038086039c128842100fd48062a985f6a3ff03842358049015147f6021840907d647ee875807c9ba337542c58dd0a3f30b0c24c8634a3ef040c88851f58b02186a8f9c6830d7146560529195039d3e1602b8f84a3e306ac18b812aa24f0ac40f19126a3df038c024846f01511d6e142875aa3db06dc8f450af8562078c1988317215d479e0d991e6a22b156c88a51eb8b4a16ac33151e98586036a8f3c38903b14796891819887570eb41d586628e97025c15983310e954006800822c9ff30c5c7fc870d045538ce7198f02a3c7036425c51e1892a0ffa8efc8190fae143a8eec051015d476e0d981d8a0eb41d413450afa15e09a28ecc2c107120bb28ebc4c10a1d475621683fea3a701b40df80daa3a30e1417651cf807a106c23791cd80fa472e84d80a6a3931f0425951c785060bca8e2c1c10275470e7ec837ea2af0a6c8ab51c18c521ada8dfc15f20ce007c7da51bd8a9a15ca8ddc1bf05820e141b751538562078c04b806720e61d448a951b982be43c28dbc2c305d946d616182eea20301b488051b3856a412a8d8c2c107120bc28d7c1c306dd46b619882b30e2a1d248d5801304d146ae19881a702ed46a61c291a785820bc21b1c36301b5469616091a3838643d28d0c1c32321467e31c8637233b154c2fe519b8a6e12b28ccc39907d1447e0df806d223d465e2be83fea32b1b9c3915161894a45828c9c2ab0b06186a8c8c2cf1f29463e2a685fca31b1c04374518b887212d28b0c6b522c146262b68662a30f00f406e9126a25b014c896518585f20cca8c1c57d0bbd460623780a6a2ff1b648bec707228145ee18587630f160dfa8bcc537039d45de82d91759f4e1b228b9c387036a05740ec517187420f628b6c7ed0df61b643d3916ca2df1094041516d80fe00241f4516b9042045a8b4c533039e422e845905aa2cf0aac2c18faf9f5e) (ReplayFast.packedGroup 6 0xe64964879f208e1e543dd83cb09ea12b2989c09501f206948085311a08e0fa2987c057087602322b1c6070ac538ce338853d1c661a22986c2f70dad4b162c592c4a573077495c5309833e4c22985c0ed20114c260759008844f011404980f3033e4be406f86e90dca1c2c36287ed044e04aa983c19f260b03cc82d5303835a416a980d301083610847a453019e6e109c79c52ff8dce029297ec2411d314bee04b81e30d854be606f80a6a5ef011408c500f809a403a97ac46b014d24ae02280df12554bce038806f0d0a16e28a5c40d22954bc634284eea5df0a3405446cd8d9a12c2976c76b06214bae330865b09dd3f8e3448fe306194ba6073824505561fb480486d9000a01ea973c1e304394b96440856aa05f0ac481752e3a0be08b295cc23f2571483e33d868ca3fb051c0cf81d09ad735ac4be518d8f46411c7d3904b001a416a8bdc7670e8a09528a5c4071af140de29f86010ac9402e2a585748397072c10e4d658cba195c2754d559aca3552785c54b0af13abe29e85629d1f0adc39e4ddd8ae248426b5c85d09fa26822ddc763062116de2dd86570b6d348e2048f0e931319bc3534983862e0adc81b4979873a11524b7c1a5201525663b1830a92a3080c838492f841218242b5492b814e463408c492791ca35aa474c017000e482a347c67b0d1d2396207841b1e15233636c879d07d1232e90780a690e70bdc8bd485d90ba2574253807100d600ac00d8873088e110445bc5db07bd22161cc91fc90e33a3c1258eae90bb21744ae867f00e201b4275887110e724cc278897c90e319fc448868d10e221cc2ec88ef110a264a439c07100de01ac43985db1aa63b3c2098932910b19e425f8669119a26244b782f7040614f434d914b061521c645b88cb10e22214278895890e3175443848cb8afa089444284f111bd22de4658871803600a410c80d105e222dc120824510e23a6a465c5d50bb624ba45bc0d105e201ac00d8029043222dc6a2887190e223bc1128992916f01ac11f8d6310e222dc10188e9044a260a45bc8b7044a232a43ec881061521b606980cf0a5d2176890832710ba21b2439c0d325c521b6013801b024621cc037806d00d621b4691814f1bb921b6037806b0292050c68c485d8cfe1a34890832710ba176443e886390da219c278886290fb21f427c84f5125521f64a884ff124d217642e887d110a13d44ac822511bd2216472822512f121f644284f510f94b8e2ed84ba90e3034c2ec84ba90bb215c438885ca5c3051c69250bda17a08c296fcd27027e348296ec351103e4b6e1bf92d98f1e214a6b2c23f1ac94b5e0a2814b1bc121c61128870a5ab034417852d3848a090474b492f91b6089449752d1802e0fc2967cfb5259b008481152cb8dbe1e8c20783e9001201f2902c1a124094ae6155821c8d831b041164fdb834a069c7ed500f81c606a42859181201e4ae2964c399080a0fa2963c1dd258b0ae41165151a2a21eea961c05101194b063cb87ac9f473e8c1ff52bf89460ffa95ec5530bfd4aee1d1845ca57303d40bc52b59fd2408a906c50b02f543260d782bb21911bb615486eca0af069482b519d80ca06b4839513f89960ec4331509b856208c283fc1ab02651d4e13287530f0e186a800c49f0be20ec42314f098e56203c2f547d9901e1f6276fc06f046e00bc06d4e3390561fc42b14df78d021ada6fac60b08e9376e029808c93571944187499d8782263629f8562930306d493647b38a9a09b42fc447b8e561ecc23d495f8a36143a1eac3d307aa00e2468c35107012166050809f233918de31b890f11a22162432c66b10c9254e6a58eb708123ae24a7c7f90e8e094a468c8f3112a265c112809b013e0a8415188d105a607e483f907092833aa475d85e91d8524f61128ec08c6f054c2df8637127a1a3c44a89970b8a269249ec637112a265c2e2867f134918de48781531136032c064893d0cfa1a041bc80cb005e408c06680a1013e26944798895135638cc2e58355131a3b7c8c7899d0c6e17a4784493d8b7e032c017902302a61a3c4d288950b9e172c49b898d122f152c483c3f90b71240e36588e79f8a0c2a471d00100fd216642c890e90b719e42a086d690b3216442d89a491870ac43f648b1873a4042454c02f2045216e0a9912090b32604458891710b213cc42d485985fe199434e809b013a075c0cc810f11860c343b586a10c162162453c60d0d51054e0a988a5934a257c2798980910f026c04f82a091071594440c7f50ecd21be17b830c889f1f94839444d889a113c808486b8cca0d541b94869912a172c4c648659f3a41c2430c82b0ec641c242fc53f0ac9216e434850112a52166050809f0c0a18244a041539136032c01783272046217c468832721360e1c1c581528da711442f54153a136071c04d802d003a027c01781230542084c0a98883129e21ac453811303fe376c6f883171be9054e0a98861120e240a0a9c2f7003a3ed442c876910ca1b4c437888712a622a408981ff11c6054a42ccfdf06162204089885903fe216a440c88103fe2292432c69b0cd61dac4738865022624f46fb88a490cb1dac34d886510b637de30586a09a3f114428748e78ed21f1400e8fb50142026c473885910d2219442d84c103fe13546fb846b1b19239e3b486d302a613d444088a503fe238e0a48dda90bf))) (q (q (ReplayFast.packedGroup 6 0x3ee4a284cbb8d361a6465d4b998d361a645cc5453857a09ea7e3c3651f8e0d1416486b8a8a30d9435d544f90721f4c7b0544d8746118aa25c4510bdd510ea2186030c0a2b0281fc065207d31f663e86030c0a2b0a63ecaef0c1631f2a24d4430c0631a296dd2db0d51298618581ff14c150b60ff830a997b15442a58fa2901f108c23a45ef8d3220e43e9872b101e146c917895f02e6193c32285ef0d56096ca164bb98d2e1a6c65e4a7d977229f4a23c1ff27d951169b58bb6a88731ec3058aeca8830e8c23049599ec620ac32889588c8f191c43e543f8c0e20eaa1ec209247950ee4409248a8731824a1a4a038412080c50154378a365022a1ac20927c550ce104943184062832a17c34706860b1c13d542d86960d12a15c423083a104479b54298cbe0d02a13c20127a950960ff8a68a7c719ac91e529d86a23dc2565c66b192e500c565480b8c1e4f8c405929ca81f3f149f6538fa71e09ea500cac914021804a0754238cd62042a10c66b1716500c54a541f86a221caa0ed1170701506e9f1880b28115066304881093fb082410189fca82f0ebc272422780ce089aa0acf9f1319504e3f287a498630f141e08c30a71f15449c754078ed6501aa08c6691ed1503e29f82030ac9503603083dca81705cc12d8346a813183c33a86a6a80f191c18554058f3e4b22a01c20927a9500617a8346920719ac48153ff83fe295a9fec02121054fee34c93eaa7f307fc52d53f785ee19e432a4afd8ce22bf29fac88106214fce33d86b6a7e319e433385c1210115a643e8568a7af19c49eb53e78d322ae4565860327cd4fbe10493ed85ee0c2a946c4d325194fae1e286030cd220ec365937d0f6a1fcc23c828926794fa63258310a5db4bb43504dbd844a36f29f3c72b101e4f8a9f2c20906214f7630093dca7c7150430785eaa47b48f435053e18ed60c3a639cc730c12181c55f4c7395c6182c63953df84124cf29eec6050c062af29edc2d305394f660fc830a9f73196c7dc53d78b821a22325c7690ed61f14350864b09a94e7e301939ea6b74d6c35d48d5898223529eac6990a7e18049e9cf9f0ac93c2634c853f0c023c229e8c6850cc54f3e06b8376a79b19147eb53cb8d06198a9e4c6650cce2d0a49ccd6b12714f1e332866b11a54f1616381bb06e94f0e01a802302454f060198f5aa77f0bdc18753bd82260c329ddc4cb00714ebe33b83510d514d8e0e980da9fa71a142de48d58d3215043388823275d1fde7e991848c7f1a7433588d48c7b13543e287f68a2b4d8c31e863f0bde1f6428a5363907248dc3e99362a7733da490f53b78d0216f20fbc1f703d215d29c6d38d10994ed627984f718954ece27984f718994ec67ea86a8a7131a5c9c453af90561a229d6c64f246d48ee91d84d4a75705cc1a5881927530bd41a153a78cfe13929d2c76106154e8e3078c54a743183c64f539f8a8248da9cec4c112bd3f36260895f0cde3f329cdc039060e13343315399899a04321c1c86f249e0e0a9cbcfc50fad4e5601182189f9b3f34344539380520344140539185ee216a9c7c1e90af14e36416907aa71719943348b2aa7132044415907aa46f1a6491b4821869e208245ccd6b1171314e27884f318a54e1e33f8662a70b0af417853838cce4df29c0c1ef058a0a029bfc67b0d754df634c860126f90cde34e8336a6fb14fc91b4b018cde19cc580537b89e213cc58c4b4b8d2e1a645a5519581be46528b4c1a322d11d2e0d3874aa69f01349a75329893e4ca2719c5c11c654b2e07492ca8ddb0384376493d8b8a24f29bcc0ef05cd4a9603392a4a233039488c52a189064a829bbc1c324cd21060d68840a4270acc90951f5891e47d27fcc2b71ff1459e12391668d9f03a4367533d8c024cf299bc4a7266d464604d9190a5ef03d497b52ef808e4bba97dc06725f54dd615f92cea29710548a5520d835248324cec60113394aa624792a8a303038c8c0537385824a6a92ec0f924b9473e07191ce84c70acc13149f781da27da424c0eb1091211624588448a5306bc294483d807a20f21b9c66506e54dc60f8823888ab11fc22a531f837a4c7a97cc04525f14dbe1618f82a51b1804946536d859a49e29b5c351103d209e06e8826a6d306f499153178b2e4c5a9b3c0511f0d3d961628f64a6cb162c36053638c9e14529b0c661068d489604a809724494d7e252935d8592036a9adc65b06814d662ea868ca6af079c811535586ca1ae29a9c5c3040218249245351857e08ea9a7c4d302394d36019801f04314386870800300224a129a5c1e704714d2622e918ea68f15342ba5345828a3a3a9a1d00300f94d061cc83eca21f0a1488748e9893e0b242fa86348d8323a4360533f894a070c35a852ea137078c84d533d878a4a3299dd33b19ba181c63d533b8c06180463a533993de27641e289e4a66f103c9805335868e0a547dd5325807a4c928c8c06b23214cce3868130a66301447c6532f83ba0adc115532d83d2085a22ac39b08ca1152995c59b257d4ca62fa8462a64f10f40464fc183de3f02992c0dd24e601ea991c10b1eb54bf60dd833d030521c6438824525f94c8602784190ac20f3298fc49d0a5d4c760819066a6371a142d94633837e0dda318c63101b218ca98cc27305394c5e32b865d1fd20afc11b509f855a03bc84f5315882e11bc02480e30902) (ReplayFast.packedGroup 6 0x176c327cc3309e23182309d4430cd62ee4408884b0c26193c335892909e2311ca258c5a925332a4a258c888c9f328c2788c568c2731ec6408c69286e31e228ec4ab1879131e2288f610a26193c28c85eb0c1a4fca0e5c1cb02ee0b7490785db0baa510c33584c70d321a843b5851d17362b6417b892c8a3b147460384f117f5147633586990d421dac28e86130bde2b3c2788ab68c27327c2788c548bdf114433586991072202441d87db0d421dac2a0939f0bd618349f987130a320d2c2878f710ca60a14185451d95822e0ca238a52898f131c34d8cb8898f510c33582fd8d421dac5768a7b288e2eda0e5c4c705ba0bf42f7857d0a96072c3358bb9288620ec3ed86a10ed632a452a81730a39072e5dc94430c2619ac408884b0f161dbc5cd8ad912e2303417b81cb27c5184e335944310761f6c408884b12c205cc49445ef85fa2ee416e85ef19523304a2184c119d219ac30982f7177d184e42d8bbe8bdf19ac5dc94431022212c2f78cb70c1e30349d78b9a8bdf17bc28d8451281230049b58b7e83974ebc9b58fbf11a207fc0fe86130c2214840e549618bde231c28d845117fa4dac5bc49298cd61a843b5851d98da15d417a93d8898f05dca2182fd0d3217542ed82dd0cd60cbc350876b098e0bd44b080950a3a2bcca168a808a3b1a6433594431022212c28e866b0d321a843b58fd114c22b0454e8ad9115a19dc260892894c30c2c335892d03fe130428d8f6d14a5258634c866b288620ec3ed896114aa32a24b0c66b0d3220ec3ed86a10ed6204442585d50a3a2584463892da85a299a28ed3a1180e4ebc5c844c7898e05cc28e44c78d32510c41d87db098e24b452acc8128d63302496c92d15a5131e34c883b0fb62954263896094ab24b49f38ab908a22b1a4b2c34724820d0a4b0c8c715b1131e34c8839101220ec3ed84c7118e32da496cca90d3220e440484c7193d0bf6a2182dd0cd62ee44088ced10960bf45db936b18410bf628d8cb885bb2aec3358ccf0d321a843b58ae117460bdc17e42d785ba0b5c06349078cfe4d6247cc81110961a9a47ac3651f8d206634b869919dd203e408884b0d5914761a38343058e4e3a23cc831100216320bbc177169a05dc1e3cb3909e62ca21dbc54b0a8d0bf618581ff14dd081e342890682ef203c1038177197d097e882931a82ef32ec63e866b10761ed43ed8ca70982097c1db84791ec211447b681730a3214c423a847709a6206417e8177153d0bf617b8fd082ef0f1c228866b18fa32ec3658fc502ee2ecc17e939f05120c3a23cc66b18fa1b2c7e28ac3170a0bdca168a54876f32ec653825f098219ac63e883b0fb631c458c8f6d02e6146440c8ba484bf31f4335847882ef130465d8c7d10761f6c1978b8511ea23e47b083b708a23db40b985190a3a20640bb8bb30e324e7c12f86c488f31b2c7e28a7d15dd081e103944908f213cc64448a183d2514a23cc66b195a2b543658fc5172e0bdc5304207901e11e427982068a93152c2bb4207999e2aec260869b0cd620ec41c87db101231bc2288f6d1ec214640b98b2b0a922284103881915b9152632186730ce217ac5cf860d0bae151e1fc931a840f19ac34d883b0fb613047b0809502e63db428c84510d963f1441c876d065e13ec92e88a1125a0bdc36b830b1fa20c8c2a4820700ce151a496c819173d22862a0939f0caa096ca0048199656175c1fc86850b7213947e0936089930bdc19044c79fd6183c2a0925088f31a6c7b48c9318c2206422885010cd61a6c3658fc5065e11e445188a1152a0bdc33993ed1fa2012c494864f098e132491b811903be4562494c66b0d361b2c7e293ed00960bdc41d87db261a15242a344798cd61a6c365882d1f8a20ec3ed87b517220bdc339830b0d1207e423c85bf076615ea40ccf690cd62b345c782f70d963f149fc830a8a8f1a6c7b688191ec206a42a380f528d9203e588832f101e24a427994689253334c656866b15761a843b5883b0fb613dc9da9465185a31045588929125a114417b86730982487c7e8830b1eda1b5c07a811503fa06a42a3946c901f203c7b48c870cd620ec3da8b891726322c61f8ca512c22b444b28c6305ee12ac2288df508ee0efc1da84ff190719ac350876b1fa20c2c0fe82890a2a03d48ac92f6971313f461e447988a211d423c853105124eb4287480f9ed2321c3358c5d192a2e2461b8c83192219cc228883b10221ed4415880f0d1151b60bb90210d913da67b4860b0c062b327b4cc5f0c0a2ae2407c41d101d33467b48cb18982144258ccc71163232c47b08cd0a8d713047b0538fa71e09ec7ddc021006e0f62656c69b0d3232b2636cb2b1f7615d25dcc6991771231e26088c6957731b43018605157531b6636860b15bd333627984f709f6274a643c69b0d32321a5d2ccbb0cd62e946668b1927223342a34c4f118b1519e1828340a6f72e942788b7696770bdc339831e9657197c2a8942e96470b6c1bf4b199962130464a4b1196222c6459d84f116552c46588937b09fa2c3a588cb1109ee2c8aa32cb8909ee2dba012c09d004a5162a31d45506815186337945f8ce619c45da545d88be516e24e849f27e551661a18345013e5152a2bc09d013e0d1273ed4571e6214dc73e54578a6614c473d5455860a0c1c01c4fc7868a0d0c04f865b1f8d3f463358fd09f73)) (q (ReplayFast.packedGroup 6 0x5dc2798b251716199464c8699159218143658fc527fe4fb217ec7f302ee0bf466f47f3925226dc4df8cad0cce1fcc56f8a8d15aa180429f84c1153219cc98647f38c1226fc4948cad0fe62cdca1a8ba08fe7182433386cb1f8a1fcc59c8209251a4f924e8d0890959271607784ae937f24a427989b69377197c98d49b78cce0bf465d89b715222bbc30086cb1f8a26ec54f49b785fa32ec33386090d963f144db49bba8624fb24dbcb4d27de2ef24d9c52b0d6d24a60bb89b3159e321c49489b715f22e3ca1085cb144926de33386cb1f8a4fbc59449b58a0227924d9c2fd194d26362e085cb14d524a6304860115991f1e3e384d491cf0bdc3658fc5285a29a217ec2fd02ee331c17e8ccf05fa2b8433386990c021cac3fa8c931252239c6374929965a4f7c63248e78d3226da17ec2fd02ee24a47708c9b09ea27ba17ec92905fa05dc5dc898d137e239c63986671dc21b2c7e289b509ea26ca4dacb8f27de2b32473c53f0c02199c77088390d961f4c473851b136a130427a88c702e627444e349b58cce18043658fc517224fbc56748e79f8a26ec4738209152e26d44e1c2f72779239e7e288e706220bdc08989c293772b1c4dd8b86937f24a477089c5137e13d459349c58a7e18044c682fd1772199c41c87d3138a146c59484c1118e05cc57f89d19022212c33b881f0dae0d2c9d449c5951627141008a16938b199c9ea89bd8b7e3e5a4ddc209281d24a617e817717722ac449489bb196a338428d8c75137a2cfc335881110964dac5d549bda89619ac5a049bb982e306c5ff8c0b289619ac583492982ee2ac417e8bb90cce24a44dd898d137a512c3338bb91022212c28d9444937b146c333881110964dac5c1498d85fa05dc558898c937705dc17e89290cce2ac46128c0328963082494cad919720bf40bb8ab118d2199c5dc872b0fea2ccc104933d125126de22893ea933b1914288498d8cce2ee457986a10ed62d3c10493ed177d25569b5892f9faa4fb247ac699282921f6104885f90fa217a2f6c72b0a7e17b23e5c69b0d3232e23dac2250b1915a638984a526fd131e0108033024511de29583f509cd11d690f83bf8fb217aa1dac07122750bf633d817705fa0ed447a836528a205cc38985190c1a3b841df89d5187613fc4f143bf95620efc23a847709e213fc4ef44778cd61a646178c43098e20e223acb2509e22c4a1dfc6670d320efc23b89bd0ad212ac1de8475158e50f45c3447588a2131c3d884748ad3199c5bc943d157111de3338c351852114478443bf89e2199c34c83bf08ee0f142b489d1155e044c10493e88ad311449fd8a0088ef334461543bf89ea26ea1dac177156215a41da8b3f15c62eac1df869b19650efe33586cb1f8a4fb40ff8a70876b15a44ce82fd02ee1a643e58ab1164a24bc642866b0d3212ac27f883b0f6a20e422884c708ea11dc04a83bf076a1a64564895517160bdc641492f8cd62ac455a47cb95622c4c5598b710cd629122f7d20f061616fc4414569933a0bf40bb8ab10bde1f2c4c68b31125e19243268c67077a2b5c1048568925f199c497498d8cce1a6c593892f8d963f143f9898d077a2b3455d892e936726dc9f789c4931b2afc9f78b808f97199c556869b188917be4ce8177156217bc3e583bd0d32199c36587f3131917be0bb82fd133a30d434c8667156217bc3e584ab077a114485f47cb8d32199c3658fc516362de49f78ab88bdf2a9434c866715621a1c197883910221b2c3c58fc5154e11442f784c726fa0bd40b9825b068a0d2c58789b3027a141c3e58717283a3f424d9c6670d3220443c5920f0b7e500c7e88381029a26ca552cbf9160a1a643338ab110761b2c3da8fc5154a12ac1de8abd88a211d2552caa527de2d824cec2fd02ee267455e84f1189d2af64ce86690d3213c45588b1315662dc4522c6cb1f8a4fb40ff8a44956b2df455e8ad30d9526761eb86691562267461884f1156a2c545568209042a34024cecac30d3219a436587f315762672561c6990cd21b2c7e287f3154e0f144c6c98d157716fc9074aad96e62ad4a1e8b14954f2ab45b593ef1619280627a89b293ab13c427a89d48bdf199c228869b10724df4a0584c685fb19ec17e88f506ca514438984a51f2e176431a82c303120e4217ec177241e16fc2ec82fd197217bc5908ac7157632122f7c66915621a642f78add196a1a6456145ef965e2a2ca138a1685fb483c2df82fd19461a6c5588aa7165219ac5658add0d9617bc3f98a0085fb1a6c558866915a20bf45a44ad1898219a434d920f0b7e2ac45688add15da20447b6878b0a324dfc1a5853307012bb63348aed16ca4e4460a4aed8cd2500c5554add95622b04a0186cb16fa2b4e5288fc5288d2b4634d8b1f16822b0e33483c528292a9e6028b05154e2aee333940295634f746394a958cce4f52263c7d31012131a53ed08509d1298616692b48397176c9074177839605dc5308b38937b26f427f8b0e94c32ca42789243162d295616491f292c3132c9e549339ad624ca494c92918c124b624e845e8c273ff43cf451d8fa614420e5c17703963e5a16ec3270d29072e0bb81cb05ba176c25e94430baa19ac309867b11ea0d94a28817d02fe1c4c77085190a5604ec31a82c3059a0e440e3892d12c212ac28e84f513ad25863f48cf91732342c18b8d06925b) (ReplayFast.packedGroup 6 0x161c2c18f46a67b008c7c353219b32363c6cd930d891e07741cc840518812d0e202839903c6123c6204a1d95364c3453f4a0d94ea28741048a0c95f707fc1008b4295374c8499e8a72950b2a1457d81ff15352a16101820115094cf62e08a78a64317142e58cd6a61b337c2e18ce68b9b173466f48a99152036a920c04124814c1e1288082a5df010403e52e182a24b82974c24518754b9601e80a4a597153496552d39f364842965cb6d21e909e60fa8278a51b127495d50b383de167411b42e1a1660b82845c19f211647f2942c5970cc5494618b8130a483092c03d5239807a01f291bc0d7096d4856249944c866b0bfc19a4da9812e02546d44ff7855e3fdc64a50af9b2e361c6c48d8f215e3642563c037006a2b1a874c19f21d204aa909c13f1b29473615482e68ddf1e6c37751a380aa15cc10c517981da45e28cdc54b0baa15d266cc1ef058a408a64bccc3192e13cc66c519188663e1a8c6c583258e1cfc40385d0a303486c1f591758022005c10e51598816466a8aac6050c3544ee1d18f98a273504c30d50ff86464384032917492b30b3411d464792b2190c323495992b21a2210dc06121fe086a885c47f095d438618f83230356416a866c49d08b9432e330865b09d1213e400884ea17f133427550b98cca4e22846c061166d17b633385ec9e2f162c2c18f16a10b29ec3018a52923b19dc48e881ea0f309d41358176a0b3018c86550359fd208e27f5c5a323a93f8623293209fb706b49824fd5891a4b227e8c481259104763848ffd02393f3603591a29f8f027c16280da9f3f121c1ce83e89ed303d40ce81789ecb107c23591cc9ec314cc0d191188dff00fc37f4f09835a04ca73ac399080a37d626983ca9abb17d48664d418a9a17e2685c0e700fd341e36f807c9a03154c9144cf9889617da677c2f9066933b617f831e998b10247a04cbb9f3e158a469c8d309e622fa659c2ff069a0c7a652d22904e650a264cc4812595325615793789923069c9094c8b827e4c1a642c1c32321320e07092ee98fb037c89c4b778d2e2dda63dc66b279131ce335930c90b71a6442d444d81321132636c69b0a19319e0a1910a9307019c4c14c5d80ca40d2627c19d1fb531161589154988701948c64c418b1641649624c3f8836010c03e4c3b8e761b7c03d8007045930d60a292cb081e3e9c0968015000a4a12618c09512dd305e02a8fe09817199ca0c4c0585d6036a601c67b0d6e0b3c9bf4c018d0218bc35c4bff80be0f625fec36906ce036a5fccceb0c0631fa5f8c51b103d2f0e14a838506892ee614a83909767015c0464ba58bf23d942de4ba196da0bba5ccc2f9069e1d925cbc6590cb60432012c0c901960ddc0124b938e2e1b6a5c7c5ad0cc52bbe26084d4959b2bbc5664b898aa2083c2ba4b8788a24e7a5c2c03902fe51625c0c34f276241c25bfc50118b92c4e0ff8b1296f30a141bf4b778d3a1a645f84b7384b646125b8c09d013e0d1a5b7d3c104f12cde0508b3685db03641764b6d857a0b0c2fc4ad38a9a15d45698b6b80c215ca5b1c2db04b12d86024918096bf06e4081813a96ab06ec7ad4b3f8066485259bc3a300712cc682d800d0fd92cbe1638280965b17a41324b2b875e1172593c06d020e4eea522c54d14892bbea3284fd15dd1d963b2830a964b19ac9c5486d90da4a02590c2cf0c752c6625083fe962b19dc91c4b139646493c8384b05866226b2577cb6d16de13cc5bb4a41807e01f251cc0f3145f067c8044a2d945a28e41a68a40944728bc85c8a2295932b246a092d31d192bb60ff825295c7047c0b64adf8386139a46ac66511a92b4e2a685fd214215d2564cad31591291652285f8945f0d441aa8a2e90ef35ac43b4add859a08da56ccad9139e140461b4ad989f613cc4e94ad780ce4ba256acf050a6e39d2569c24b047e352a568cd711dd6091476043378cd60cda566d37b17252b2e1a7833295933ab49698d5c958f0c241d24ac380d2438255fcbc306aa2d8a55dc34f0666423435641018ee2213207fc0ff0202198a55cc0d703b12ad65388ead04923572559d071069e1fda430c86120f524be49793ae955f08947df4a458a9a29142b98aad8bfa2a9e1d18a97893e1172522ca970a9a17f424f860d14892a963318a9f820a13aa522c54d0bfa112c015845d006a0ebc5224a99a72e41c2535c1e30e95291610785bf0612198c336867f03f2291454c8bbd14d64fb254cc68910561d8c83893ed16ae2d545af8fcd16a52a5e877829c90e70d344394a71848e09446a54a6b8ec21dac7ac88330d122ef467893af184529165a68b03169e21ac57f4a25965213c458b4363a0fa3d52015c54d04e617e42fe849f08ba0ebc01584ed06c6028451290ef054128960c78347068a196c8d084e493134e344c4436384e615342fe85f9093e289432d8661014213b422e802b148a0d841a2931f09c90d861b08362948b18ac1b280db02fa0d12512c0a1068e0d040be836101b600ac22e4a178b96282a500c6850b69278e972830a93ab13ac8e284e4937f0a3499246ed80921bb24dbc5c90b962922494c2c106ed1f662798c9a8bd71a5ca1a45138bd61f6428948e78d32513a323c6470ac9231e2e58a808fe70fe421f42fd8a36231c83c881e82ef1fcc0bb892905fa2cd45ce8177198a1a643328adb0c0a239a494c2fd0fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x47d66c384df1b4145568d08d9691c7000c00788e2a13f026423f90e28e7b361c941873c901312044048815208e0fac1cc928d1b31202624e80a100de066c15784810c3e1a8c98f8d89034e365c16580da900b01d46ca42e5855e03bc2408069081a4bec4028c9504a2091c1268d0d1b2a363c6c690fd1fe6362c6cb81a105ca49641cb8011073a1bec84f8d9d0f0e14d48fa8da10bca3e62172d2fb100a32541268d8d04a234346ca90fd1b16091c6c78ff31b2e068407782af05ca0a0c24080690f4a411c3f2904b23ea025c2f28fc11b2120164028251048e09346868d951b1e363487e8ff31b160df46cb4805a5f6160420682af01de12040348cf319ea0b8c97e83eb0f4a411c40287e50f7617442e991f50c3e45542598c0b1072212c404922120960d4c2908fe4a5fb0abc07792fb05c61604206848100d200441f787a5208e20143f287bb2096174c30f915509660d4c290883ea5f7160420684810eba47ee82383ee910b06fc442813b003e102c20984111b3e34349938da2910b36540af84d98826343203ac0751b16446c0ae81031b12069c87c8d9680eb06740d181a11b1236846cb84d909c201d495a8d8e80eb137c97e8d911b362d7c0af8d0d082604f404e806d00ea46846d2407580ea4aa400491fa80eb123c2c581e3012e0ae4036806718820fac12282410f3e411c3d38d931b1a1b8c03a904b287a04f40ae888500fa362c6cc803b033a068c0d08d891b42365c04e810309c213647cd9377074a00e203ac0e500ea362c97d80f1223550f65af8d89033a069c6c591e71b2d355e6ab8da3048636348dc8d949aaf50dc21a8d571b3550de646808e9aaf3e146cc80970572019c2c5848f073243cc6c58d95237e057c6cb808f080210f41f58d571b3d48d60118f8c99df0aec24283ff09be15f46d086a5035e333630f92a10fc2205a646c15f1b29306e0ad808e97c3162c1cc848f07e1082e0ef82850416425c2ccd23519dd164e2cc8592976b10b49954ad99646493ca1649dd8d322f82281cad9199a140c27e89dc958b18243038ac48a0313ec2808c8c96cf2d9c5f6834d17692fa65d78c1b069a2fa25e2cb5916ca0d545e24b5986a20d3c5ac4b5b96ce0d441a78b5a9c47135c26e8fe89a6f34dc0a48e22a86b138c3314be18d361a745f05431a5123842a13d4271c2a11ac6cf542788de11946ce5425866209a28a8c0e922a24222a10c39924b150763858c8aa833120429b840b0965505601183fea827067c098530180c20f7a45ec0dd11794af623290890bd249be3dc87ab08ad4226232910a9af70ae412490e29a9303a421284b3218201f26a3d089095d34fe24890289a270ad49374c09a012310c00a83e895a30d1c0dd8340956b2ad45684bdd869e0d445ab49a59a8e352468989a51a8e35246898d3e939f134c20289ce94772e545ee834d1811284e50989fd147535266a3824d049e090c6a449a5848e34ea149c60b052524de20784031af5239e02b8f86912b180c4734869934a21a449b85bf112a152c065802f20460fe406680cb0142027c2dc85b70d02467a5e1c09d1786054a44ac9a5112a17144cb4937926e26942e7889491a323449b543bf88a2180c1df850e9d17028404f92bc937b16fc20a9300934b26f44d24d13849209441278e8a9163121c4584d11a08e3e7a687cd112826343c1428d12a8270a1c1448d3ea81f36342b08d98a81715f41f85403a08e0faa6abc7a726b134f61ce848707e134466888d3d051a355a2d9c6810aa616ca8bdd17b061d500601b803506114ec62a593b0a7270a8c152939321c94e462e59390a7ff027c050918ea62f08f498b85f8a7f70fd427553f981e604ba9f5c4df08814fa6339891527d92cd650c8b3504022a3256dc58f27ca0c72501ca03284a2b6a9f3c65106154f9636a8802a7bf1e743e453dda1d63e7a9d6c60927594f6e1f184e4a7b31b9c97c53d58f3a1e4a465c0e31f3e119c4654cc983564c1264ec53d1ad9323e0748c3e91eb180447a4c53993a314c6644c4989ee323a61ccc4918a630e2647c4fd19192786647850113c127ae27984fb13d54f2627984fb13d93fde64d85c1193d39d60268e749fa703bc7fb45138c06114428945e394023f4c1fc85e2a783154c2fc4861840621823dac6790f6941f683e8aec8b1b0bdc33c8225285a16343fd8760a77b154c31185f8a7770d347ab837f04b64f6a9dac44b24014ec666c85bc875f0ebc23153ad8412191a9d4c5e508a2118479d539f84de0d1a2d9c6230b654ad616592b4a72f00dc81153918406191a8f6c4a523d93ace341852d0d7523ee1aa86730b8a33b447d907a9d27129424e92009aab1a0431185b499db08946764d479d2635546a34e939d2609141208e9c9d273a4c1258eb2a71f039c07580ef1a714e36073825123994e2e07480e51ce54df60f3921085c3490412582e0a5830e6c22b92c107994dee1aa82ff06654de63ae82e2983f027c164906c978f0adc1174b67983e2f1c1aa8b66a6cb123c9b2536181ba01fa9acc1a101da1bea96cc6310c6a129435d4f4585920a02769c679044a32ca3bbcf57069a1dda4cec99d1d3e3bac11f8ec0933b267412682431d59267674b82471d191a9e28d8f590fa626743534ed197fa1aea468d2d911a13b367668ed11e8a162c7a84ecda6b23b342c08ed2a6b3) (ReplayFast.packedGroup 6 0xfe46778d8700ca06ac8768d8f058a16a46c892af0fca526e30d85e924d63672876c1ab00ca0c5c85e904b2066417c0098230a17b003400790bc9f5b03bc15382cb058e363c6c8932726ee36348178fad21d933be1fd8cee863715f420083f91b3601a418d54999b4a123c2458d9b1b3a4f047d949ff853e0a1412589fea7030aa491ac28505c547de09e81450276361a293cd8b02d214dc26f8da10906068c29350fb835a06a40d18d871b12362c8fb8c41a1f63432397c72f1b1e0aac19e81c3058e0de435a8da51eb6060c0c480f11b0e362c2768d9d0132122c0a393088e5f0cf40f7938126da08f42769200896b1794140420b8572310425a8d9b092a082ca4c857d0b063ddc91a8da2841701ac39b873b209a1cbc7d3813120b60c5c00280f924ca365c04e808b037649b46c680db1b220b041058d92a9334b1ca4bc08b1b19525600a801720b61c3411644b598820ae42c594932556367424984b4a9271e8c3d28fa71ff6416c009822c9883100421984391b3636641cc848f17c231043d18013226949460358d87033e522c7bc8d99292210f42198da31b36139c1238be11b261e8c8d29250a9233de46cc8f8701163e046c68d9b047e2f846ca8d930f4646a4928cfa724a2365a7c0c0551b1a08fc6c994371b0e365404781671b16067c09e82431b460774011932b1b4a0ae47c08d9f235247846cb857d062e4ccc1184f819f02523e2768d9c96631eec3db870b16613e0623f809901da10d47c2808f1f0e3664944802326563694a468d8f00ce0ae46ca815f1b0e14dc20b819f1f01523621a85a324ae0ffaa45c01d014221a46ce8da31f0e10f46cf84351a22366aa44c06b01b5521e04b82b3209552160ae8d94a9070aac1588d9321ca3642688c40b01da34443dd9418a1670a9c15482ab055e36446c790b31b4951a6155848100d203bc252849f1b42367404c94691b16068ca40d04b208e102c7cf546981321204034840b1f3e411c82581ad035251a2a3fc3eb0b0e368a87dc40b1b2603bc125804100fe1b643ce90fb1b1e467ca3f50fb8816364c077824b008201fc370875f0db21e7487d857d232251fe6d2849f1f3e36728c8cd93049603bc157823d05c60a146c850fba1a2367424f944f1b491cb61c28d9485bb00840f781e7053e3ed46c890fb2322367c6ca816702be362c6c3853700ca067c8438d8b01da368c09e837b05ba074439083851b1603b404b8d97056628742d787ed090a3692027c02f03ce36340f780211f0e10d46d181f3085e15dca07946d21ba366402784331b22076ca3f8283041a1cb43a49481036a06c46cb82631b1152066cf8d8b0a6e29a2a3fc1e703de00847c384351b4607cc2178577281e440ca36cd911b1a364c14f8285049a2812987d30f1b1e0aac0348f851b320e646ca816721fa3e3c0478d8d007610f40ee823f1b3e12040778fd126261e7c3d28d89209a1cbc7fd822b062e365c105838724aa3642987d30d1b4a0b342ce8237004251b2986d0f31b0e4c3c6c9947326194c3ea398f851b32123c96487a51ff643c46c6930f057e51f2987cd8f0572162c0ee82311b2a0c5c1c591a71b2d4c367da930f1b32123c035802300aa36349868d8f011e100421e92c91b3e1e7c82380ef209a1eec25784b3284e14c46d081b7093a3e647e385e524b63642986c23f261951f6178947b87163652a3cc6a5254151de074807ea8df16fc1f184a728de10fca3ac08f28e7059c6ca54718fa21422a37c05728db3e3c6ca546b81de12ca876c28521d951a66c391f71b1151969938d8f03ce2054823944f28a715f411c544f881e123c1f753fda7fa3e1aa26c0810492093c6c7944ba6ae36323a9c2b50ea5512624e83aea88b0e741cd8d9b1b3250f621788e6a5cf025c973542fa4aa36227e6c097013236446ce849324d917462e88401011517462e880eb1b16186687e8d948ba340ec6d182b9091e162c9bb92fb102a186c2f2861f0eba01ac169918105ce066c1a98d970ba218646d08c41092e0e749368fcd1b394dde123823f048a368c6c68d0d264e40ec6cf53278b16123c077919f1a1a365487e8d8b2832102c97ed1fb0f754bee2c5848f208e417c1f580172589467e07782b9048a459e20793649f9b364c6c882b11f9a34340739365081248546cc4fcd9b220ac40f1858b045a1cfc81d8fcd1b45418607581a304f93f363d3841125513f0e11f82851049306e0e1849700d649b416786b5234202848cf4807900e3644817873f0f0e186c2f285e91f663672403c4a1038601ac93645d18556091c2c185d10bca1864116873f0f821e9c248827d0c3e06b40d185211b0e362c25983ef1b3e366c2198c1a8c33160c12382ab03b6003c00b81e31b220b1c13d828105060cf41718d890eba411c92c8d9b0ba6368424881a91af5174e03884a1038649b22e8c34b0b06091c43482ab2326186424284910d46367c6d081c30ba2001c0f18d91058e3f34686807f0dc21d7c83083768ba3160c12382ab19e6459c116873f100e174c2e8866f0c121aaa13ec583048e0aac6bd8097012a003c6c88d8922ce08b419e82c705061cfc13e87870bca186a6bdc2ab00ce08748398f6703b6078c3f282831b22186c9298fc30bca0ce4a1748e38b06238c6bd5221893601c42c18247055649b46c8902f0e7e1e1c30d85e51f65)) (q (ReplayFast.packedGroup 6 0x15dc16e839e9463168c11b41c581aa071481149ad8fc607c60a38d8a838b0a2c0f88d0d1b0e071c0a28169038907c60f381ef1b2207c411a8d8b036206d46c483491b2e3654198936f075d1be62419058875f36446c68d93053e0a144fd439f81aa408c6c581b51b2e06c46c4823501ae035406780c903e207bc6c8834906624d8c4d64315a4ca416a145c2350336035c06a8cf319ea08ec8118cd926ae15f401081db03e2013c6c88d8d1f6a3e1c6cd813d080204dc6c383af038606f46cb8d8924ca0d24198905b14421c24388904d0f4e28c4519826307da1304145839f06290ebe11a80d5204600847da80d7009e04dc273423581aa0ebc6c386f9046a408c0108b05991a3ed237cc0d5027a15dc9678d0c875f03548118021075e04f47da85771a190ebe66c8d91012e035481180210476019411a87e31f0e362c20083af0b5e10cc69f8da51b3e365c15a848501da14dc8e49358875f035481181e71b1a08ec1d7859d1b4609346c980d5204633640f382a322050ebe6cd80d52046008411a8f8719b2364404b81f30476066c6d2848f056a4c6c20087e31b1610f46cf80ed181108d606a823b046a368c6868063033615f42ce85a31b4a366c24783af1b0e06fc0dc81c10366365c6c48da11b160aec352809501ca1be21d7cd0d01aa408c0f38d8d0496364c1788d0d1b2a092c6c9838b070a0ebc6c54235846a343256fd3411b310b860df8ade838b34340cd81e71b1a010481481c51b2e06d40df81bb1b16361c93280e521b5071668681e7205207bc6c881f1069607146c581b11b120d2458241c583de36441a58d0d03ce40a46c6804101ca01ec36f86e10e4e1d7c8878d93213a0b846d08da3038207146c3509d833614cc0e8837b21dd40a66c6824f0496368c1708d929fd315dc68687e31b16051c6c381b9033116b63f087a28aef4a0c0a881b31b150b7630680d52046336411d81e71b22363404b82b50b5a15dc16e8d0c8b5b33646c882b5012e035481181e71b1a07cc010823b0c1a066c06b85ad1f0e013c2008d9b091e30240768d9f087a4c6a2d6cd0d038a40a46d1848f0b46366a1d7c1c51b4634340728d9703360354031935719b208ec6c68d910b4616746cd8da5091e521c36e841325dd0b862ce91b5047a0a8a0e2cd0d01aa488417081c51b4a34340728d970336035c06a80631fe2363402089592046336403d857d0b5a16bc0ed8d910db21b747f48d9b0566521c3a48975091a36746d083af037a1794a128d889ebf42746c442e1838a369406a8d931a1a09446cb837d055a03949ab8d8d00820b8414182851b2207bc7af823d04f6366c2be85f512ea36720e2cd0d01ca365c06a81c51b260944424875d26ae1b749208d8c838b343407281c51b1206f489e80d523a24886127944aa3a336842488ff11b1a40a466c80971b21464e14a82ee838b44f40cd8d0d012a07146cd8581091e10543638235846a093c0f38d8c838b071c0928173038a388c11a513d81aa0ad46c881ef20453dbe038886901b649b415382cb058236446c78d9303c644f4116873f0f0e464c2f492211b39148615c824908fa128424a849b0c3e36846cf8d9d084e03a484f8521096534fe2d785a30b62369416e8da31fd2343469f84db1b0d34fe0f38d8d0082093c0f78d91056a025c165802f005215dc06d847d094212546d08d9f035a109c07490588aef06d40e18d8b1a7e368216ec1ef03ce0b2c2ab802f00421f8c7da8f871ede366c2d183f7085e368c8e98577281e05ac16e91d128d93dbe0108f8708021f8c6c58fb503de36446d282b5012e155c2be83e3091e0fbca398d8702be4c6c2d0843d1fd2367c7b780ed1b42068c18d5473827a1f8c6c582cb024a067c62180eb1b260bc41c2816aa8df17e41d750cf8afa433a9bac49d1b414c3ea0c87c10e214c36a3b824f259b3fc46c6516588fe0e6c22b50f3886a368a7c7c7e31b1603b421d8d992832333624087bb208e4b2240bc00d02551f8e6ca8f8f00424c346d187e31b3651bc6cf8f7921fa503c0b3861919b24dd411c854928d91f8e30c930d1b461f8c6ca816721fa363412693751b251f8e8798d95261a368c30c806b0fc636840db8869094243746c98fc71b2243f4a3a47e39b0e333440b857d0c324b346cb8da50d4a06ac8b287e32542367c8c6c433267a3dda8b2c619047a36446668da509224b346cb86a50fca459424d8d131b39459630c804f0471333630c84a3009e4db240bcda5092218649668d970d4a0aec6c381ab22ca205c24a8ccd1b3d205e2488619259a365c35282bb261a368c434806b21ba3f1c30f88170fc24a846cf84331ef2022ca07857b28d9459630c80d501ae013c81146199b1e4c346d186191b4a51cc878808f1f6a363420080570486503c8c646199b1e4c346d1930f1b26091c8b28d9b0c323644a3990f128eb363414f828514154596a39930d1b46091ca378d9f1ef236641cc84110b0e0aac8788d8d03ba4592987c2c328f94c36a3a8d9b261a3694a4e930f21e6361a966cd9505964b347c75475886a51d2a4fc3ab07fd2606200842107fe0e846cc4619894601ac04f89810592365c06d9101056e06c46c38d89062e415c3878ffb0c320774115823f293b36549b78d92a27b21a42c385831b3644f46d246198c323632677cda5090a03bc2be82a701b2) (ReplayFast.packedGroup 6 0x15de58c857d09be361c0cf828b1b2e088c97385d31b210c561058d9f0fc6362c26f8d87033e2c642be806b090a11fc6d28d9d265602846d1823522aa0a2e18b9333178d08d6121949684171f8c6c584a109be361c0cf8b190afa01ac09581b11b4a4cac60d8da31b2e21a418b80db02620b243878d91038b3fec84d41b18fc6362c6c3819f24a2082a095c1b11a1a04ac200828b1b3e239c20b8d98836304ac14584251b3d066e61f8d98825707146c7828b1b3e04ac2418da10386365c0e08d87062e06dc6c581bd24ca088c29b8147062a43a2095c28b1b3e066c0d88d8b0256365c0df81bb0386361c9328da1028e416c38881b58f8227da095c28b1b3e088c09581b50362362c0e28d8f00ce066c15b80c70e4e08d46c381c11b4214d418a8fe903a10c5606a837b06fa0bc46c94235838a363c1458d9f044608a615b90ec836b0a2c6cf8223038a363c04a80bb1b1206e40dd8d8721da365a0d8c28b1b3e088c0e28d8f033618640d981b1036a34346c38d8924ca365c04a82b7062e15dc62e422381d203b451941378fc6362a095c57d062a366c1458d9f038a363c0958d0d0fc6362c09b8435085e368c6cc85830a6e369469f83151b3613b41458d9f038a363c033819b01aa3674a13839b095a1eec3dc87b70f2e1eac3f68fe108ae0ac41558d8d0bca36446c981e9052a09ea09bc7e31b160c546cd828b1b3e07146c780d707fe0f8401183a11b3a023404c9289027a04dc6c389831b2e06ec0e18d891b42142c615412b825607146c782b70452088c6cb910f225e08d2095c57d062a366c0e28d8f01ae15dc0958d9923aa368c124901d00064272095c5770516367c0e28d8f00ce066c0218c3f213a1b6411287070fda02540068d89025606e46c34d3f812e02646c888e91b39210e0218d98862b210c1458d9f062a361c0d98d8b0382368429a8fe9081604dc4e948438516367c24083151b0e06e46c48095033607146c780670366362c07681bf1b2e0adc06387e12096411c0e08da101ae035420092a107de4aa4351857d0c72369218ac28b1b3e12040e28d8f062a362c30c81b1036a34346c48d9701d2210a18ac28b1b3e03b49878314851707146c7828b1a1a1f8c6c58d3f1b463a3c1218d951b1a022c8dc8f5f1b0e1e8c7d383149d1f0a2c68687e31b163fe43888e8f1b0e0c560a381c51b1e504c18a90289d1f0a2c6868d95200a34fc6d181c51b1e06fc8dc815f1b2e36347da82b703ba008c747822ca00b1cfc7fcc7a7246e3d7e69f8da3051634340e28d8f080210cc21c8d9b1b32161c9a04e8f8afa161c7bb8d9a9a7f0a2c6868ad7887a48da4b7c13d011d0b760af808e851734fc6cb81b5037e06ec6c58d8724ca0a2c7d3812c85170a2c6d18d3f1b2e070c6d0910f037e361c0dd9265036a362c0728e8f12de366c56b8d89012a07146c7806703361b7c85b8d8d05ba031a56bc491091236947af8d9c85bb07146c780d505620aac16e496f9a7e365c0dd8d89012a06d46c580e5038636840df8d8724ca443c0e28d8f03360354246930315ae25bc7d38d9305621b7c6c890b723263632747c401086e36640219343260534fe1458da3038a363c0cd80d5056e3a3c6c381b9038206cc6c48da11b16025407285771a7e364c8028ff90e42444a7fcc1c51b1e019c0cd92a70fda3674248848d1b4a366c2188f5f87524caa69fc5771d1e361c0d98d8b01ca07046d081c51b1e066c122837d22263a3c6c381b31b1603940dc8d89012a07046d081c51b1e0adc033819b0e461c8482687ed218e12346d28d3f1b353a3e2bb81c51b1e0c5c0cd8131038a363c18b82b70336035c06a870f1f4e1e147fd8e8f048209146c68d931b2a0bbc1788f83052a0dec6c58d9106ba039404b81e321361a8c828857d1efe3692747c1c51b1e0c5c0cd80d51d1e4cbc87380e71b1a0b766c891931b250a2e0e28d8f04923d7c0728d8b036606c40da8d871b12365c18b857705163fe43878fa7000e3fec36f82dd0afa2f1a7afcf5f038a363c124819b2206366c2c3841523020adc6cb910f062a44be8018082a20715dc881510f836a06fc6c581451b0d440e8818d9d01323d7c80ec1c51b1e092480e8da10852020c36c86dd0e0e4a9418a8d96a20707146c782491ebe066c91b84010856366402190db1b4a427415882ab1b22364c2fa83f923f142762bb81c51b1e019c0cd9027012a36240dc81bb2139436e12482b911c53d7e0e28d8f0492035c89790c71b4a02dc80e8da1091a366c7af86d90aee020a80ec1c51b1e066c0e081c3036e361c80e8d96a18f02dc06281c51b1e066c2488da10382070c84ec73d1b2d40a618b8d969ebf1c1c3a480b7038a363c0cd8f5f1b2e34fc6d081c1036e361c80ed3451b153d7e0da81bf0376362c6c39265025934fe05b80c5038a363c0cd80d7091236741d4873d0372362423193290bca36440f194248df3109c37c4c8d81d6039c519cd8b0fc6343218ac19b037e06ec18a8d86873f0abc17342dd80f602040748421082a367c6cc8f7d1b350a2e0d981b11b0e40746c44235836a06fc0dd8d8b1ebe361a0e2c1c5051634320e2c57705ba07140d98d8b01ca06e46c481bf1b2e08d406a807b0db21b843a4875f204633640ed81e71b2236348878263218e364a16ec0d50082512a0e2c2351b0e07146d2828b1a1a))) (q (q (ReplayFast.packedGroup 6 0x41405f80f100660d2c0d385290b4e1c7c810831308fa128c252849f0df6366c6d08d9d0f5e142c906839d066216b422c43138a52169c0818d89069603146c78107020a00b401983130afa47ac2c98d9b1b4612d427183191b21138e0d380bf006a078c19892e7205e121c39b8d9d209a118c2f28268896b04ac12494891a190c6625a85f327a10c4e29485a7020636240628d8f020e041401a85b109c60c4c6ce8b8f1f310c4e01a852909c6169c0818d89012a02fc0d380c51b1e019c08281070b6241cc3a8871f0f0640841a580f1006633cc53584b50c76364435186af03c60cc464882630cc61d2c0bd8319062614ec3028c6c94d7019c2f284e10cc617cc53544e38a52169c0818d89012a02fc0d380c51b1e019c01a8105020e16c437d87af0e3e40841a580f1006636845d98d9d0a1648341988d91096a17cc2f2866308b20e742718d9a976736242318b8f80ce17942fa8a6b94d636422d8c5b11b4212342448d9b1b3a1f8688194348b63137c6cd85b1090e367238fc5290b4e040c6c481a7018a363c0338095017e009c016812b018e11f406d45f189be366a2d8c6350c7217c435786628b4f009c016812b0446036c24c8d9e8a53040c6c480c51b1e009c016812b1b4a169c11180db1b3e125424b84931b3636846ce850b0a5116b62f284b51b2114a695585ad0a51169e6d281031b12069c0628d8f00ce025405f8525018e412c3f09047026a169c6cd8be1255236642008bb309b1169e0818d8909be3684294850b291d149608281030922123c6d08fb71b3512d61a1828088ab16a42d88662826f116419784b4818303046d2848f0afa025434286630b2e368c20a88050d8d02fe05f82a7018b00cc81140c18b4e2e3a05fc2a7004e00b409580db1b1e0adc6cb82a7025603041bc82b91b4a127c6ce84a31b360e742528da1004e44bc6cf82b11b220aac6c982b71b2e031405f80bb01e200d400f802d065e515419e8d890a16483438c871f208e1ebc22c84550bca366499a8d8d03ba1b140208d0d1f0a102ca3f40c18572369424f8d9d0946366c1ce84a51b42009c8978d9f056236441558d93056e365c06280c1017e02ec15380f100661a8c314827b05020a54197833d1b1a36240ee850b241a1c6438f86c50fce01042928d0d0a6a04da897c2b91b4a04ac24c9482a2271ac42f98662a21f1adc32b85f6a207127c2f88462a1f304f40a88d9521f2362a874c1ad035206bc6c38d891b2e43a409e931ca1d3010c867c53109063522863c0630a62120c11187ed0f6e312e2768ff883e7388c6d081f30a6236940f78d91006e008462583ff1fd610046cc926b216f12142538d9d284e3fe42f4839b24dd312e6d28d9109360fd46ce85ff0bd2312c84ecf871a19312e2988425189514862c182b9049208b439f87c10f0e1482849c5dd143a368a836c485091e122c6cf8d9b1b3a028441a5051890a0aec825504980ce364404b86d90fda3654822cd97035601d46c34f838db21e742008431086e366c6cc83991f060b0c6d2848f0b160faa7c1d1a91b2e1b7c39382f11f060dec6c5815103420732814c2bd2325342e1228d0a999b366c2008ccd13ed40766cc8d9b0732120403480a10802088c095849d203a36948148d8b208a01aca4490dd21ca0b046c78d911b2e162c0d09403290d41162538440a053129c3f18440a03b1274253812b0586522422050058f4e36642768fd11b353fe611184a71b3a509c23f84ac9fe7128c09582c3291200744348fe9906e368a378c14700ce068c15586f09fc30b3c8524b439b1e07746cd92c50e7e1e9c5f088e71b31174e3f18d8b087a023c095806b29163d7c6d28f851b3240ec6c68fe11b1e07742e98f7b1b35174e3f18d8b027a3e246d081a3168650dc2e94b4396864b127f0c43d27f93d7e161906c9d1f08fc1238d8d2076368a69fc399091e10142be83eb0f4e1b8c0218c5d1b1634fc6c7882526ee364a69fc0430732123c202857d07d61e9c371904700d234fc6c980e7049601f46c692831fe6365c66c8075290e364269fc405008631748498d8a98bb03940a8807c904b15f41f1860d0fc634340958d8f0b6e0ae441282411b2a36348d48f8325320e2c14a8d9701b236440f181d90976057421b8d871b320c5c1188b43a08a2f82412c60d1b1e15f46ca8f8325320af414193c11b2220945a185e91b3248546ce46f58dea06bc615cd9718371cb48d346f5891e0ad404b8c1b0dea162c4c146f5812e0ad4247806904461bd260dc06904461bec3d390ce965b100c8244a33856a2cb230cc57d0c32260e9a88d8e8c331864686857d0902088c034812b0b16369425282c30c6a3dfc8b085e50d46365c40b90e501b6364404e81e30e96362240bc2b700da361c0d583171b2a4dbc96a8d8b06f605141ae87810f061c2c40b80c68c3304ac3f18d8b291634446ce849d21ba52246c782c30b1636922e9d4911b0d108e62183e8862b008c41b420ba67a12843f18d8b1632137c6c3820b1b1e16bc2d18da51b4621a42bb83150846367a18ac485062915de09585d28847368c434806b02563de40458fc721ba1524a07946c862b067c03282230a6e108c59884b284172c643f18d8b0416367c18a86191b46166c6d282b90aee3e047c34619862a082c6cf84a10fc6362c0958869046a15dc2e9c2a72911) (ReplayFast.packedGroup 6 0x3060608d890216042409b8d8f08aa0c6209bc0871b0e06ac05f80f103c60c5c832874d0f02425c1ac82db21ce1cec7d3907e8183021c6c3834b04b6019401a81730626363c0f180c11b3a3ecc2f290af0e96091412381371a1a368c21a932a818303c40438d87035603040bd80bf012e0c4c6c7831703c640cc82b845320e90c4e05f80871b0e06ac032825b02e60c4c95787e500664db46d283190afa16a4a4d4319806608e2189c03326da04de6d28491091636846ce926b0cbe3eda060c0871b0e06ac12d809700ca02fc01a871920421b74063847d0182363c09b82cd1b4a12146cf831307fe3df47bb84311b3234349018da286270b34a4c413788fa041e013802d0256036a060c71d0f0a1d4438c905f03c60c5c131822b05b64492043c0bf01e200d40818105020e362404a8137062603046d282c3059e0b241668d931b2e36446c78c8d0662019c0438d9b09be36843f08d9d241a12248094087826e03046d282cd1b1e0c641648d9103c602fc00f82c31b26149411685871b46019c0818d89059e365c1988c8d020a0d241898095020e03c401983af010e05ec38e90210ea2031c131848d0506368410b84e12311021e00f8137018236941668d8f0586364c29282c91b220c646ca81e3017e08b40438d0d00ce323418981031b1202542c986db0de6121c24083e71b3a367c6858f751085164e09b80c11b4a0b0c167810502060b241a48d891b2e3644198801f1b260b346c78525075e0c646ca81e3017e08b42c38da3010e343406c8035006641343ca826304d20a0c2f2821708c615742b88d9d1b320e74228840900860f32292c245160a343218cc137018236941668d8f00ce040c6c482cf1b2e0b246c8833103c60b0c6c98c8d0626036404a80bf006a1cdc82f904d209609a424385e50631030618981370206362404a8107020a02fc0608d93057a0afc6c88d8f0b261cdc292857d205e355c68682491b4616842cf8d9a8b43363c033848f0de6088c0728d9f104a362a292c5930e6e04dc0608d93057e363c03381031b120b046cb82bd1b220cc40f1810506920c4c04a80bf0a4a1bcc2d08d9b0b164b146ab8d951a1a039403c8d8b02ba27222d0c1370182364c15f8d8f00ce0c4c0818d89012a02fc2c985250de6088c6cf82c11b2e0af46c88331020a0d2430680d9006a0ffc7db921d086236846d186a50b062fb22c9c1031b1204dc0608d930582365c15e8d9106620afc6c781e301b202fc01a904d04d217942f4831988c63672060c107020a00cc18c8d8f0182366c22a823881830c646c78c8d0b2634340198105020e16840818d89020a041c05f8033018208e22d0c2511b4608e42d092848b27007c5824319803e0c641229377048e34347f48d9a86333234189813701b2040c6c48095017e00d418c8da10922164c68685ad1b3617c42be858321e60ffa2f8c7e31b16019c64690730ebe4b9c6c882c70b6321246cb45ad991a162c95c8d8d264e17446cf45938626019c0818d89012a02fc825904720e63fec2c98d9b0b164b4496245938626040c6c48095017e04dc06c8107020a00d41ed84e388023e942148da287b7438c82c90db0afa010c6d191d51b310c662928067191a0c4c09b81031b12025405f90730ebe3fec18c8d9707b634343f188491b150f6e18980670206362404a80bf2096137c6cd841325f50c661638d9103c64b142f84313826e03640818d89017e009c01680b3035206740d38da11b16365c8d087e326e60b2c6d28d0d1b26363c12284df1b36104c9b24137805a009c09580db0626365c0628d8f00ce040c6c48095020a02fc016847d07b604dc18c84e31b36164c6d2911f094a127c2d68d9e8b274ddc6c98d95068e46ea271c319018a363c1ed81371b22078c23e83131b2e019c0818d89012a02fc07884a10936128c6d08d9d1b4a06a428585e90df61c6c3d7832f108a511468682451b2a46ec6c94319818a363c1ed81371b220c4c6cb81031b12138c6cd84a10936128c6d08d9d1b4a06a428585e906322992271c5931b3e03146c783db026e364423e80670206362404a80bf09c63694252849f0b5b36846ce81a92901138e0f1847d0206362405f92c50b161cfc97387a70352138c6d0839d093a36722c9c3db026e364423e83131b2e03146c781031b1202fc0168495223e125c6cd8da51b42162c0d492e687b70c4c6cb80c51b1e040c11185a71b3e369424a8d9b07b6164c68680e701ca364c6c5813523cd164e6c482231b3e124c6ce84971b42142c24a8da50fc6362c0758d930b26174c2db45939b1e088c6cf84951b36162c53143dba6ee306c6c94137900a11f41898d97018a363c03381031b12025405f80c720e6412c37d90211ff6411c3d781371b4a0f6c24d84931b36367c2c584e3002e4b149bb8d930a531cb417844e388fa102c1f543db8206362404a80bf08fa03146c78067018e408437d87af026e369482590470626365c07880331b3a0c64140832f241a36842508d9b0b160e7444283ea863336746d2847d012a02fc03386fb0f5e412c36e90730fca179491883190a1636842508d9b0b16186a18cc47d006a007c22c839d0736366c6cc83db080210bc2168d0d1b4643e41248082826f11f407880330946129424f8d9b1b423674285920d073a04da189c0c51b1e019c0818d89012a)) (q (ReplayFast.packedGroup 6 0x365c18b817b1e11041e0438d8707ce041c18b8c2a87cf001c6cd836f1b4a162c1898d93010e361c05f83afa1da14a46cb436f8626364c0438d87035a066c6c480bf01e204ac16185a7075e40cc1f383171b16365c1c4817f06dd0ebe01a83ae87cf0c4c6c982c30b4e021c6c381ad017e03c4804903324260c5c7f08d968627021c6c381ad017e03c464683131a1a1f8c6c584551b4a0f9c0a3900887cf00cc04b80991b2236741f385f51e89115664680871b0e06b40038d9b017e114e2c5937704150f9e0cd8d89010e361c078832f067a365c18b8f090e9e4812189cc8d010e361c0d680071b3602fc01a82450416162c6d28313075f025c04c8d9126523672189c0871b0e02fc0d680f125064022105d21b22ea0fc20cdc08702e62e5c00390be826f43446ce4107800e366c0438d8701e2009c016812b0446036c6cf8497092636844208d9c81830e741f8400784163434083857d000e021c6c380bf006a009c01680c11b1e0c5c6cb8d95026e02cc0d6819f034a04a46d08d8b1b1212841c38109021649549b98d911b26078c122822d20321b642718082826f021c6c380070182363c6ca83171b2e082c686819b020e15f403280bf006a007c013802d02560c4c09b8d93106a0e146cf837706de088c351868128aa0ebc12482411b4636342ca859b0cc636940858d89012a41cc3f286210bca4cd21d7c035005a009c00f80871b0e001c18b8d97017e041c2be819b04163434189812b1b2a04dc6c9838506de515441a8d9f04464b9c6c89255273104de0438d87000e365418b8d9704163434083857d017e03c46468245026e0e1c6c58145226a30ea09bc107075e16942d580bf033615f41058d0d010e361c00383171b2e0c4c01a801f004e00b4019812b026d0ebe05f8c8d0336041c2be820b1a1a09149738d91010e361c00383171b2e36946bd83af012a0deca1743af991a35ec173800f25c61d72189c2c1058e364c6c88c8d048a4b9a060c20b1a1a066c0838007010e361c03280330b46420c66c90231b46364c6c882cb191a09446cb81ab01824abc1a6875f2399082e08383f9003e3e1a0cdc20b0336365a105c107000e021c6c383171b1e16bc66c9498833711f40838027005a04ac06d926d059e526209bd39b06dd04be0438d87004e00b4095820a820f021c6c380f1006a041c1ff81371b3e10cc6869283025e030c05b905b2006114a097c035020e0ffc09b8d9f086634342158d990086021c94184311b4610046c380f1004e00b4095819b1b4206b482d812f1f4e039c36f80db1b26020415f82491b1d066e09b8d9f020e001c0438d87004e00b4095819b1b26082e8d28d9721ba0c5c6c7419b806a041c1ff81371b3e10cc68684311b46021c6c38027005a04ac6468251025e06ac6cb91a11ede369209bc035020e0ffc20080871b0e02fc013802d094e088c0cd8da10416343494181370186067c0d581a51b16365c6c493731b261cbc6c88313085a366461f86e30f8212bc276942686934544a4743139a1a088c2008cf319ea368c98382510dc21b8c3af87c1271a0b8c93084ae826f00d4083808704163434941822307fe10046c380f120b604bc7d384850dbe369409b8c3f0106363c6cc8249176a368a105c035020e0ffc20080871b0e03c43f1842f135a362c6cc819f0a6e416c38887c11895066e1118035020e0ffc20080871b0e019405f81ad090604bc68687e3135a362c59889f6825f00d408383ff0802021c6c380bf01e204bc82d90091f4e000c683412f810e4a0a083c0871b0e02fc078847d0942126c24a8da11b3a367c0d68099044640246c389ad25063432003c0871b0e02fc078800708fa128424d84951b4236746cf81ad0132088c8194007803e066c84e80071b26323401a819b07fe15f404380bf250604bc7d386df25d2363c2d18da308524c1a003c0071b3e00d40cd83ff004e00b409581071ebe4394a4c4007806a066c1ff857d010e361c05f8223062636840f88d0d075e04bc94184251b261c3c7d383491ff61b7c6c7807d000e08c20f8c7e303e2082a1d7c087017e04bc3878fa725063fec21286df09c20f9c6c74313844600d40cd83ff0afa13340438d87017e03c40d684832066025485e8d891b1e042422a419b810e10041898fa70dbe0ebc686819b1b1e0d246c98c8d08a6367c94184e1991a30fc9838d991fd6368a229c43108564a0c6d190b11b3104de0198485026d0d26019812b020e0afc1a4419b875e34341898fa70dbe1c3c7fd8401017e0f9c0cd8d93016e041a1d7c3130e221f0420087e3086610bc6c58d9f1b3214dc8028ff88337100404380bf075e09246d18431085a4a0c0cd8d9e875f0ebc03f43e7848a342c1d7c00704550c4e0438d870626067c6c587e31a1a04be0438d8701e24a0c0974313810e361c0788132820f021c6c38065017e03c401a810705860afc16082bd1b4a363c6cb8d910356025c832904b0446367c18984311b46160c84d8ffb08661c3c686928323e10c4e1ff857d20fe05ee386909a818303046c9817b0626363a1a4d06d24f23692189c2bf018905ee0438d870356025c03280bf062e05ec23e84a10946031c6d08da50f0643220bdc0871b0e0c5c0f180c11b2606ac04b8065017e03c4013802d025641943a68781209609a41af861123d2369209bd36d1b49) (q (ReplayFast.packedGroup 6 0xd6481e81f306bd0d661bd902f0e6e41340f1834f238e425a18ac00702561ce41ac81f39b120cbc7ad41b18fc6362c00388491b2e36540af9066804307cc6d280211b3610d418a932a804306c46c990b30042367c11187e31b1616a46c380118902067c0a3840b0846004460441f38362364c85980211b3e088c3f18d8b0b52361c0cf8065090a07cc6cd814716625062211c147081616820f9c4350b52361c0f981f11b4107ce30681f31b1e523c0d88d930042367c2d48d870fc61bc46c541f38042367c2d181f3047106c63f18d8b2916108c0d88da4884700846cf87e31b1604ac7f985ab1b3634446ce41b19f0a36643f18d8b291600846cf85b11f0e25bc0118537082e06c46cd948d0b5906c60108d9f082e121411187e31b1616a46c3819f07c634441cc84230362139a2d8cf851b3200846cf87e31b1610d46cd8ccd1a22368480e8d9c8363367424e8576804300842e98d92804300842df81c51b4a16a421e896f1f0e008ca4681b0804342cc64685bf038a369421e85a91b0e1f8c6c5896f1f123684248819f1b363e340108057188636645f083991b1e514c1f845ad94863e046c745ab893e0b0ca4445a99b2a169e003812b02be04ea2d0c19f0845167e2408403228d165e3f18d8b090212946d0840b0a6a51aa294cd9b1b1e165c6c685291b4a467c1728d0d1b463e3c5a14597855601a4111847d264e369424f84a51b3a368404c839d08164054003812b034606b46c58d870fc634347cf87a70dc6020c2c9c13d027514a61699469188107be1698da5093e36742528da108160e7404c8069044611f40f381ef1b1a364415490fb202914966c98c8d0946126c6d28d9d046e079c0f78d8d1b22093493f44e383e628c2270ce23047112d61228c8d000e04ac36e8083027a04ec94144af991a12ca1a4cd9900861094122834888ab361c0d5873c86df0abc64684132696363c9bb9364836306c46c7431b891e10141cc8422863315342bc42dd80820abc646936500fe363c36c806f0e920b72189cd910342521a16ec12b055e496c9b28d911f8e363a0e2c4991b4604ac18d8da31b2a07146c9831905ba343415580670626362c6468499025605441b780830dc21d7c1f384371b32010c22a88491b2e12d406d84af013a06746c444b580da05a442b44af893204ac06d8fcd010e409a22ac2cf0b610f9e24c84ba85bb3e3421e802305ba4cac1d7cf8909cd0c6624c812b0632363c1228e8f1a190c4e24c812b0fc6343418982450637363c18cc2cd0b3a3b7a189cc8d09320c641d78d910db21d2418d8d8f059a0c4a1d7c7e31a1a1264003836f0106446c941436f883e104c6cc8d9b0b36475218dc0070256406481790e70afa446c6c383171b2e0b3c1c386350bca311218cc7e31a1a1264095809f0592307c88080711ad6366c941808321d63e7c6ce88e90bea15f490a8ade862704ac037859d1f8e4ab431a8d911b1a179492d428b87422ed20e2cda30932071425b859d1b1e174c6868401086e36640218d9526de362c0728f8318b907161618da3093204ac76f8d8f1b2a4dbc6c584b7080210f421b8d0d1b3203940a880431f0601f20bdc0e502f6362a084d2831b0e21a41118d9f025601cc09688351b36105405b80b3016a04246d090f5092e01bc6c784b50b0e5254a4983ea82134a0c6c388690446367c0958073025a20d46cd8415016e071408483ef00de161c6c741c5882a1e8c3d38fa70dc64c0c002944c833751ec6c5412d9a1a03946c5812d02f75214097c007025604ea096cd87250632346c982bf1b1e0b046cb8249058636942c180b30515042609582231b3e21a46468d931ebe369441a80db1b36124c083839d1b390306306812b059603046c881091b36168c11b802f03e620d46cf40c1891608f43ce857d0b4603046cd410985960e743ce8749091617a4084925b1b1a502c956410989160e743ce8d9328164d42083c41524b10316095806f1f8e3644370875f0db21ea4031886901b6437416682cb1b2636946cb8c8d04a2122c90c839f06a6344a05fc53306fa0742043c007005e007401880a110d236746d184871b36166c2188fa2800f00d40038d9b010e11f4243845d1b39021e013802d0256041c6d08109010e3e546d240878212041c6d0812d1b26021c6c380c51b1e05ec05f80071b36162c1d7412d800e366c0628d8f0b16041c6d0810902f6021c6c380bf004e00b49bb820b033e362c3f192071a1a467c6cf4109818a363c0038d9b010e361c05f812d021236942c590ed1b2e0b041638d931b224ddc7d6902f1b3e1cfc3d392ab17c236747ba8d98825b03640628d8f020e36840038d9b010e361c07880b3044632346cf8d93025e0b0c15e81331b4a3644387858b038904260628d8f010e361c05f80f1059e0b246cb8d9103560c5c3d040c5825a362c3f18d0d063215f40438d8700ca031415f8d93191a02fc1628d91012e0b2c6cb81ab2096411c0cd8d89021604240038d9b07de1a1420a8312825b031418c82c51b22025c05f82bf1b2632340438d8700ca0b2c6cb81ab20961c2c078801f201204b409e8d0d06360232189c6630b2e368a0bdc027005a04ac11180db092e367a083c1071b1e021c003851903363624085803325e208e2083c3131b26001c6cd836f1b4a162c08380871b0e03c415e82c11b22) (ReplayFast.packedGroup 6 0x4bc6c682950e5a4dfc7bf8631093e463a097c24103ba0104a3b820d0e661b82084c0811b4615f42f081071b1e04b46cf812b07c20424250812f09463692097cda11b3a11fc04c822306f6008468680630c1a0ae49f9872d1b2e1a940d790730f0a0d741128a80821301c408480da825b15f46d1812b038a36942c58d9b092a20d4218810980620ffa083c57d26a10206040857d13060204434812b0b06161c6d28d9b05860ed2040cd950102041c06890a4820f0084686806f1b1e092403681091b2e0adc22a4081804234340408249049e4b346c7408183a2369443480211a1a04ac0408d8f02f6439406d8d91025a40bc80c86d9025e00842148d0c810308c40e88da510d200846868007025643741fe8d9b082a0c946cf84931b3a0e7408387a70dc63fc46c68041062a02042c98108864b088c18a92cc846308c44c143158042343420a804108fa0c92118c1d11b4a21a40108d0d02560ae40bd90e501b63644096902f20321b641188d9b091e08b2118c0211a1a26040108d0d025f020c09e812f250505ee15c88690042343409580d908fa05ec1168d9b106a128424d8d9f1b423674213909f0a4206a40d781e31b12365c6c8833d252607746c6422d882a1b020bdc0211a1a05ec08441d190d20084686812b1ebe0b0c6cf80db0446109c23e84a3093e12946cd8d9d1b42434404c87a5208e1e9c7fd86e3045a08c44ba80411b1a4acc6c792a5205e07446cb8d910c524a4c19e8339266908c60108d0d0492093c6c792b31b1908b609588691ebe367c0108d0d093e36742518d9b21a21e9c3719047013212946d0847d084e088c161862d03a2363c98680211a1a010496641d180423434003812b04924a940418d9723ee0ddc027c3891b1500860e8857d00420d7c6c9402183a215f41168d9b009e36940108da310d201ac09582311b3e12647bc80db1b320b3416484070732363c6c8824722c640ba118c1d10afa08b46cd804f1b4a00846d1886900d604ac240840d04620b3406d849f0b2e36743dd839d280507461168d9b0042368c18a8d8f0b0e013c6d288690fc6362c035812b046207446c942319b1e08b40278da50042368c434806b0256091c11880db093214a46cf42318042368c123822d1b36161c0278da50fc6362c16482cf1b22365c118902e86bf08b46cd804f1b4a00846d188690fc6362c035812b03a33d7c16185ab05e2367c06d8d9d06f6088c240840d094a0e746d083eb034614d43d190470e4e1eec0e884ad027a4a241acc0571f690c5602789591b49090e01c83a1075236646ce8419211108be02a90a0845b013c6d28ff31b26128c0108da310d21f8c6c5806b0256036c15382cd05920b3c6c78d911b2e091c0f1822f0afa08b4118d05f0eba2122117c7e31b16013c6d282cf1b2e06841648d91012e3fcc6c980211b460b346c7824700ce0a9c646918d1b3e21243ae875920be1fb48738483062e47d2027c0211b4621a40358007009e15f42c185811b1e366c11e8d91231a367c1118485045e363402a81e700720e5c1d083a903e236646ce8401257908be0108da3009e15f42c08d9b231a367c24282230b06363c11e8d91056a21a43f18d8b025607c4200842f1b3214dc25990b70f7e126c3af90dd1b26093491a41f19f0e495ca0a404f8042368c02781f11b3e3de41188d8f045e36341219320845f07c46cf804f1b36123c0108da31ef23664203839907d61e947fd82311b1e0ae411785d11b2640a46c8902f1aae36546c383172352365a117c0211b4608bc84d82470486364411acd9320523632118c231047a36440108da326a24d2c6c9829f1b1a09341428a068463013c0108da30c1a21a403580070b6e08c402a81e70072155498d42318c1a008402785b703e2367c7bc854919b200846d181f11b3e3de4a078d8d009e366c2478d99080e0e641f5879f209a21a40958d9128da077c86e82bf092636740f9c2ef050628ca0f8c04f1b3600846d1840d0446123c3f18d8b25fa50620d8d3751b39013e0108da3009e125424d8d9f1b3a06c41fb808b11ce36649448549281e106461741b1809e12546cf87e31b1612846d085351995013e0108da310d201ac003804f0362364c123824d1b1e363402a81e700720e841d691a28363013c0108da310d215dc3f18d8b00d604ac872948921ba36441608d8f012e078c6ab8d9700ce08d46c381a108660c5c6cf82310446417c828404f8042368c434812b0362363c02790dd1b25013e0d88d8f009e1f8c6c581f11b4240946cb81a106fa09f46cf848503e509f62198f8883e7367c449888f1fa507c60108da310d215dc3f18d8b03e240946cb41f189221a94424861f0f521d620d8c0211b4621a42bb87e31b1606c46d081a303e2365c0f98d93191a0c5442441f3836236843f18d8b034612440108da310d215dc035812b21ca364497382231ee6367a0f8c4910042368c43487e31b1604ac8308d93058252220d8c0211b4621a42bb87e31b1606c406181a1100e365a0d8c0211b4621a42bb87e31b1607cc6c98c8d062a21240d88d971b0e09f42428d9f086607c218ac0670042368c434806b000e1d743ac905f243208b49638d9d03b636341d48055007107ce0108da310d215dc035812b21ca52246c882c11b2e07cc18b8d950b4e361a0f9d02f0e761e0c003812b062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34346d18427005209440838d9b07ee2922083c57d00423434213802904a2323409582e51b4a129424f86251b42367486887a5208e1e9c3af87bb0dc627dc9838d8b027a07641bd938d05d236441418fc0810300a40108d0d0102366c083857d0b3a3694157812d021204de125944a821332340108d0d021200ec0048043008220bc6cc8d8d0f4a15c40f3875f2176085a096c0211a1a1b643ce944e820f02046cd802905a60084686812b255a3634020824b02121b843af9191046e07bc76f40818b46138c2d1812b09463b7a014cd930102368c01481071b1e168c9a84107825a367c6c9802900e204ac0d88107090a11fc6d28d9d0586028406d4107836236546c9802900e204ac0838da5058643bc06d8153070a515a083cd93020e04dc6c882b1025a367c11180211a1a018c0ee80972096417c84d86fb0fce06c40148071025605ec6ce80a101b60b046cb83171b0e137ca3c8da082f7364c08381371b220ac40968d9f04460084686806303ba025c825905f213641cc3a886fb0f0e078c0bd85e90582188413483551b2d07766ca812d1b3e088c6c991a9208906c609b8d9103c60ac40108d0d1b2a04b46cf82231b2600a403180d908fa128424d84a31b4236746d2817b00eb01d40d68d8682f7025c839875103e504de0108d0d026e090411a4137825a367c1118d93005201c4083812b1b2a05ec872813708fa128424d84a31b1a36846ce8da503ba026496382b91ff60af410e417b9b2a04b46cf82231b2600a403881070102368c0108d0d00c604ac6c88097056240bc82f8ffb036205ec06d847d094241cc6d082bd80ea46746c3417b9b220284445817b1b3906c66c8809704460084686806305860b046d28d97208a41420bdc5950b3617fc6d285e9111904de8148d92825b364c0408da30052125421884b68053041c0408da31b3604dc01481c51b4a05ec25b84371b320e640108d0d086e36640218401091e0fac3d386e3025905ee19280811b4600a409b8d9b004234348988d990812366c0408da3026e00a48988d99073207146d2848f020e0084686806307d6411c60d817b05e2365c6c582bd01ca0c4a0bdcd9b010200a40e28da5091e368c09b8107004234340958c1b1b2a365c25d81d9086e05746cc8d8707320c5c0d583f11f524a8a027c02109b100a609b8d9b020e04ac6cf80291b3a06c46c8809f21ca43746c7817b00da361c0108d0d009e1b3c15b835c809f067c0d5804e8363366c08380211a1a367c0148d9d04460c5415f8d8f056206c436788051b0d0afe09b812b00de0afc4544315805236746cd8d9f062a0c968438d8e862b041c0108d0d21a21e7c826822303c60ac436790ef1b2a36948228a33058242aa014cd9b1b3e12040108d0d081e088c09b810700c600a40bd8d9105e236541608d97208a47eca43417b82564b548724029826e04ac05090dd1b1e366c2408223020e0084686806302f6369416180db005201b46c381b11b2217d46ae82810d460d9440b8d96836312040108d0d0446018c6ca83851b2e411418b948720be426a0bdc481004234342078223020e018c003812b05720c541208d8d1b2a0e2c1c28d8b1b2e06848148d912092521c82383eb001247dc03e41379b36036417890d908fa041c04080211a1a05ec6c7947b1b1603941928d9f03623694252849f026e36846ce904701324a941aec72d1b2d06c60108d0d05720c541208d8d1b2a0a541c28d91208a1bd436781b0864b0084686947b1b16039423e80d901a60334031812b038a43d4249912f1b4a36846ce81a30132410218ac0211a1a088c8b34137804234340e2849f026e367a0bdd0d919b23fc41514109881e51da027c04f1b2d041e0838d8f021243bc6d2858b1b3605ec18a92951b3d0c5608493850102368c08490ef1b4a041c6c7858b1b3615f40bd83e11b3a00846868d91033636648ea81d181b20bc20cdc5e9094e122c021841b284e4b042ae85de82f710040838d8f0102368c08490ef1b4a0ae40958071086210b46cf8d9902f643940cd8d911b42025c118419b825601c48728d91004234340218d9f0446041c6c784850336028406d84df05824a0c824807c8337367c2428223004234340958d9d284e42dc1cd85e90a6e115c6c587ad03b21b7409e8c3e82f7128424d8da11b3a02641184109820e363c2be80811b4600846868109236a0bbc6d280d9054e0b0415e858b1b22366c8ea8d99008605ec1ff83e1072e36740cd84b71b3d066e24580211a1a088c20d92bc82f702046d180211a1a10042188d9f04461214824812d98ba066a084c1071b1e02046d180211a1a018c09582eb025a367c111810902f6366c038842d1b32010c0e88d91012e0ac40f182311b42128406d809d014236246ce84df08fe0e6c9898d86846310b46cc84010042343487490c683a301c409583f521c905ee08484010102041c6c782eb025a367c11182830afa0084686858b090218646d28da102f6424c0e88d9111d20a546ce8d8d048201049ee807e83a3368411180211a1a018c04b82b103c61cb46cb937f035e18c483985e5225105ee6cf84810802088c14180811b460084686855d025e36342b882951b3236441cc80970e5a365c98892a4821302040838d8f05d604b46cf82830afa368c0108d0d0bc2177c2ae81091b36162c20786191b4a) (ReplayFast.packedGroup 6 0x914095926d1ede36446d1843107c215f4898902f1b32406402186d9083e342a041c0091b3601c4014804f1b1e0aac0108d0d048a3234095847d010611549418d9724da364405f8d9f010e03046d28f7d091636646ce804307c201ec21886d91b4640642c1902e817f02fc6d08029009e363c1558c8d00423434122808308aa365c0048d9b00e2121423f8da51b3a02848d040c1825600246cd8071010e11f4014804f1b1e0aac64680211a1a091404184551b2e49b4a4c4087817e3684014804f1b1e0aac64680211a1a091404184551b2e00246cd8071010e468205fc029009e363c1558c8d00423434122808308aa365c0048d9b00e204ac24184910912367c6d28d9d059e40e2041c007025604ec06180091b3600846868029009e363c646813d09be368424184911b3e36940e280870852447c25a8d970e4a36540ae80bf1b15002604180c30011020e0278d8f0182367c0418029055600846868245191a104c36040838b160312004c08300da041c24380091b39041e0608d9f0052013c6c782ab004234341228c8d0416114c062c587038a3692004c0c11b3e0084686812b2072104c0608d9f0052013c6c782ab004234341228c8d26ca36940e282c90b0e3644817873f20321e9c36c83ed0012342a041c0c11b3e0f8c014804f1b1e0aac0108d0d048a32346c380830afa03146d281c50b7e21a420a822d091a36840838d97234235949794107848a0c5c5e3873b20323e9c36c907f000a342a062c029009e363c1558c8d0189020e014804f1b1e0aac64680831b4a03162478452810703046cf8029009e363c15580211a1a091464681c50b0e10548218d9d11d2364481790190db24a0c04140c187c600a40278d8f055600846868245191a04ac8cf8529081e12046d286c10afa03046c8809f0592036c0368d87020e21540624107835604246cb40c1809e363c0108d0d005209141558481191a103c360857d233e36941f1852903c603046cb82cf020e04246c391d3013a02846c48d9d03520e746d086b5164212d42f2874d0f5a09a40ba8458821306b48b08da0820f013c6c7809709020084686840f00520aac1228c8d018b018c8b640c1809e363c04b848100423434207802905560914646806322da02060d58d8700523234402404f805232340108d0d00c6020415382cd058a0b2c6d28d911b2e025c0278d9f090a03146cd840f05ca03046d18d8d03ce5194083857d0c3e186c35285e91b42367492f8809165a3662083c0211a1a00a46468081058a36440278d9f018a366c20780c126963632062c0c5009e367c04082c51b220b346d280d9004234340838feb0b4636641f0819b1b39041e0628029009e367c0108d0d1b4609442138a48818b02041668da50052013c6cf8485058a364404b82cb1b2e0a9c065806f191a00846868401018236340f380c50212366c0838da3025a36841fc84e0825b00846868063000e06bc37c87ed00761edc1214109821215f49a5410985ca368c0968108818b0084686802901020a9c1628d91009e367c04b82511b46041c6cd817b0189041e2d1823109c23682062c021009e0f8c220404f81020b146c882cd1b4a00a464680211a1a013c20080c11b1a03141288da31b2a10c421b8d9b1b3234fc1b740c5854e0b346d282c51b220b2c6cb80c50802036464680211a1a001c08381370db21d6404188491b2a362c40d9282826f025c64680211a1a018c09587a90fda18740d786a30a5e3682083c2a7059a36941628d910596365c06280211a1a123c24584911b3636746d084310856368c6cc92030db246b46c48fb3263e35049079499143903160108d0d191a10042f285e91b3a48546cc804300fe1b843af82e3050609840bb8a3681830104125807f0dc21d7c9c0404f81020b146c882cd1b4a00a464680211a1a013c6d18251018236343ad93810bca17a43ae8d9d0dba48549018d98818300a40278da300423434128806f000e079c060908d1b32108452440c183ce00a40108d0d04a202041628d91059a369415380d9019601bc0038d9d0bd203149018d9900c200e41d083a71b3617fc20a8a46809f02041628d91059a3694014804f1b36168c8f083e1075a36742ff85e92696364416980211a1a363414f824b020d013e060804f1eea3672027c081058a36441668da50bd2030406c8029004234340bd81371b1a013c16e417b804234341258d8d026f079c92f40c1804234346cc8409018202041628d9100520b4c9a589ff1b19030604082cd1b4a123c06c8029191a0084686857d046644c46cc804307321024060920a820f0a1450440c1804234341258d8d1b2a497c69f8d98810301bc01480211a1a04ac0408d9f207236740838d9b026e0302083c0811b3e01bc095849501b600c44348da30b4610c48f040c18102367c03780290042343409580c11b42125c7e380db1b2221a40e28da50bd2041c20082dd1b1a4ab4745888c820f0084686841310f103060108d0d0826121c04c80811b3e01bc0148c8d004234340838da3038a369415780c10d8e41642be8041255a3632060c0211a1a001c09581af035a365c6c380c102761b6409e8082820f00a464680211a1a04ac43480db093236942c082af208601d603a8d94810301bc01482d3025602046d1886901b6041c2928d9b05ca07bc11b41078042)) (q (ReplayFast.packedGroup 6 0x19c42e286888e5f175c805472d9946180c630472b8a821ed238fc32b02d51c7616783748e372c646b246f58dea1c92386d4710e211bfe2768b2b09d51be60308571226d1bd6385914080ff100403f46f1869a2e9a054c0df01510cd61a683348b43080c2d046ef89f62dfa370c1351ac90ade2bc842d0ae90ace15b82b31d511b3e5ee8c0e8d8f196c27546c1978a2fa2199c33506664504386902e8c9714ac904463b86aa207a119c0430465004607680108c3f03b4a0c440d881a24da30ec5cb10c1186607393068c2306dc0ec4605890a27122ffc48712f117d623291648be3154c6aa45ed81ce4e2a2e9c0dd2471174601e93608b6f056c8ed45b182863f6a012c031004916b60498da8830706e40c145ab8d2e4f8a2d4c06b182d145634d85148b4f03cc63345a18c02217a2cec3a9282d165e334864a844f04fc11345938c0a21f22bbc36714a9009600e80248acb153c65e45638bee17f4251935c8aaf0a1c9724555837649b22a4c2c90bea488a294c14722d1101e20394208a4f149c209840b080a35e2293c527083e105c6be45279e6e10946bb4525924e3c52290c2cb0475138e3b8831e89c319e467644d9824a13ba25ac53d0f6912be0f6856d24211166673860f19d511560b3808e88a707fc1008b40884f188c90044238aa6155c14044098bfa17dc1fbc2c90c710fb604b9062875750041d543db89d603ec4ea43b584760b2c1a043ad9d520cc475a42bf857e1aea1d3cfd9063d0e7e339836f8cca42021afc365057e51421aec20306290d4e3ff87b4869301241e586ef014d0c56335872b0d421fd43b58314864b182410487f10ec60c569f38564862714ec32188a70bf10ba67cb832a85cf120461a42e5833e073a171c14d22bd0b7617c89e285a316744ac42c58b8219c482942bf871e0e348f686b8857b0b2c8d7428f961a0f14587422f852a08ba05bc5050f921f343ce872507d2030c05b81ce850b123429983e927be1412130c6810d75090e8a486ba846b13b4220849308b908ce20f82319ec2417462e422d829a45e47ff915e845703d437f4223813222c210ecced27ca1ed210bc33d26d1082e019801f042d07ce13982a283df1fc43b189ab0ac9077630085ec838b19ac7b841b186ca15a20cdc3c50ac505ee3248f6282eb22042b341379e0e3b8c1988e5e825b124c22f412b93d62782010c0211b8636cc1428dc0821304246ef814f1a4904260a481431a39041e56e85f8818b4b8469b40c1851e1d5c18540bf8c1a3502043cf9d288d020e13b83d5237902061a88b2280eb09cc2fe404f8d3619a46684029859e4a6a010c0211dba0a2474e4021851a0a1c74a40098c6218e424f85fc800f00a464680091b36001c01084a100ea3682010c0871b3e00246cd807100423434014804f1b1e0914646812b0102365c9368d91010615f481790190db243e48b740838102365c00380871b3e020c0048d9b00e200846868029009e363c122812b017e361c0d281ad1b12368404e91a11b4a3dbc6d191d5069102fe0438d9f010600246cd804f1b1e00a40108d0d09be36842128531096a1eec25740818102001e0438d9f010600246cd80710052013c6c782ab004234341228c8d000e04ac0628d91013e03046cc8043083602fc82c86d90dc2026400790190fbe1d7c6ce822b093649b406d8d9705920c5c6d28d951b0e325409d911b06a2149a060c0c51b22027c0438d9f010600246cd80710052013c6c782ab00423434646806302560e84060904b0132367424d926d01b6365c1648da519de00246cd80991b3a126c0278d8f23aa26542c18da2818303146c8809f010e367c0048d9b00e200a409580c1020e0ffc93680db1b2e0b246774107804234340318029191a013c6c782ab0012366c24d8d9d048a12846d092a70eb20b9c1bd80d90256041c6cb81090d460dda084c029009e363c1558c8d0042343403180830012366c24d8d9d01321bec3f380871b3e12849508da0820f00a40278d8f055632340108d0d00c6020c0048d9b0936367404c86fb0fce12846d080871b3e128ca3c8da4818b021c6cf80830012366c014804f1b1e0aac0108d0d048a3234031812b012e078c97392af209615f43a887e50dba02fc6cc83a101820f8495f83ff1b3a369406c85e91fa609a430e837b069e454c6cb40c180423434014804f1b1e100425a40bf8086106ca3b4087810600246cd80710052013c6c782ab004234341228c8d00c604ac24a8087038a21a406d82c91b22025c05f904b25ce1b742be92031efa366205fc0870012366c03884950256071443480db059e02fa043c0091b36125404384b6817f365c0d581af23e9021e0438d9d013236940048d9b092a020c014804f1b1e0aac0108d0d048a32340958401086212d41ed8da30eba20542c18f6f073e187c1a98d96810f369404180091b3600a40278d8f055600846868245191a021c6cb80bf07c210042188da308aa238c26f81af1b4102fe0048d9b0afa0fe4027812b0012366c038903900520b4c6d2808705a2365c1d480a1092a020c6c782ab191a001c7d590ed1b0e136c26f81f50d7e00e401d80871b2e00246cd8083005232340278d8f055643b46c384df1b421a940d780211a1a091403180bf112e409a05fc0070256164a043c0091b361254041807100423434014804f1b1e) (ReplayFast.packedGroup 6 0x2c365d18b0589e62e4257ecbad0b9628aa56fc9c915bb172c5044379892e12641bc4ac1973a13cc5c5425f87f22e242a5825f122d2a4e17b8b5c94e307040df86ba830300d400f8975126e09ac0c080da94d72d6c5b34a698d06036c8e9852d09d127ae3398afc93d3130468f49af973e13cc5c645018a0227a24c6c68713d626344d74a6583aa0b841c846c78d0a0fe43634a638d2e1a645dd49178d0a245a530c76b19fe1a82518c0d9204526f62999108883326f48a58d77083235f2433ca31187a219c518c5cf1461295e3b0876d1f7d29566a0918f0c521172523cce30c0631e2521c6970d3233924dad3c9136a324a518c4f714b9281e01b8a06945328242e28ccb09e6327a503c0350046281a504ca5d09e629ba442c4fd1109041e11e8106940f21a42df83d50ae726042b94a03846e2b743d9471d83761c7238dc54f0e3527a64f484f313bd2806303881093d713cc4f58c9693ff007c05749eb8b8a295a4d7ca690b8a330a095c12b0b8a170428089ae8fc30a743f082a08eaf007c056875693c7070c06d49e1a0e2493c84849d58a3632d2317c62f0c5a036a2d9c3f90b65272664d84f3198d1f1e26087c71fbd271628d86aa84ff07d413f49bb8cce35b24dbc2f7058926b696c86b8935705f44b949a78a56036a3acc3890eb1264e4c989a19342119c2328dc693433c342378dc89327372c78d846b1e1d263e6e6803d01ba449a453c2f105391e0e100935305b61fe43a388a68037006c3c1435f80360d7a1cac01b07291d6600d87588ac7006c2b1455580361552041c01b0105260e00d90388053006c0144981803648b24bec01b1da125e600d92ca92eb006ca3148a9803622a24b9c01b180925be00d8bfc92c7006c8f6495d80362e124a8c01b26c5252600d8b3686c3006c1b049398036515249bc01b28b10f5600d83d49267006c8724927803649b248cc01b2515244600d921691ef006c8d048ef80364692469c01b21e9036e00d80da8073006c01c486d987a21b40698c5111a62c5c7cb85bf06ba292246fc55912c1236e369922891a7181c61948bf840614f417b93f7274922e608993f484f3135c13c48b385023d14448c2c70d7121de2a98ba4857f006c15f48758146066232cc659165621548e0486d98b2219e2798c4c90bb09cca148074844f119c11346d380364452287c6231a0113561b5862b0d71034e34d8c46817f096c05f40d18c4637da062c69b1ed501b66a7858b1aed006e42e801b112101ae30383828037006c49940278c061b4a00dc97d11a6006c9e3802700da01ac062897301a21d843b48fc50fa61f14069810f03ae05a2069c69b12c6130426a92810a32143c36584691291034601380c511ee0bdc43680d301a250b445988671fbe0c3c48881f904060d944c791f300561cbc31a4867804e006c0eb806d00d6423a062c87712f9006e196801b12fa031443384f310e9031601381d7018921de279895c90c737ec68d82411be51fae24083e88d8f35942dc4693869a2de47ab45978b163a621c1c69b0d9502ce301885a804f21740134071816601f2013c32b004d01be303853d1975009e00d802710ce25f41c1802700de01c4036806b09ce03142cb8519038e043c45f88df0ce60bdc4378fe30ed216fc3f58447094e14e21c1c0270d26258a067c1a3039d009e34989a109e625f200dc13d00da01ac013801b019d042633086c6819f048c08440c580da01ac0b7406f80da01ac037816f018a218a037c0cf03b235ac46d81c700da01ac0b6810f0d2624e4339891900de01ac45c82f71fc60e0c53888768d2724cc7c580d10d26176448c80cf06ee01bc47789a7132622441a8924a88f314f423c48f58c464eda19fc663067e09e21afc36528ae0d7a15fcbfd057d10362068d83198a3d22471c6710ce628a2458c65f0cb619842dc8a611375165e035806d02d9103699b840d1afd0c362cb830d0c9a194c91d48a78b863d5244bd0d50645223e2a881e70ae922360298f869117280c59a45cd8b9a26dc62885cf14e5173662c85cd14fd221666993b3192521f6242849109163d3a43cc19902ee3d6a404d00b07b90de635b83788b3f01544048f86879b11bc02484030732167c9ea83cc90c3067c0d58e7a90bf024c04c8dac90af025481f4855893a2caa424c3411eb5211616d8af0904b0d545e44809a696209440448439aca468a420c4d305092096412934a879f134c02683ce904b0154412482f977a308c1a68bf2901320240f380550432152c8d1482583ce406a40bc04511952056240848508fe3d1a404c43b220e079c9a5842f00aa08642b7931a900f1214259480580aa08623ffce891d0a162c73847e380ea127c91447e180b2086219bc607066d1f7e0f182b104c91f267b48b9300f51ebe2ad82710bf11ea63d48e27033a38823d4c1a5033e39223d2c273054107c621a85a303e11e867c98a008f07027c9af4395871a00a41ca478186ca0d0238dc71b1f251d7e6f184d31c7d1d76100820315251d6e02b83de8eb31ae48f686ba8eaf2d540cc414b9f52450203dc03f01ca052c03d4751812e0aa4825445988b233c23a7c2731a811d36304860715811d2e10189510b8650ea39fc6750a363f5a1d3c3a707011cf61a691c31da50cd619a891f1da51cee33388f48e732db417847378d060e8432583fe8e67))) (q (q (ReplayFast.packedGroup 6 0x5ee0bd8cc306dd087e05f870f0eba087c2a3c8c719c1087e34b87a1043e1a1c926943915f9087e33786970d0e219c2a985cd0b7e199434283f9188a151c45885b9249a183466c88470d420d2c560876b0682511c10f8a348f43285c572475d817e19943ae874d2712283a3aec9b70f421d7405f8aa102f6302c4158a7695431d740bd8ac5073e2a823d0c9b7017e2d145d787a115d129de34493ad1601287e1e28b1e941f283c53b93ad143d1b3615786cc953f0e447e5838c936f42e405f8c448e1f02fc6228687143a1c3c85c8af3169e2a046708ce908a626da491d401227d100e2018922936b07fc74b49158c1a33e247ac68920f6517a46ac579087615d2435c60b15e51c3e85c8bbe817f02fc58643838a9a1c3c47a40bf91aa02fc3398a510f9642141b740bf94a219cc34383830056153418c8689155a4ffc9a388d5017e347455185e0870729443398689105a23543328bd7070502fe4158779017d0e0e1c18a66817f2a0451b886b017e4dea46ac9150f960f1c17b8a51110a1cbc5cf84f3199e32bc46a8cca922b2454343934727fe0c642a68aad153e0cac4da888507aa10ec09a8ae2953f153418c8aad27fe4d1c7c28a9e95470f54216883e953f26d444281d707aa04d408f8168922b0f1c3398a51122a2cc45674a59951e182c58f4a05844a328248ac915288d20fe2668683153e4f2a3d0c1ff27d11c3e2cd84ed246113ee8ad870e86671a742df8355108e18342a38a1c843f1a5c33286a10efe1b543378355107e211c28c860d0b7e0bfc18f8321043e160c09283330f4213ec52c474d8e9a2812528c5bf268e219a502ca050c162942221cd1f15451036206844310d92ab61388aac908b211453f4d57a1a6111a0eec60d03b9196632c918e9aab188c6a04d51a7fe348a69fd04f0fbd2c9e59384e49a6f126424b86bc908b21146114d258b7e17c454d4d238c5618a406d4d1f8c162f5268ec5530d02188c68b842709da16f2683cd0714e5346e1008a9483eb07d44594c0186ce3002638c9af06dd276e6388c6309ea276a68ccc790c0e335a68bc62319b24f02689cd0b1759344654e860b170534363038c6080df0f140374d0b8c0e2e0a683c60714a5301611c8c2b111d2f5e505860b14a52f46344836f10561a6c324869d17be1fc45eb819b17a1082e1058c0499ff124c25c4cf592de0e42666cccd15e115de2bb929099e7300c31a4cef8cce44ca676c5fd0bee18ac9484ce5a5ae4b7a671cb5526d21afa163c2c719a317e42fd855908b933363058c7e998b116c31485f698ef331c3038c6e8d5f1abc86685f6958b2b1463b4cc38c86321a65ec4a5081126be3388673135d1bc630386a08d9f1b3c37845478aa6151a63bcc770c162ba264ec667193918f61e2863d033525965af8965037e0d0a65dc3e1229e17da656c0d9279d325e65493a11945304e1cf8ac096a72d4c66f4be5850e4c92378cbe50de2304a629c643108d138e33b86a909c6213261ccc391892314a47cc69711f13256a158c951e82102c79c4c95882e10147a44b538c0e31fa55fcff7194d28ee51d8abf069e0d445a94c918d3a2fd24ecc9d90c0e27ba646cb192195321e33393d298db15ac92483c518f1319e341862913652f7e34d869d17bd313665484f319a9312e63784f318c131163a68ae50c1631d2491c0a10136264c4914c419c6a3c1418b8ebc97c30f5c5f04c3fa576102208ec0f3023a4c1261dd4272862383a61acd17047e3462617c16b2585307e60f89ec985733641688d4097fb2ff46a54bdd97ba315a60fc4ab13b1306e0a48e2c982f305c2c185871e31305e75c85811d8530266048d53083e3b22604c425082e353a602d32d17d12ff675c840f1d792fb600485f897d317e42fd80a10da52f86206886c85133a346da82891d5122864508d5308163542450c413084a3b3a292c2951141106601f803d000d103620c840c880714942018d231add2f769d18c5a91cb12ac63f440391ca100c6b44bc7858618d25e2cf191d86161c7944bbb8e820962442d3b3110a30f25c5c24b17152ed630390b8961f183c5d84b05961e2e8c5878b0496af2d4c2798b56933f026c4cf4bb38d3a0e7a587cb0f199e2ecc279872c97672ecc4338cad073d2ece339886709e6321c1b74ba7813e026c1514ba5a6ce352a3dac5410c1e1ed2593cb2709cd2c3e34c8867161e0e7a5cfc72d073d2e760fc93ba972f03a403e4b9387aa15e22ebc20327d9097e2eb825e950f091477349fd93fa284c1008a86934f14b44d34b7f81ba2dfa0c0c02d03011c6e2a5871a900f03bc403455781ba155a0bdc64102f52e3e24e946e96cf03b45b342e781ca0b9a1dbc5d7076d245e2eb8916971b1a0c325485f812a217a556caad0bf1087633c821c9717018c8134b8588fe4af2111c06904452dfe0248f648bd718242f54083813e020a0eec69903b905ee34f817a8457053c1154b798cd64fda5b3c48122b1219634e88648b3b19fc2ce4979a7fe25e24bad45712e90e961d28b5b80be0f7a5a1c86706dd22163438884966f0db41b58918966b47cc295896e96430d944d64adf946e172c5f34867961a2b7c58787cb0cca1a843b588671452152c2df8a09078e511c12f8b21166313cc5704b2d9936172c52e4b218cca1cb4350876b27da07e42ba4b0f8e5a13cc667860318dd) (ReplayFast.packedGroup 6 0x2c5c5ba82f70032316c1938a4917f62abc3b786d50ee21d8c3bc88530f1a0c2c9d781f90c1a2f749dd874f1799049e5ba8b170032316c09389d7064e29245fd82db03fe507a093cb1716ea270c3b387450cfe241c62a801918b619dc52481ff00ee31545ba8a49044a1a342df814904a901de17b8225112e511a00ccb171f2e19ec3958bcd0d1e2fec1b286b90c1a0d7c19389d7149206c45ba886d0d4624d449885bf0baa315400c8ab7005626b45e382c9072206541504019844a19e417b944703fe16343b387610a8615143a2876d15da0954191831f05aa01dc094812706b61e1400c468f96ea21b43478ab7241e16fc2ea8c5514920894544468f86f62a2c174868e95171cac5e6886d187a2dd417b866b0baa31540158c33188e315c26080b2935b00ac4d64a89a88e0b6c83e472b96ea21b490785d518aa16fc5248b170cf61cac4eb8ee117f63b4c1a6876f0ee22c4c3b187790f1a2adc5ce90708e5721b44e187670ec220043b684e106961ae435d860d0a5a1cac6a88c569387270c61e4a7786aa13824d5c8b1135529b64fd8c1894b708441078038949701a404c84872095284e1238a7e91a7160c1238a788bf7234c5098b0703fe2aa215ec2d105790c4e32885fb062528d633592ec945b170c29e858e94474d5c48b44dd89ba135c7cd4a2188fe11947ee48c3812e230a50cc26d0545285e5118a2c857b1c4c15e93f283b342b40ec4a0fa27e1172505c2c10e2528066f58d39028238924fec4990c7127ee53982db15c927ae67993f293ab3eec2a8c551041e15e21dfc541077d26de2a68bec859b3fbc95682cd0e25158e24d8562820f079c08349b38c62116477e49a58cce28024d0c2730fc126761018a94928f0b6c54748f391e640b450548f38402082450d48e587822c6a037c66700dd238e66988e518b1234e2ae89fc918f09bca33474d952a2d222dcccbd0bed151e2dc85cb0d0e15740bd924d0e9a341c2a348bf8942128c35e464784062d222dcc3c702f607e42dc8646916300dc9ca48a99a463292409c81312b921765af813b060e0d0a42bc21502f5204e13b89748ebb154c31193bd07f233649db46b58c122a3a2a3c1f90cca2bf42a386972479188617c8a928bf7096c56545b98c0e312a2c9c6d3168112d62e184b48ad71564662444f8cba2e3a1cfc69b23bd0cce1cd8b84843f19ac45f41ef834a215a0bdc1ef008f05ec10f80470666188c31685b8866707bc05f821f06ca0ccc023838506d218dc691856a8667087c0f7804702f6221c199862d12dd0cce05f81ef0e9a05ec3438887043e011c1b283690bba2564691933b13ba0e7c10f81ef008e1ad405f86b102f61a1c443897d0932128c2ee8333088e2f82199d1bf09cd011e0f7817b043e0ccc02383691bee164c22785b986ca0da44b7809b2725164e42c8e9312e5011e0f780bf0e9a05ec10f836506664a3c1c2836706d21a1c2ee85210c6e3a7c7608e7712e6011c2b5d33b0e9a1a1c2ee8d0918e1113e34189b2808f11f479482b905061a8c2f2844f093a234c25085fb1e463c5c14b80ed0c423734409804725fd113e2f2847d1e520ae403386a31e4e443c0d184ed09263c5c79189950c4203b4227439f933a2172199c21f03de05ec443896f0a5602fc0f7874d043e05ec1b2833326761adc3368bd08667221c633896e843f05ec05f81ef0d0e2a7c175821f066615ac1cf82610c5a24b425c8eb3134e22a400e80310136054c44d894711e60f7c4d08c408ad707bc343817b153e0baca2b839f134e09821cfc1ef0d0e05ec54f82eb043e0ccc34192d8866747cc0f7421f82f607bc1b091f30c4618dc7598d2282f702fc0f7817b0e9a05dc10f417b866607bc31180bf0e9a05ec47186891056282c5398325143505ee05f8c4502f64e444e4417b988a2d044f5817a866702fc0f7874d0ad647cc1b2821f873e0ccc4ee8c450e9a164c3398b57043e0f1a2c9cc4517a115ae05f81ef0e9a1a1c8f983670b2616e4196875d017e311434385dd0ad6342442ec8e306dd16e634381ef017e1d348f985930d660d941b38369188a14ac3ae85b911c62f423aec553084e178c9cb90cc8b73075c2ee85210ad60e144d291dd02be05940cc86ff16de17ea2c9d14503dd15ae29085dd05de26721cfc5b9156221741cf856b0b261d7242ecab1272116e65a485b91a3628642798a148e9b1a1c4338a1d1a2e3492369c607163d17269d68a0a8b732a342798a888ad727ec5d989f8873f0bdc17c8a2082f705ec1b782010d362a2a199c74d146a2ecc513421f873e2a1443241ef817e1a1c332821f0b7207bc43385470cde15ac2e4836110da22c41998ade8ad702fc0f78cc709e62cb2199c33315f907be2b581ef0b7218749c88a808c3b181c640456b83de02fc67041ef83de16e43698bb510ba13cc30e41ef817e087c1b085b90da64cec83d882b0fe2231c5298203206e15ac0f784d318bd231e83d882b0d2e231a369c0bf139117364ea8cc686c34c640f9809b015a17341b087e30cbe1b4c0bf92328c3b2f4c30e8a4e9163181c4588d06935701d43f1845c918f181ca1148b18c3a2f5242ecbcf0c3a292a2dcc5b9169d136628c84d88ebb29b42798a5a8b7302fc343924d0b711736139885d068a329424f89aa8b7317342dc470f95fe0d5458145cd976a2c7a2dcc0bf1681)) (q (ReplayFast.packedGroup 6 0x1e8c3738fa7228239440c2818b1cda36d402480df25e9048e7168ebb1a96004475b80430c0a10040298b7f1b6a06440c58e6d1ca245fc62e4011800a18142008053087210ac6a58eb9002238b467f8ebb03263e7c6da87a31f4e062c20d4011800a33fc302800508563ae421c8d4b0802014c75d8011031603ee0c98db48023181400284371d8221a40918e6d1ca206742158eb91d76121c21c8d4b01ca100402980111d7e125c0e080db054e2b0a008c8cd1ec1001675e812b1d6e017c00885371cda03ec0958eb70c0a10040298005013602844348db51d763b0421d842d1a96064c75c40059c5a3af40958eb70c0a001475c815508760b9c6a541559c5a00143028ebd002214dc6ab8e6c800b181475e812b1d6e004429b8e6d000a10040298485090211fc2548a511d863ae475d8ead085a10bc7608d4b0c321b6c37388bd032236d2008c12b1d6e3af43028011024638b40aa848108fe3ae475d842d085e02845288ab514dd048e02f80fb81f6048a0aac011000a3ae40aa81a50a9100160028ebf036e04ac75b8ebd0c0a014c216842f09423b046a5886901d2036c1538c310a91055675e86050802014c00081ad0db205545cb8d4a82ab434c008c12b1d6e3af4302840100a639b40768155085e207475c8e2d090200440cf82a7035a1c843db91fd28d60dec0dac2f11d5906b63ce870707d2005482d41559a963af473680051d7e04ac75b86050802014c0d48db5031639440ce91790e4a1c2c0aa846e835303b402985d30db61b9c93e89d682ab352c0028ebf1d7a014c0c58e51033a45e439384df19323ae2002cebd0c0a0014716881d1a9605540a58e6c82ab001471680fb02563adc02f812382aa048a0a5c4011ec206d439440059d7a18142008053035a052c6a581a90e0e148c82d8e6d000a08c20a5c1250a3204ac75b814b0c0906a620081a88a47014c2e841a981d2120c29890de829710bc273412b9d7a181420086f51d7e04ac736814b1c5a20741198d4a829703b424185310296394407c85288297062c4e88db48257152437a8ebf1d7a1c8c71684830a620ecc302840100a606a48a0814b0e223e9c75c87d10fce1b7c2848523191e142c6a58ebb02c210d47d98ec10fe646f40954723903a270c6a546f58dea39b4869860507661bd473687231c5a3af40298d4b191e1b642e8c7070ba11bd61d986050dea38b4391c81d27d51bd60cf8ebd00a645e439186e716c236d40c586f51ca1052e0a58fd09387014c0c891cf1b69223617b8a5710dd1816302888d1d6e352c377c41f003118163028d4b0dde3ae4209805317fe0e8c75d81a71f3e36d43d1819103161c9c7368e511ec2067475f917911ff3e2475e48cda03e3e7a377c05f22e1181602f8f8685cf014c64c82e71f4e39b42e8d1410a930614728446fa28238b220dd1411ca10f466188e2c834f104c0c9c39d090e23342e94053938639b40c989c31cda014c8698dfc80a7014c75e813d01123adc4e18e6d028638b40d981a71d760b268f18982834f069c6da813d08d61bbc89089da834f270c7369099034d014e029813d2246014c4e18e6d034f069c0c88dfc84f70b0c24f9100834f053c6a5405380a63adc4e18e6d027a0d640c9cd4b1836053c506418981c6351c0534053827a014c200841b011e352a029cdb508de270c736805304f606248d882c88313270c7368d4b00c604f48d883d103b2270c736828323de1b9475a8a5103aa25cc0d382bb1d86064c4b1849f031237f475f8ebb201e39420d3ceb501c6024c09e81a687a304f44e18e6d23623ad45288d4b00c6038c0498b610dca0bbc15381a78fda06ac0d38e2d06632d7c72842c99d6a027404f94571ca23aa419888fe84f7014c6a58ead1b6a0f4423786e90f5a1eec4138c830c0a0a0c1438e8d1d863aa40f48549059209ec75d85e522c90f466a5813d0dba1744564814f1bfa01740918dfd01f6306a029cdb5205601540298e8d1bfa29d4760856108de012453b879709a60f4253bc6e916c129d609e808f086a4c5475c4a51890a120c76189631d7d270e09e81511a96270c716813f218637f21a4c46f0691270e0a889c31a95274623789d116c1292623383a31d7528368038dfc93c7137c71649d7a51a3aea4e1c14d103a37f24d6d32d1d51253e20f842908263adc760828b1d7122f645e8c8305060a1c74685491d5124d619e8ea8911f223c88249318cf64fcc8d786b8922b253c9a945518aa22e242ed8fba912f07e4528486b86d23aca31cc6391aa218d2186c66906191fde62989ba8f0b489c139865f17d91d3e50e89ba8e5719dc1aa89c48dd7146c9ce891511f11a3e3fc82f727c111b634b929c85af039480642918cf219d45e0425d8dd611b4244809901be31f406381cd03fa097416b82908b23125c4f1458d8cba197c08644798ce211e49eb44d9812e46ca1adc36f05ab21ac64041b1941a06c457d9433152106c653a8afb15cd006600c888518b1049e350940706dd034e3fb8fde803330cc00c8c510c0e2dd45248b170bae1dac33380d30d41040633b831f0202207a00cd1210362241c62a8b75149208944eb8127156e19fc58b801918b6034c16a8c5717ba270c2a0867705ee1d9c3b088011eb21db45bc859128120c8c25f83e309b10b564e187610eda29dc0158bcc8363049c55b890718aa) (q (ReplayFast.packedGroup 6 0x23dc76181c301423aec25080e301b6249c15382c11d523ab440387bf06661f9475b861b074210bc8cb412d800a100420592c30ba23ae2071c0a1190a070c4938940819f4d9c6da40c3a6061c443d39198814313b40678ebf1d7200146fe80a11ca203d40618db500a6106c0a58eb6819f033c75b80c31b6a038c07dc1951cd9038e0028dfd0142394407a805322be1c040ce822d1d7a038c0e08430819f030c0a58db4816f1e5c3dd8b668143030c6da80a11d7a033c75f81871cda14dc24e92bb1d6e105c0028dfd09a6014c86684ed072e02dc75c40cf81423af40618db500a614c40c38e6d034603b40e787290f82184c4fb40a1818636d40508ebf092600146fe8053257613b422e81871d6e3ae41cb8e6d09a6101414240a1814206f4866812d006a008c2ac8f5b015e48a4691906a8187030c73680cf00223afc07d8e51037a0b2207dc0c31cda033c75f80110862070407187010759038e39280fa8187030c6a5805309da3ae420985d30dbe1f3c36d87950db21e740028dfd00223dd475b84d307324b249a08507079e123c2e084788187030c07180108187030c75b8f750021030e75c80c3023a38b40028dfd030a00447c48ebe823b00146fe805302b6023402b89cf1d6d030e75c80051bfa014c2008011094e3dd421e8eb71d82134c0618e2d02b6047475f8fd50f3e3ff497b8330823b056c308869513ce219c2a391bd13bd030e75c8399000a37f42698069038e011404980531a06341407981851d7e06dc0c492c92682030c60b9305023a45dc00d87090e220bec75487950fa2077c1e782c50a0d062626980450f3e1e8c3ca87cf0796141423987e8830b16c47d48fd4819f112c067805301be068c2998011039e3dd43928eb7208e3f5475c80e38866126c25b40cf9d7600146fe8d4b007e014c67f90cf1d79028e6a58ebd000a37f4029803f219d00a63778eb6802f00146fe803f00a6124c24a8ebb250e3ae200ac2831d1a0a3475680a3005100460298349002a01840c48d4b00223ab400b8ab5264a0a0c1f7401780223ab40c48d4b0692005403080530ae2061441e8283050e26b2008c189030a062410d82831a960d2400a8061000a37f400b80f51ca202740798e2d001603c475e80e3008a014c00885d308ce1b7475d83a3129243340f48ebf1d52120c0678e6d04f647647618eb5035e13620c4cebd069200540308017000a37f40798e2d1f0e10bc75c848120de39b420080450a9229240c4401581463a3400a828305120a3494b8eac802b3af407180051bfa011405286e9208e0f64760834904d2015c00b80f51ca202740798e2d002a014c7c3906f080210bc7368eb90a6e465424083eb0342068c60b8eb511ee3afa1ecc2691f0a0d22134c2690437352c02981851079005e1a48ebd00a618141d18613002e352c41e828308e209a4030821b07b215c4223447180a63af41a486050c26005c6a5883d05063ecc1348061043615bc5d08ead07df0a1c8508ea884d30a0c05184a900534a5c1444017869250f475e83490c0a184c0028dfd008a014c00b81190e0a1f449468ebf0a62141200bcebd0c0a0d241d1861900ae0f6421d85231d8200146fe84cf08e23af475c84810692181430983a30142038c0028dfd008a014c6818d05096615243dd87b91cda411c38087cd209a0fbc3f581170a1215f460b857f0b0a005c433849f11d200a436b85e51d523ad417c82b304d1148e29885228c333af475c84810c0a184c0028dfd008a0622309c40b09da3ae2302c3491d7a00146fe804500a63aec23386051a96184c20088e68c270d2402980051bfa011475e8ebb08ce18146a588cb287a3ae2302c42500210d2675e8eb7082e3af475b8053000a37f45b086e90e02038c269915f002a0d222e8c4df02d5152624080051bfa0114205818908ce3aec07180530a6e187c3de8727039e068c291d0cd1d7d12a66a58e8d00a63ab456489be82973dd475e923f0746016c1ef8195251a39b4a208aa71d7e052c2a68d411a96428c46a40cf8a6a033a237ce2d04bb067c0028dfd01e60194022809900a6340c6828c8b0e121c2c7d386e71ffa1c9497c811708d63adc02b843907b23e241cb8ebf04ba1b22222cc8b1c590eb60028dfd01ea014c8af844481f7260c24980051bfa1c6488b80fb1d5a24cc16083ac81f706744c1846f1d86014c07581cf1eea3adc0028dfd01ea014c218915f0a661bf475f879d09be03ec75c446f80a60b0c1678ead216a3ad2218c0051bfa10c46a580e5045611167ba8eb68863071c002816b1c5a37f407a805301123adc8af917d0df9106e7ea861322bd0b9e23383d900b636d2172cc8f21822882021c04318b908c64738d4a83533de46a540cf81ba014c2e981a90dbe3afc39380ce832310ac94a41859d7a10946a54155833e0b940d68720824713b427240118ba603748e54005800a33fc00840fb891e4b22008c0fb024620740088605088a05546da8d4b1d6e0644736823309be3afa0aac123103a00446a58eb71d76014c5bf40fb824620746a58ebb000a1814200805308623ae407d8ebb0c0a00142188eb9090e004475b8123103a352c02180630132100404d8191031639b472880e518ba08cc0ce86d91d7e1fb424b81c102570a9c06d41239c5a3aec0088eb7000a18142008053024610cc75c8f9f0f3e) (ReplayFast.packedGroup 6 0x30da028c0a11d76026400a8eb7001612240d18017019e352c0028dfd09a60e6c029840108660a1475c4017816a005400b8d4b00a2352c75b800b038e001402981710a66107c4e94051800a37f400a8eb7009a002c029840100fa1b7c3e7853324d1005e0508ebb002a3adc1cd800b000a37f40298017080210cc4208eb8802f005c71680051bfa014407a8e51037202340c1405180a23aa415a83e71d85014600b8e2d054e005475b800b000a37f4029809f07ce3b0c15d8eb5037e20d420d8eb8802f028475d80151d6e00146fe800b1916005c6a5825d1b6a4d9c0028dfd01e6028475d848900a6100421980c31d71005e7d386df016a00146fe80151d6e0134029807300fa254c2009294802b002c0d180051bfa014c00b8e2d19161c2c7d387250dbe005415380b5039a0dec7bc8d4b00a201ea00ac00b002e38b40028dfd01e6005420080a11d7612240d1809900a640240728230802f3de46a580571ca202740dc8016811b027415380db09323b0c15d82b5126a3ad200bc0e500c6028475d800b0912068c04c80530a66005c09582d680af352c07280051bfa018c0508ebb001612240d1809900a6142c3e48f6920421c540638721054e07341bd805185b206d200ac00b034600146fe85330352004e01f8c5d20ba4462005c1c701423aec0028dfd1d7e002c243847f09163ae475e8ec3002a004c6a5803f18ba1b6438384df0889004e0e38ebf01423aec00584871d7211fc75e80050866004c75b84df000a37f426981c701423aec0298e2d02d603cc96181031b6900560028401129e352c0098eb7083a3b0499584df004605ac04640138ba20222005cebf038e002c7618013129e352c00a8ebd002204b46da401580163b0c009894f1a9600547bc8eb6802b002c7618013129e352c75f80a11d76101475c80e31b6a137c237401380163b0c05b8eb503423afc0508ebb013200146fe80131a9600fc0728c5d00ae1b6c36f82ad05661b9c3938ead003600540de8db51ca20a5c11592b11d6d004e0058ec3016e3ad475f81c701423aec0028dfd0232062402882ad05663ab400d822f037a07047468e5102d603d40098ad701123b0475b856107360b8c1e7879b0e09004e0028dfd1d7e002c76180b71d6a04640c480510566006c0de8e5101ea070471681a1038e014c75e80110a6e08b46da81551d6e004c75c41899d7e01a475c806513c5046675f84a501da12e475e405180163b0c05b8eb50342028475d80990de61b9c3f68721002a36d4825879700a642d48bc8ead1d7a0f9c99884391d82014475b4015834200146fe805318fa42d40e682831d5a0dec8db400b816e3ad40d080a11d7602640028dfd0576002c75b81191b6a011406f8011002a06a402bc063031100560028dfd023236d406f80b71d6a0aec0d08ebf01423aec04c80151a96018c209904b1d72169c4f14015880204646da8011000a37f406f800b1d6e02dc75a82bb03423afc0e380a11d76026402b808d02d6137c75c806908221bcc76086e72076005463e411980163adc75f81c7023210040c88d4b025a23fa0c8c42508263af40c88eb8823302dc75a82bb0342028475d8099000a37f408c8d4b00c600fc07281899fea317208cc00b1d6e02dc75a82bb1d7e071c00280131d7201a408c8ebd092e462a08cc1a101423aec04c805322b9004e21784df185d002e05b8eb5057606840508ebb013200146fe805309a6033c6a58013001601a475c81031b6a038c08c84651d7a10cc492411981423aec1cd80051bfa013402983cb0f321c0c08c410388d624aa009c0a11d76026405b8eb503420aec0678d4b000a37f400980e31b6a037c23593d90de5038e20093668027028475d8099016e3ad40d082bb019e352c75f801301da037c0758ebd1b6a3ab49988ec100a21e4c3ce840704fa3ae2028c0a11d760e6c0028dfd079e15848ab8e8c8027028475d809903420aec0678d4b073600146fe84d3009a014c82586f324321c043cb904d0e420f2c2358db500a2477414190b522be3ab4009929f14663aa2067c063083e03947fa8042816f3afc0e380a11d7600146fe81c3016e125c4938ea9019e3adc02684d30736038c6a5817100c6107c07280430db61b743ca83cb08d636d404d88f71d8613640ce819f1ca238b408191c481c700146fe80cf1d6e134c75f80a11d76014c0718ec3190a23dc6da809d08d624ac0a5c0f51ca1038e0678ebf038602dc24b892701c610f425b40e39d520ad40508ebb0bd23adc760841d01c63ae4219801881c7101c2c09138819f02dc0d48ebf038602dc24b89271d52028475d8099000a37f402980e5019e104c4a78eb91d86137c15a8a391c59033e07280051bfa00fc75f81c3016e125c4938ea918ba1b6c37380cf1b6a02942ab82831d5a0b0417740cf8db63ff436c87490dba03940028dfd007e018c0e18497124e3aa41a580a11d76014c04d92b111ee164447782831d8625041538ead14661364133925b002606748b540b7800a37f40298ebd0a6e02dc6a5803f1a9102de0088db51d7a14dc0768ebf038e028475d80051bfa04b40718eb9019e3adc23280b70311033e75e8ebf002236d404d88f71d86071c09680ed0a6e038c75c80a11d760e740a58ec10876033a0c4c4651ce9052e0a59258819f0044067414ba08e1eec30f40e38136))))) (q (q (q (ReplayFast.packedGroup 6 0x2b52014c13d01e23c7c7898e391e4a026423f84d31c16058407e8e790f524c2a00bcf970b3e245c00591bd160a43c409a8033027a03c4200863108b2468c6b28f131c7210cc6538f2509a6382c0b080fd1cf21ea429b870d20b5004e8788135006600b42cf800b237a133448b8f972346195c6b293fb08660afc00988670c6204f40088f291e4638dc78882b9192e12142698e0902c2005607e8e771cbe03b46184013967e00b401991a30cae0afc22c86310b3e00440098f290536284c77640139f66264c63f400b9f2e002c09a832c8017004c1fa90fd099a00b47cb801509d2002c296832b167e25cc67a400b899a00542748519002610cc1fa90fd237a03c401a802d0066167c48b80551f2e18c459f828306560cb48d1837b027a059400580db1f3225cc153801710ce00a464b89891db6297c5028b94805313cc022875f00523bcc2698e04808b3a042698dec805303ac84540178c62116402280171c0e379470e8def0052385a022c4590c6226cc7a88e471d123d4c014c0eb0132067c9384017994e134c7208ecb1dea3d0c79e8e8300ca067c075824708fe02647b340158066195c8d14013806601547da81351085002e06481bd0b1a00e2000c001000a3afa000c0131d6e000400a842b0022028a002c00b1cda00140098eb7000200542158ebd01423aec2338db500a600446a580e9030e39442168ec110d211fc0db84a101b6137c15383d0800b014c0088d4b002a10040028dfd007e00040098eb708563af4074807d0dc61f04050910b1d75004e00a84010022352c0058e6d00a6005c36d85d30025005e0028dfd09a6014c0088d4b01423aec1cd8015007e10040058e6d0f2a3ff41e5846b1b6a061c0a5915e802b00446a58029002a3af40508ebb00020e840088d4b084a005c75f853105ce30b200bc0151d7a00446a5842500020e840508ebb000a014c26f816d05ce273200ad29500010046000943d00223af400080a11d7600146fe80531d6e01341cd841708ca134c1e587930f321e443e785f50bca005421a8ec110ce141a00ac0051bfa3adc0508ebb00223af423284d3082e30a2008cf7b0003002c73680a11d7600146fe80531d72121c0008011002a056c0448eb725921e7c7fe915f01e2444200aceb91a96104c0508ebb1d72002c73680530326004e0ca8db4802300440058e6d00023ae4200811d17f900460058e6d002236d475e8001002a03a4009401581423aec75c8f9f0f4e1b8c0058e6d002236d400080051bfa014c5208013a23a352a000c013000238b40508ebb1d72005c7cf80151d7e00146fe818508223adc7c28ec0802b38b400080150e121b9c38b804b001639b40db801b1d5200146fe80f3008a39448d5933f1d6901160058e6d000a37f404e818712c636d4756804501c2029a025ceb901423aec1ce84871c5a000400b83f1002a1c243d584570a8217fc7cf8401002600146fe80f300d202646818d051d8616242f3808b1d1a012c36181e100ae1434728405780d2028475d8099000a37f4079839d00961b0c0028dfd00963ff4373800b1cda014c0c381171b6a07f40554051867a2cba00ac0a11d763ae47168001002e3e7c200839d090e004c0028dfd01e601a40058e6d0132014c981914119923afc7288eb501163a34025801508ae1eb436281db03be3aa492a9253071206541524015813a23dc05085e50029005e0028dfd01e6028475d839d090e014c3cf87a30f563e9c22b9303228233242f28ebf1ca23ad404e88f7002b250410b9069067a1acc0fa40139c5a3ae40508ebb000a37f40298d4b007e004c00a8f9e8027352c2098eb8800338b40508ebb1d72000475b846b002636d200ac7a30f4e3e9c37180712609004e0028dfd01e6028475d8487001639b402981871ca20694202915f035a1bf2000ce2d00023af475c80131b6a00546a58439075d00560508ebb00a6069a009c00b01f500060028dfd01e6028475d8eb9073a01a40058e6d0132014c23384651b6a3adc95881871ca2069400980ef1d5a0a5c14d8ea91d1a00040ef9176802706940028dfd01e63ae40058e6d01423aec00987090e161c5c5258179054e142c75f81b71222129476182af056a3ab414b8ea8802706940028dfd00a64c12005c0530016068c00a8ebd01da14d40e78725016e005475e80171d6e014400980a11d760e841734051802a00446da801300a2018c5d240518016005475e853501da028475d848903460264029900d002a00446da80171d6e016c009809b054e0144716807b016e02d476182af00ae3ab205bc0151d7a3ae420580a11d760e7482380150fd63af205ac3a1229e0a2c25186850b4a036c26d86630272202449c808d83d60c2203dc01500163af429a80ed01423aec3dd8f9080af00540088db5002e3adc02d82b5253e3aa2028c0051bfa002c00a8ebd0a6a03b40508ebb091212c4a0e87ba802f004c00a80111b6a002c75e853501423aec02982e51749004e00580151d7a14d407680a11d7612240028dfd0802004c75b804d0736119425687bb0f2e37d2009c0171d72100400a800b1d7a14d40d180051bfa10bc0098d4a802f100400a800b1d7a068c0508ebb00a60e743f587a30e4e45e200ac01701423aec00a8eb7001612240d18099000a37f426980cf1a96014402b84051ef63ae202bc00b0a66) (ReplayFast.packedGroup 6 0x276416e802f13961834652871313e501e611282f70cf2080c29e81130b764efc8bd87410ede1ff43b3806300f2094c191831f096a163c3fa82ad0252123c0cd8945206106be8908327193627bc27a8cc68283181c92487ef0ff21db43a3876b064609540a093be835b2d7c8a1813b13fe06620d4d121064e270459c84f51651069e9a6927a834b48a45ae41959a5e399c2078e648327218c61a824b048a37c2004c0091a5a08fc69541918586282a0c4cb370681061e5d69353176106163688f54830334cc0a78de882f31c4c163893082e32e34a4f416d85ee25541a892dd047e04020b5c76b27cd0586089830c82b70c3c329863c82af41c45f141558b464d2a0a5c6731f8a20b49f688970d1104e629e85d70406170c44141358b860b6c1008914825b19ac0e288650d420b4c0fc877f16e60a72095c51b101d049e303835c814713fc05140ab8156282453f40ab81563b8452e812b14dd02ae0938a3d015628aa095c4f51361049e52e8a6f024713c400c411d8ce61322010c67700410466168888e821b019c46140e181ae0382081ca071161010e20f804281fb0f1c5a640fb8376499a078c041171503b632b86ae81d30e0c2f840e38c062af2070c0d906f1033e9218018816f0eec00c40aba48629cc05b8a811fce29e429e837b1a0e19fc50d82f70bde07e447980cf0d3a1a6451b80ab14f5033e9218a73016e2a047f38a79241e16fc529806f14b902de9218d0714a629cc33388930d2e0d4450d80cf134a0714884876f109603ac05b40cf9436490c6838a5314e629742be82f706a219dc34b866700de0714408884711a61dbc18f40c7869e0c4a061c665024d02de17b93af26d616ac7df849103464ae2013c541004d02d631193bd0a1e09b449840458c461a049aa804481574c6426a82f0814f500446f40a389f2324a050c20305b60c945dd409f9a46236a017c4b5248e3aba00ec02f003a221c10940898c1e1ed442793ae810f2dac2ba40858a9e15e203dcfed21424d22038ca871acd015e5428a1113f20824513405395fe089450d40458c4630040688681008901364a38a1a8097089400040459aaa09e443b40359656048a016c0ad054100a6335808680430b6c1a892da802f49243fc876b0616193418a40138042005c0098a7316822b940ff93e91759004e010801711e6004c54793e91539004e00b8021005223cc10a82f3005a2c244a38012805b005c01093ac8053172450d4021802e31ec10a87a1249a0cac57e80210c124fbc1048a6080430bcc53689b514e5005e1798845042a06c4009c32b1d2d004618a874c801719342f740099a52392c1228e4c800b3e5c00280bf0012027c04d82a310d2026c04f92b7004222d2004c005001202142bd8575085e1b844c04009800a0d642bd40058b3e245c02a802d085e001404f80c9019603349ff8f030c72221c4cf8bc3001218dc5b894570cc20bd432d834b09d613940928519001623b448e89988013032c3418b210c6d0016016856f07a610bc87880050b3e245c7cb83d514b607a400485f90026004400acb352289004e0f485f9080210e421781eb0026005c43381f9002a2d2c9f48a62802f219ca218a43217251841ad40138bf24ac402a859f19ce004c22c801702ce41bc014401788b2339c2cf801702ca055c014c4e722763b340148f28802f206422c8ce728862c9400b8ecd2276118c27390d900220a440af83930696211c67840178052005a009c59f0d064f2c01a80130332338c3c08010802701542cf906f002500d62cf81570027139c59a8010801300b41e9800514b64ac41ea81e90ade10bc2cf8917002623dc17082cf09ce18e4004881d2222319c43c4013805a43c41e9800514b60f540f481eb0ade10bc2cf89171f2e0d0401a815f09ce011400984a5187e18c2022c4e70a3218345928ce7199a0114148804c808b339c9e58659097e014a01ac035000a00b41ea81eb03d2167c3068f9707a6296c2b789170096339c02286832796196435d84bf0a32014e6758c7f077e32fa022c1e90089013647c8cf0809707ac0f48341008a004e9e5865913ba510c0094045801218c406c8b6d072900d62cf802d07a6001452d842f122e3e5c0088aa715a500461798b050656339c42280111dd6161c774402d8b3e245c0168055005e027c781899f2346197c5b88636805b001402a8572802b510c3388b42800b00142b7859f122e3e5c00a90f0802f012c7a68e1f102e376200ac11f0029002e0058010802b10bc09a84e7027a20fc21c80350b3e01cc86685b9002e43f400a8035099a42fc32d810d219a19b407881f9031e18c4766804510ce1a243ff88310e8a00b4025ced71ea6162c7a4402d9d9a026440a80ed005a012c6dd825508ce14dc527404b8572162c5178e42805b3d3476d8e1f1c8e00b46ec40458c6211640148e891e9a3b6c70f8e471ea63764243802d873a089a014cc7f0052119c5de8dbd14fd005e217801680533b642c38f4a802f18c4008800b002b339c5218a470027219c638400b9e2e2f12002c59f001646f40098b0521e204d401684cd122e3e5c00b84770d062cfc27490bf000a3ecc29689a708660a9c0148f231e223c7423f8465002a434c70484d318c5005671b813d002a05aa014c2a7160a339c653858300520b3c00d82c303020a840ca8cd3105e)) (q (ReplayFast.packedGroup 6 0xedc88389168173246c05c8003017b151c4c540b990561d8c46788f100064fb4048c1f9017d014604a80991182487c462403385ee024c04b82db03fe0302006c6670de1000e4d1822712e2000c04a80990d3601443358033113a237400688e080a31a6c04a8099113222ec460860b045500ce001869b0066228c49d860b005221fa019c66b0d36025404c921f0fae1f6c7e2883b115e511c305887a801b182c9dc40038132024c04b800300a202440978dbf10be00349bf93f318062d5407d80330216444c140400d82f2000c097885f0126026404b8dbf001a15546e7400d813204bc0498003031e3754028885f0306369c0488dd319ee003405e80b9017602543528921122625dc4a68969069a1304099889509f5063e0bc8051000604bc42f818301220264049871d1b9e139c04c809310be060c6d380971b7e0fdc05880bd0132024c2be85af045236da0bcc051000604bc04880930132025c6df80d910be035c7ad80330502042c93181790be64e1a0bcc85f03063e4c2fb412f8122014409780d901ae516c24f8375045e02449f980510006025404c80931b5e36c46d586a504cd04be59584ed274e0246001867f0122035c0de81c10dfe217a048c0510006024424e892d219a029c29740918cfe026404980971b7e217c7ad926326d200cc33180910a5e22cc2f981788123024c04c80971b7e036425284a1084604bc4ca40518006024c04c818f012e36fc137827310be01446e7817d04d602440ca89a904ba246a0cac56901b5063e0c782730419063e00185ad02fa06540c7820d925a08b20cac0fb032a516c656419588be283c3d2867b1251063e0f9802b194a40044d5412f9ba208dc6db4003800604bc04a8097032a063c49f8905066e23120c7c09501321a6c0c7921e832b025404b893b12020cdc460418f8cce1f6c0c7943f1175063e3ee877f0fb6199c912943f11f904be0018095013204bc484896b119248943be87db243e255a097c0030462063c14180950132154410689070a9a280c134829906324d1c2ed8f85097a48fc65d8d2f032a399c729812f1c9d09a62a8820d0a9a19ec8c789230369083633d80950132025ca2e88b31cb1000e118818f015a0a0c058800f000602ec04880950132025c138945d1cb20a6414b82691c9e466c72d855d047a394c11f820d0e624de2134c091031e08c40568271012a026404b933b04d225ac28a898484d30244056826904e348cc1398307068a0db404f42698cce025404c80972676517467d883927061f4c4ad921f12d9099e489897712d2487c3ee877f244a235a118c095013225fc48d89a912e248bc28d87db10a208c212ec35111e108c69b588f0845f060c276867f25d613bc50780d7264508b62ce84608457504490f4227803e268a10dc60b15d5085e10d8c93042e157427b886c843713f410b855d10d9085e10b8c4b0c0e313456e90b8842f2c142ae875d042e31dc649821b078a2dec63593f10d36319210dce331995085e582875d042e13cc303855d0d0e2afc638869b1911085e34380fd0d0e1574582875d1f62085c9c88c710d36293210bcc611a161b4c17b86730d3e19949f486890abe20ac41184c118d1082614181fd8d0e004a0fac1b9043107b66728a0083c342a415241b9806e156c0dc41d5843207b40dcc271036906de01c8939273d06d62fc8a970bf906c64798ae4835f090475141ad9aa614dc69a415782ae2ce20d4c30b01f9066e46381768327018402a8440830f319c341897d002a18ac4d341818a8e14020adcd811daa091477c40af99b24d4414e401f803e02aa02dc3dd00b60a92029c053168d028e66b8225175901e611e9371076901de2668aa4805f104c00c401f805e007a008c203002100be7f3801922420c9c017807709e2279203bcfe709fe0062017c0a313d9007e00f9121064e00bc00c89f109f2327a017c02f0cfe1a342df9121064e490c5d889f119ae327c68c820302261a3c636402f968e448419389c11fce006427c8b28803f00bc0d4857d22420c9c33f818700ee07fc0ad801f27860f6c0cd8b19228613a200fc57d0cfe40d434685df003e01e438d84eb09d2198c58c83a11fda500418c817680f344842be868d0bbe0c9c5af8199224601e4057839120ce2cfc0c9814d030102be86281ac803f44842be867f206a0c9c34685df070e0e2c0ea808f00f206bc09d885d003e3ef459f80af0632064c13f814f1a1d06be0ea9121070e19fc38d8a7d09d613a433191f3163235440bb940082b700bc2be9121064e19fc34685df0cba023c0ad823926963eec2bc419b81ae43141ff8a64830f4484193867f0d1a15f42ef85510472023c0adc0790283028c00c4079803212f460f8079044a271a03cc0190afa228460483e105161cdc76c923113e501de89083271372006427c8ace805f06a4890832706f600bc7cb85bf0bb601dc54e8acf15ca01e44dc412985ee19e43b687fb16f20c8c2c784bf024a1dd203bd1210b7e0c9c0ff857d00ee2e444e388b9030d01de0ff8679044a511c03b87670fea1d149a98255029227ba017c1a922420c9c1bd8f970b7e176c0d782030a7a0504017834b0252080c33c82f7044a435a0a0c20313ca2e44630867905ee08940a0402f840614f40178129938e342c5c18113249222040ad402f84060a0c2be80792672) (ReplayFast.packedGroup 6 0x330402880cf0c0e31a2028c6970cd60142067ccb501da033c65784f11911047617b83510ec903ee56c80aa81ef01a42c740ed81f632fa006c6070d2e33bc0b5800c80f715348c781b50746116c011807b063102461e0801880a3014404840e984022d8a070c7870fca083411380670639030e35186c10d0e03f45f3862104122eb460c8b05018615f454d40d981d6068c0ca40c38cde179466b855301b203848c280d30ef61dfc3bc877110a61e2c59d811d0d523f941c082ab028603cc06140e18bca096c2fc860d17023f0c27140d98cde4b6c4f0877725ba12440ef875281871244115409f89a618fa04dd3e91689025666e860f19c1024640886a1109608b2028c6670d421dac408884b0ede19d429e8c73275e21bc1a88b15221211b407b86170c2a04fc1154045a09a425a018c54d0d0e02fc2f08268802301144364005800a00c40288687002602fc0fc8b05012230ac2df86a301d200442f040918a9a46f49a3808715a62cfc8508be90c524aea028cb050bca00143438283005609cc28780470f4a0a8c95985dd15360cac4588ee31b9a000415881e3230e35c402a81d4808f026c056827102fe05f404f4031960a011c0188091017e06e481181f901d21a1c51489af0d1220ac3b180508123085c5ef82170d0e2c1461c875d131a02543ec8c7680631a1c0028013018616fc06c8689012200c206ccb050d0e19cc4d78acd1a2e245a018c68710561d8c0ab84f30061030e58280470d0646f49a38ac725222952023cb050d0618ac02388911a81025610b8c12808f0014582862b03fa03641368cd0808b13dc133403181fa4fa45c8401b843e1a7c09c4015844a02aa002c015017e006c04a8015008a083c108859f0116245c00284350c6e15b441f830912c200e200dc683012a0054022801b00620e141c48047041e0844061889b0c6e05bc12f850281870da41b38973134e192c5934031802a02fc00d8045110e061c02280150422083c443836906ce1a0c04a8b2f05422444325852b164d006e3438a9f008a0bac34186b90d7609fc00a80951d66269c31c801b013a00c4434890f02a62e9c12f813709764cac2b88402812b0d94a2b80450d0e1a0c759827f12e62a7a022c045002a02fc2bb8fed14aa27740fc80c3012a300451140c3a886219c34380c31621025605f81f910ce0252022c683002a02fc0bb84d5008a1534343836504fe51441af8fed153e0cb403d81b50716455c86289790242021c0cc85e1067e135c0c9405b8d0e0142008c40100221a6c04a401590d6215c0c08683002a03841b2896700b503860eb8d37030a0e4202dc0e112dd005602d801501da1a1c4b38391071e25cc45f827f050a05ec140852511624c040f0427f8d76129435c41e18cb61a0442485dd033244b420640ed83c2259c1c889730c5215ac35c80ed0d79078634381d7065a0e3413f817a802b005402dc1d7030100564b3896f03c20a141b2868702f622c498080150d6218bc25185dd087e016a142c29b02f507864b3896f06ca0d9c2a3828503320a040f0838502f622c40fc805d16b60754433846113262df49f48b1c83c30a8415281e1202e01742b58038850b0d945aa8281a69a05ea13fc94b0d061d6202dc86d192a2b1ca06805a830b259c4b9405180a20f1a040c2db030a020213ed2dd15f109ee69f909a845b4ebc9b5849106a20bdc3c7876b0daa0dfc1c093ed1f7e03ac0d1822c84f3153491487b3126109ae04588e70af509a604390a08187030c320864d20a5099e27e8c928007000c8bb425d80061b32078c00301e108de001900c8463000c87f422f80064042116c003257108ae0019308844f000c8ce420d80061bea0e5c0030de506f600187ec8353000c825419b80061b120cac0031ecd063e0019030815f4d2c05741838cfe132c2754179904a30920b8c44b23ad052e14783bd11c904ce304831482171a8c085412f8cf605c2085ccaf191213c4008ccc101f632fc00c8011039632d2008c10b197218043e58b33241e16fc0088a668217042c097400b8d3e002a097cb33196e14f433d8f970b7e299c1018b9b05ee175c11285ef0ec21a7c094410b8bb216ca07dcc8909e632ba05ec19b12b902ee1f0923081730ea41d885bc8163101400c40998aea2e4c2f040978bba17842b88440812b31c468893e914b1014631081a880670d94139935b194a0d140de8d22801f147c30a8988800702ac01989a9000602e4028882b11e219cc34485cf0b9602f439989950aa6003c425878b275e020430692290bf2227c07d88aa806702f405c800300a220ac3998995001e143c1e388af006623c2007c90d119e025c05c88f11eae1dec7e280030eee014441586730d121dbc65982470162003c05d809527ae4fbc7d74095812e000c05c88f11eae1dec0a58051105619cc34487770ede32cc123888880a3014449d8051013202543ea921f127d024e16d80aa80a3000c0858051012602fc4c540938ec61d540fc809311324fb444e4051813202543ea812f243e04cc0fc80508267000c05f896a80a31de43b180bd00a24fb491288eb00562362028c7d500a104be3b1800312ae02fc0fc88c127da2382049c093012e0a4a085c217000502f658280028173000c48d80bd000602e40bd891a81f7336448b40b9815602e4001897f09fa1ccc00c89950183))) (q (q (ReplayFast.packedGroup 6 0x4b404a40c59eda0314356860d276a00d205cc4d702ad00a601680290155009e05580270402014434d80ad005a00a601480fc813b1a6c41d87db013902b60138010813b14ec32186ea8133048c0384027813202741b2834b0066009c0288001032606e408386990cce18044de8298813b02648f9809d04b6009c00081dd006502760138001006614fc3008099068a0d040b980510cb61aec35c85190c1a144c04e40338132009c01a8181008e252c3d28033215a0bc41b58266813301440608697004e00043338099015a09cc91983450cbe0d2c914810703fa183409540ad806a02640608107005a064c228851b004e000429f86670cee02b432982f512be0d0c3ed834b10a22fc204cc107004e000433380c102e603f404c80350a7e146c34b802d00e219dc17b84c11f9232c2056c19308a20e7c2608070813303f406081730d2e009c0fe80ad194a183404c40ad804e07f406081730002199c1a5818e813b013c0da40998d4e0612018c51b020d009e028809901fa00ac02d8031013a097c3358035041207d4013409d8d0a08240fa8631017100c606589d50196081c0188209013200ac01a80ad07660272056c207097a00d40c9807108a202dc79d80ad1462117a065c03104be082205cc4bd040e15f42f0828d1ea500c601580990afa07d407e866b006a016c013c193018211440138031283502b622893a91e76117c24f80b8813b064c22880e30f621f4c0608107273a01c204cc09900a21a0c150945081330cac06580510542027407e866b005600d404c80d703a20a74152825b015a036c1048b870325036e3408f0b0c5e1cbc8b893b08133032c06d80990549036e02882a101960624015845f013a02b425c80db02fa0db449b808507a6081c1488f1a8133032c02882a10312229c137802b013a03f401a805b05a609840e2834b06861aec0bf86570d0202620e2c699038a06e2130c26f01960144150809d0cbe0c1c19c82610131062683c836b053a0624161865b0d7d032e07e802b006a016c0fc869927c600b2025c04b0059027604e80cb110e3ee417842a18a3203f4335802b006a064c14cd27500e10a4e06b80cd0ac50a46790850b1cb90a3e000820301f90a3613f80aa851700bc43842899246117203ec40100f90a1e20083e880330f9400c4285882a0062140c411003109fe2e3801884ef0f0c00c427588420062138c41d00310976214801881df03bc12e406b8cce01aa134c6791f9d000e032800284bb121412e40d581aa090a133d457115103c607380f0804f150433a8697004e1144260880d08ea4eac40542598cea082211bc3bd003108d61d583fe845b0eac58c422787564afa10fcb390b322f8a10dc4ab003100060008cde842f00044fa42098002339a103c00111c508060008ccc83fb00045a941f5800211620f9c001179507860008c108373000461141b58002318a0c9c00118fd05ee0008b0a82a70004541413780022bd2083c00119a5030e0008c268183000467840bf80022fda04bc001195502560008bf2810700045ed407b80022d4203ac001147d01c60008ca680b700045fc4035800233aa016c001177900460008af0801f0cf49e24005812a335a000c03500020dec514801100b607cc1e38035000a518405f81f9050602ac47a8943105620c43b1874520e22fac5fa890b17c62d740078225167601d412a82ad02a5000605580010b8a001401a81f3017e23d4415876300590006582805b03e6153401a80bf020e1a1c1958001000a291414c829500220dc4055821714d601c47738dc5048e3c1c2f08571087a10d477f8f05079a3c0202dc05b000a00d4a308011015601ec04180c105a9020e0028011217232441b7407b800a00d463c8ce9043642e202dc035145100b60fc805b002300145828011005a02fc343802b27fe153401a807b04ee09d47f68b3f21420f540418055046a48c420489fd0946025a016c201160a09cc01a80ab0d0e28742ee88f510621d140618361026e00b40fa413783f209cc14185e505a60bac14d825304b21e141c2898f1dc5030e3438035143a085c47a88291eb220cc2ee80af01560cac0da893d175900c628d8c928023004401a8b050d0e153401581fd006217844db8d41010e0b3c4ba40c19a2223ec221409b85b62da203ac5c5044a4254399403584122c1401a82730aa61f8c0608217026e1a141fc8075060a12e404d81930431026e582817b03a900d6061817b160a030410b813710b2154c34381b903c21a141fc82070bc616fc30686250c4e026c7ae89890696146401a84e70bfa44045dc409b960a030410b81370186154c0dc81e1040e16fc0bd81f9000a026a0f0c55319b2408c31385f88187030400282170d82087c30681e101860dca10fc685160a154c2fc8cd90182085c09b83f90b7901d633187e3165601d2104c0c104031a1c42b801283fb3fb405f40c1910a030405f41f3842e27220f0c21719c1075639c829c818f3d6406341b597522cf460a822d19b5026e04d8bae832b1e2c3c487d51eb24f34288418f8d2e146c4e288390c8a14720c2c66b1071060602381f282df05946ed416b848a02aa0abc527088200620a9c35701ce063a0a1c69b00a104e6a2380aa826f312400c410b846e03b628d8050819f03ac0ca405180a2007c0764051981a2ccc5cd80cf0216) (ReplayFast.packedGroup 6 0x1c247fe934f1e5610bc0c1875a807f0004007807b1c1a009c9218b2909a63cac21d842d013a060c9804027803e003c03d804f004e05742db81b3138221743878e0d029e35d2013c00f00f62ce407680950d46013c7068e7b1e6207040a689c102be35d403180e5007e009c730819d01ea045c29786fd0e0211f425084a5093a1e740d48f2d1e6a3cbc30b8d3c804f137c98f8f2d250e3cba007c01f009e003c3518633059632b40df892712520dc4092834b1672012c0af802701860d1c17a80ed0a5e247402240c38d4605cc028851b05fa14bc022c15b1421009e00f804f001e1a8c1b881bf0096057c8b98633059632b44948b39142a027c299802702b5003e03d8b390186003c00f800102e60d2c3518cad15f2014428d802717e2212c3ea867f09d212fc288400f803e06ec351800f02e60d2c062813d06e232b41bb832f00a20a9c165851b004e0bf40ca8e191c8a3b547728af714224fe459181e3008a1c22062c4f5138102f600f80bc818701ec59c80c31382031c02886a30a36009c06240c7803e2ae48f281ec818b007c70c8e45027e43dc74340c3803e2ce4351813d06e232b419780510a36009c062407b80a2007c59c851b00f61a8c65680c3018e249a061c01f00f61a8c02780c113820dc459c851b018632b40b283470cc2196c95a80c7125214bc0ad80aa818f007c061807b0d46013c0608371065e429c0e180c59c8a497473440c3803e1a8c03d804f01822704656837102ca2ce419d800f0376246449482cb00a2062c28d852f1b02375c77c815b17ca3b92060c01f018101ee00f807b018304f405ec329009d01ee000804f1382030c03d8b39024603040b281630d4602f42ec80c500a601e473740c580022ce402789c1018601ec09186a302ca030405e85d902b2031403c80531c5d02f600f8449088e017c1d08025102602f2062c9c1018603040008b39009e270403d81230bb21a2c0b2816302b201e406280c70192014c0d640c98342039402186d90dbe1c1c39392a306a20732063cec9062e2bfa062c0010bb610b408483a481872704060804f02b205946ba8e3b018602b479980c5005e1bbc7968f2b024245c2062c001013a176c02e8215116208644a5807081870cbc59c8a151422497417e8050818302ac00f804f02c62ce43878e7d0a3205946ba80ad1e660234750809d0496048c13e8c06811b000434584af01fe023433180b9017f15c41d240ad9aea09741288249013a3bbc7f88ec4813f39bc69c82451ce502766ba80011d42092c120824f1dde3b1479985d926a102660a8814f1bd5025e7cb8000812b2bfc1a88083803e2c2203dc01f180e0d4457c407584062d3a038c93904de0d0202dc9070001013e890800080671cec5a4401f803e0002016c0010bb21b1a014c6c10b86285a009c6670d4220e44dd877f018d003611b800c8023411c3a8400180220a0c03886690002004c06080ad012a041c016872b00a10046000801301821a5c01480108003080402880fd000200cc04a819303fa013c060807100b60be4083851b09ea085c0eb80750f8e043c03d907103f24d1c18c802d06aa24740918125087605a203dc04f0182041c28d87611eb218ec0164075876611a418c91d703f22a62019c05b0bca00ca013c1c30a5d004e03a88a5030e01d4009802680eb03f4013804f0d3a19ac350878f107241540dc80750022009c07e82f9009e1a7448181f9277600b203ac02701fa0be4027869d12061a4c0164027804e0252027c00100b622940c3404b92ca041409d403585ee19dc1d340319a42386c1428e12802703f417c866b00b600d4452805100e21a0c260802d10b6082460089a70d6e18b44be4001804e00c4000868303fa016c0dc80131a82463c3148288802700c4000820100b609b412d8027012a22940fe80fd0026012c1a58683134e1aea025c68300a2034c8c2877b0efa1de47e287db0f1641c41c081f9038e01c418c9347021e044c8eb8217089648c46a88a711f0a05a2000c0310326181c0008603006a1534009802700a203f410080c100e206e404a8a45069e0be412d918515761df430687db02e217da018c19300a21a6c59288390fa6004c013804f010613044f480350062030c03a817b03e6078417c8865013a19540fc828f024619d4025403180a22c940098193009e009c0188095069e0302018c69b0d421e3c018837f017e01ec0a982db025a04da041c193164a004c01380510106301c04b834f0061013e0388051032603f404c8b250026009c083804f02e61a6c3f481c7012a18fc04f810f10ea11ea04cc19300a21a6c59288390fa6004c03891d708ca03f404c8161042d0266028869b164a20e43e98013032601c48eb844b13d200d423284270132229431586290d961f0c577810f009e05cc341895103322444538871e813317dc918853b0e9e0002025c72f041100c635582590d3620e47ac86ab0c8a0312009c051002600c406040138a321a0c35b801303fa016c06882090656046402580aa8027146434186bb06962c94028869b0d421e3c08380990026085c06481c9180d032627a8216813302640834013804e1a0c06a86b70d76004c00082430192035c53882e103a629a4595871f1f260fcc1fc84cd02420adc01c8635041e33b2009c0510d361a0c35d834b004e15740dc801301fa)) (q (ReplayFast.packedGroup 6 0x23e33d800080ff007c603407d803e0dc203dc01f183101d600f82f080e7007c6104071803e3072030c5d5000101662ec80008097007c5b24049803e2da2021c01f05e5010600f8328807f176c000403d8d22000201dc01f155500de00f8c0e8063007c5e44027808a4df46a28d63049a360c01880010bb208f40cb829e8047360c6a982471ac5004604b8011000e008c000801f0bb2176c027868b065204f40ac8163006e3ac473782f301ca00ec9698027008201f436d86e701ca065c141803e8077007c75882f30506039401d829b1b7200f4939807c8077007c75882f301ca42b4013804100fa1b6436d87490dce010c8d3803a80870a0c14b803f814a36e201dcec50cc20a0c755834103be098c9918e54806f00042ec85db009e1a2c031935126fa08f416890350a4208ec74d8e310bda3bec153804110c201f436c81bd2432124477b844f1df1009e74893511d35008e01180010bb2014a011c001003e02ac2ec8023183a08945b440238002001c00880ab0482176c2dd878b0bb20c443b387f50046007c4cb804f06522ec40ac837f10e60d2c18b8beb1c56048490888b100e20852011c001004609042ed85bf044a344c9244023800217642ed80a2802305ac00380110046017c01380ab000200dc128824b116e3a9a013c0010022009c05540238022008c0558001004f09441258ea71d22176411c4023802201cc003804f098e058c0ab80ab04963a447518e6b0466388c752401180e6001c0278011008a48440d3937d02c63b2473781570466137476a40118002001c02782d30022007476b8103248601741ef401d80021a2c6ee81eb017d004600081e726fa15bc9a5867d01fe00741ea40078002008c04b85db0bb200fc0248e03000e004469080ab048a37fc11e87e08023000400380270046025c2ed8804800f00040038e150092380c0138023012e013c3458f9b03ce07a46ff8e0100ce00ec6908435087643f442a8e131c2237ac70c8fd501d6068c24680108077009c0f3804b1bfd001e0248e03004e0184690800703ce05ac6ff40078002008c04b85db004e0184690934d0092380c073844b007e0a0c027821924be00ec02c8e11000e509c41386e90dba010c03f807d1bd609140a48dff10363782030c001004e008c04b85db00aa08640008023012e10d4709848700ea41340248e03004e167c6ff82ab00c200fc14185d903b607a47008265146617943188e1c80eb008c04b84351c2610eca028e1080c300040138023012e17642ed804f0d16252c458934d00c237fc0258d21086a10ec2d48e131c22023c3cf8fd51c32215470a807b0dca1d2403a408f8002009c01180970bb617640308dff0096348402a821903d238040ed88b1269a013c345894b0b52012470182ab007e0a0c82686e704ca179403d8e1528b651244f5407b80020124701804f004e008c04b85d900c237fc0258d2121fa37ac07584351c2610ec7088399055600fc141848723fe001c891910d027a37840cf8c43050d01d600080491c06008c04b85d9004e01846ff82ab0bb6012c69080550432076c01f828303d2380484b832f04ca179402790fd1bd603ac21d8e11086a384c458934d0d16252c2d4879d1faa38649b494491bce38540ce8487021901861668000809701240b58e028093000400f804b0002007c0138023012e17649598dff007e0a542ed90ef1c3a22c40248d21086a0bc402a8e13058225d42c58a6b1c19012600f8027007e0a6c003802308320374024807d027a076404c4049803e000401180970bb6009c45885d921de38749598dff007e0a5470081e303a20a0c36c87490fbe28cc2f284631c29009e00f80011bf2012470180ab004e012e0c882f0804f380c0138075003e000401180970bb243bc70e80270bb6336c00293171bfe09042c58d21086a384a013c001003e008c04b81d1215a00fc14185d90bb61a8c01390ef0406387400285e5262e37fc1208d21086a0bc470989330582162c7008e0d182a0d4413d4049815600041698df9007e008c04b85d9009e092c11f8d211bfe10d421d823d1c263844700829f05521bdc891910d1bd604f46f080eb12b2067c18d8e1c807f007c0008023012e176c1798e0314da08544798df88063007c5368203128e17ea011c0311c3600fc709802f1a423e14011403f803e008c0188e1b1f0a3484024803f0df237e4055824b03a2380a024c0010062386c2ea83d7004738443778d211f0e008c70180311c3638443778d210162384c0f88dff00aa37e411f80aa8047007c708804f0062386c3778d2126ce001c02480b11c2607c46ff8067011e022c22a883702be43bc6f580231bc238740cf80df0572012c17982f1058238342be83fd1432118c114848b1c29012e00f800707c20ffc58c8c3b10fa0bb41418734806300c41388e10806316fc03d804b1c0600c44738d21225601846fc824f015501ee1408e12809709c470880ab04a250f469040318002007c018867d0a96012c87785b48097007c8434045a4860002018c001248609ac00f8e1b1a4200c413a8e1103a2453201fc6ef005e38448ea8e12804f0254007c0ab1672003c03d8e0d004e38ec06080f3007e048c57c811b0dfa1c1c64585b10a72491440f403f8002003c03d8e0d004e38ec06089c1009e03cc921803f1e6602b40b38e7b1916) (q (ReplayFast.packedGroup 6 0xf84145400f8012001402280ab0f062d02004c0050c1e18340048b4906a22a3c3d780151682003c055401586a215f4351855d0156014c11c85c31d8e00a44d0807c80130014307860d001202ac1a88b491682003e6a0854d151e096c9148b0309c2247c9bd4009815614f42df83510cea0894004806500d22b6a004c009044a0d4400780150639006601487e0802b199c29e801505fe0c0c18082250b7e0d4430a86170cea00642c788030f1e0dfc1c081470455006609285bf07c6139c28c805111a24b749b5819f04560b7c425884d028a072c3ea874304aa1c5c10292770446145a007c6670a7a002400a8303060208942df8351000a183c30a86170cea15f43b787730daa1dc43f8880110a61e34516936b06fe0e0416f81a3041a0fb43d3805100d61cfc077800f004e0064117820504ee159a013c5bf050e10f421b83990ace092c6a7823d1ab1005633a869710461dbc55740098a7a00f41a886150c2e19d425f86530012089455781010ee6146440093db1459002632985bf06a219d400483210ee6013c400806701ed002625f803d00ca049483b805c800b185430b86750d2e19ac17b80050a7a002404b85bf007a00541a8804100ce08940278b15024a017402d85190f16208c25f84e8802b001400a801b0155005603f8097007a16fc00480050a7a183c34b860d002a162c0948761099e21ba00ac5bf0a7a0bdc33a86a3002a163c40186d5004e0c7a018c17527d9009e1a580730076329407240098bd60016004807b00120014307860d00e648c422581390ec21f4c3b680ab04d201fc35291d700a100261a8800505ee03ea002c2f70c1e185430b857d0d4618340558225017a04f4018835102da2abc01a876f0ee2068c3b187790f1a4fb41bf81f903f60b7c078824d0012035c0028987010a2f9a002c60d00be0012004c2df05a605b41a880350346223428c80bd027a0024456810a801301d4197802b00f2266c14e82a503961c5c88b808d067a00240138e56811b35340138ec680eb1a8c03e807513362fbc042c3ed26f501d605e854d180a4d1c18c8d4d007e32ec00384e680631a8c03d807300763504015825b01ca00c48c2891f04d1017e98c8ca5245209cc06f865f15a1016e1c0805b06fd017646892dd00b7067c067404f8daa1dc4429878d1fae0e0406c837e808314f417b83510cea00d418f810103461dbc3b987710ec620043c685d70b1e0dfc03480ce807b0264027402f8c92002a016c453036100a606880de804f00fc9b34025990e0d7429e8b46804733540918ca8800f02540af803c8007001c001401d97c62ce43e38c9280231c3c5a7400781621bbc6b040039abe00bc7784001817a000c0118b39009e0004003816f012e02640558159027a055c0088c93003a03b42ef82f52196323402880850a3208b426081f9065e0c3c3b087690fa61f142888aef24ba009a00ec04f02de055c649809900c2166c2d1914501724b4c00e8091198d008e000804f000e05bc04b80990006055c01186ef02c634e42998d81017200a40ac8027015600940308c9b25a608dc6a28203163500960278097013204f4116832f0049008e0038001009e05bc04b81631cfe14cc79f81591c7a02ac09e80110046013c06d808d003900a60008122804b49740c68d3080230004027800702de000c0ab801100b6031404c8141008205640b1811f024200942b2822d046a0eac2bc80cd01aa0a4c52d81f902aa027c0ad8b77288614cc51a8b38804b013c0b7832f031a0094013925d0dde34c2013c6ef1a4d009671e8023865e49740c68e628023000c0278007000205bc008807d00463cac05281230191008e03e80230dde35d2011c0a5012202fa008c007009e00040b780c50132000c0ab85df0b2a166c008401d9af206bc7644011809e010400380ff024200940c684ed0bee05dc1fd81b68007001c000804f0082056402f917101c62ffa000c0ab000e013c8968003004e001c008801d0052000403a401d9aa60cbc022804f0046358c11f8d4500ba4844458934d1296085400e81b703b607a46bc818b1ab61bb468a4029809e025c020801101aa01647bf8d85008603440138d530006001c027815901be349c6ba8ca5062e2efc5878bb68007009c0038011008a013c04d8d53017a04f40ac81631a4e34e4047807d1aea029418b80c30006360c014802d0159000e03e8d75062e011405f819f00b203540218f7f015a0a0c6c282210b1635f42168d7907920f141dc813100061c2407c86e71a6202a40c58d14818701f46ba8d6306fa0122047c0110136013c0038027017a058c69c81591a4e354c022809d0146023c6b1938f047e35140468d81245614cc294834b01f2087a047c08f009e034406980c31aea023418b8d4500a6080c5d6409b800e44b40274027800e013c89680070022009c0519350803f007c04d4029803e00a2000c191000103d600f81d481e7007c13c800081db04bc000400b80160002072c01f02f1038e0c18000816b000400f80b481bf007c49440dd8aa2000206dc001003e0af206bc01f14d9035600f81d081a7007c8d340d1803e42b2065c01f1321032600f86ce818f007c39c40c5803e0ba2061c01f048502fe00f86c0815b007c53540a5803e28ea012c01f0049028e7f38000813b483c00040998d16000204ac67f0001) (ReplayFast.packedGroup 6 0x2405180010016001c0028002801700040068cd719d2001c04e80ab0b7e002c0938c78800b00340558cd7000a2ec2006c0450013002404b80610002327c0918cca8013050c00480ab0006001c0068ce1175a17340b6400d800e000c04b80ab001216fc1ae86070c3a00145c140098022025c05585bf000e0034004800f26760d72007c0970156001c2df835d016a3112004c0090246331a006c01101560024003800b001a003c05a81231115003e34c8cdc801b001c055800b0d32003405a8cdc801b000c4fd8215008633f2005c6490406002a004c011000e002464d809d0b7e02ac101802f133a080c0998ca3016a2b3a004cca91936001c0558203001a3182001c0010006025c02c80708007004c03f40018012000403d800100fe011400940018156005400180450046003c00a801700a2000464984c10032001c17b866b003600ac0598cce803700640558015008a02f400b82250002324c05b80510982001c34d897b0cf20bdc09e866b17c600741a6873d066a3b4c08a8111074e0b7c627876f039e208c39285430a8a066a000c019000e003c0558015017a15f40578017008a0894028869b097a03740658097007a16fc10d8001021e048c00d854d01e600ac3158c6717b2089c0538951069a01dc76287570071006e396801f1945006600a80450c9e31ba00bc015008a005a001c0970b7e0114001801780322e4200ac0ab0012005404b85bf002d00560048cc70012326c00380ab001e00545d68097007a16fc112801b2676337434c801f8a8204a40c2401b85ee025c2df80510036007c43793ed022a04440fd82250cf2261c63a8be7069a1cf419a8ed3074e0b6416f819d0ede14cc22687d523ad007e3b0876d1da62f9a00dc181008e07e43d293ed05a60d8a00cc1231745005e0018bac802b00246704013824600da007c0ab0012001c04b85bf002600541128a89006e01fc007807a802b00245c88bad001e2e8a009c00915ca2b3c570800f808a048a004c007001202ac10185c31a1a005a004c00f0156170c0048bbf0d2e00d2007c0ab0b86002429e80070406002c0074009800e02f409e80ab0a7a170c10180310036130c26282250406170c33c82f70a7a0f2426893bf22f616ec3b080630e821dbc3fe825304d243841918231096a28b4073870b0356079424784d8800f001c05540038006089400440118bbe025a004c3510031001e0048007013a004459c4007969e00545478097002601840418aff000e2d1a00ac097002a004a00cd3af09c621343288352802b2d3c57f80610b7e020c5a38089169200ac00a401380122d02008cb41007e2892004cb2900121ad4021855d042a020c02680970b7e00b467e8b39004a028c091400980320024594809700062d1c051809101061a5c2df855d0b261cec5a4801f00262c0a004cb2900321a8c34b80970b7e199c2ae80210022002405180910b261fda004c0190d4600840088b03168e002457f402196521a5c04b85bf00422d1c0378b1e80432ca434b80970b7e028c0488033012e16fc139855301ea07e43698fa0803f18340018d01168d006604b801900b2007c2df855d168e164c0a18c9c803f287c59440198296157404b85df0b7e2d3c05a8032802b2d3c0088b4715fe014c581800305fe138a004c5c30a7a0872003c00300410016101892f06a2000c17b85d7040605b43b0811d283e12443b681a3055e03ac7df80e1048e168430d4003800a0024001803f175a183c5db804901560054351860d15fe080c0038b5d00322a740218215003e165c09a40198f5e09cc00c8ca4800f342c3a54003802a001c00480050c1e15f43068027176e02ac615854d0006031c1454027a306002200ac60d0afa183c0028009004e16fc34b80ab002a2eb2003c0090b7e0014307857d0c1a001c0138bad0d2e00d45c84027807e02ec5db4007815600a40038009000a183c2be80270bbe07e45db88e70631009e0038009000a183c351802700922edc6158aff03fe2a74015807d16ba0d3c0204027800e00143078027000e07e4002857d0d46183401d804b00ae1ebc02f823900fa2d64020403b800e07e400286a30406015c2be860d0f5e017c11c807d00220102014c0070012001401f80ab175a080c57f400780120014307860d000e00a401f8bb70076015410587af043100ee0028009000e00a401f8bad0a7a183c5db8049015616fc306803b0766159c3fc874701d22a743d7925e807700140048007005200fc5d6857d269601b45c883c5170500a6306857d0c1e001400480038116012405585df176e15b42b88d4104b640a40f480290006084416d8a9c800f030400485bf000a183c30a86170afa1a8c30689c7009e00fc055804915fe2edc5d680a1153a1ebc02f823900fa2d7401d89e110422e641a7800701d607bc714404f8afa177c5db8c2b06323e1401d40419ae6162c6a6403b9a76162c6a140278c8e2eaa004c0050d2e02ac013827f00122e445d6803580de2e0a004c009000a183c3068bb71a8215349a3825b03ee021c014c1f915fe084c55981a4804f011405580290b86009a014c0051759009e05580050d2e005657f800f824e2e0a004c049000b0024002808280130014307857d0c1a0d4400482831692003c04980ab00a6010c146837f0f0602043c68b4103f21d0c602923104ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33726 : (runProg 6 (evenMask 217) (s33726,get4 s33726 0) p33726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h72 h78 h84 h90 h91 h107 h108 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have good : Claims4 f s33726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z877,(R (R Z5063 u84 84) u106 106),Z877,Z877⟩,⟨Z1818,(R Z5603 u102 102),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z7113,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z165,(R (R Z4152 u84 84) u106 106),Z165,Z165⟩,⟨Z1075,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1075,Z1075⟩,⟨(R u7 Z1984 7),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),Z7466,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4383 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5326 u90 90) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u44 Z2261 44),Z6371,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3415,(R Z7734 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z637,(R (R (R Z4664 u56 56) u112 112) u120 120),Z637,Z637⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5460 u91 91) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6875,Z2619,Z2619⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R (R Z5088 u84 84) u91 91),Z921,Z921⟩,⟨Z1834,(R (R Z5647 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2851,Z7187,Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4213 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5221 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R Z5782 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7534,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),Z4467,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1364 u28 28),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,Z6743,Z2411,Z2411⟩,⟨Z3469,(R Z7760 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4722 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5490 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6898,Z2648,Z2648⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5126 u84 84),Z973,Z973⟩,⟨(R Z1866 u108 108),(R (R Z5680 u109 109) u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2938 57),Z7271,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4275 u90 90) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5836 u56 56) u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z548,(R Z4532 u102 102),Z548,Z548⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6796 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,Z7810,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5508 u91 91),Z1726,Z1726⟩,⟨Z2668,Z6980,Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R (R Z5165 u84 84) u109 109) u112 112),Z1032,Z1032⟩,⟨(R (R Z1922 u102 102) u109 109),(R (R (R (R Z5714 u56 56) u102 102) u106 106) u120 120),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z2963 121),Z7365,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4331 u91 91) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R (R Z5295 u56 56) u112 112) u120 120),Z1203,Z1203⟩,⟨(R u107 Z2234 107),(R (R Z5861 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,(R Z7646 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z583,(R Z4581 u106 106),Z583,Z583⟩,⟨Z1581,(R (R Z5432 u91 91) u102 102),Z1581,Z1581⟩,⟨Z2576,Z6832,Z2576,Z2576⟩,Z3563⟩,⟨⟨(R u1 Z819 1),(R Z4863 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5562 u109 109),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7048,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5069 u84 84),Z882,Z882⟩,⟨Z1822,(R Z5616 u106 106),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z7135 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4167 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1082,(R (R Z5198 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5765 u56 56) u106 106) u109 109) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7488,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4399,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 (R Z2267 u43 43) 44),(R Z6563 u28 28),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3424,(R Z7740 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4682 u56 56) u120 120),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1640,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1640,Z1640⟩,⟨Z2630,Z6885,Z2630,Z2630⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z5097 u84 84) u91 91),Z935,Z935⟩,⟨(R u44 Z1838 44),(R (R Z5653 u102 102) u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2865,Z7206,Z2865,Z2865⟩⟩,⟨⟨Z270,(R Z4228 u112 112),Z270,Z270⟩,⟨(R u7 Z1132 7),Z5241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,(R (R (R Z5787 u56 56) u106 106) u120 120),Z2032,Z2032⟩,⟨(R Z3233 u64 64),(R Z7568 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z499,(R Z4485 u112 112),Z499,Z499⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2427 u43 43),Z6765,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3475,(R Z7768 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4727 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5494 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6920,Z2655,Z2655⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R (R Z5135 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R Z1870 u108 108),(R Z5687 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2942 57),Z7306,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4291 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5271 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z5841 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,Z7607,Z3323,Z3323⟩⟩,⟨⟨(R u44 Z555 44),(R Z4546 u102 102),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1499 u125 125),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2525 57),Z6807,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3517,Z7825,Z3517,Z3517⟩⟩,⟨⟨Z777,Z4821,Z777,Z777⟩,⟨Z1732,(R (R Z5518 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2680,(R Z6995 u28 28),Z2680,Z2680⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4012 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R (R Z5172 u84 84) u112 112),Z1049,Z1049⟩,⟨Z1930,(R (R (R (R Z5729 u56 56) u102 102) u109 109) u120 120),Z1930,Z1930⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7389,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4346 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1208 u56 56),Z5302,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5867 u56 56) u120 120),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3375,(R Z7690 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z594 u108 108),(R Z4587 u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1589,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1589,Z1589⟩,⟨Z2585,(R Z6840 u28 28),Z2585,Z2585⟩,Z3569⟩,⟨⟨(R u65 Z843 65),(R Z4883 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z5576,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,Z7068,Z2735,Z2735⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z5073 u84 84) u90 90) u91 91),Z909,Z909⟩,⟨(R u44 Z1826 44),(R Z5636 u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2839,Z7147,Z2839,Z2839⟩⟩,⟨⟨Z194,(R (R (R Z4178 u56 56) u84 84) u120 120),Z194,Z194⟩,⟨(R Z1098 u30 30),(R Z5206 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R (R Z5770 u106 106) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7496,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z450,Z4414,Z450,Z450⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5356 u90 90) u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),Z6719,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3430,(R Z7746 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z689 78),Z4688,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R (R Z5470 u56 56) u91 91) u106 106) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2639,Z6889,Z2639,Z2639⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5105 u84 84) u106 106),Z943,Z943⟩,⟨Z1850,(R Z5659 u102 102),Z1850,Z1850⟩,⟨(R Z2872 u120 120),Z7243,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4244 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z5251 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),(R (R Z5821 u109 109) u112 112),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3255,Z7583,Z3255,Z3255⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4501 u56 56) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,(R (R Z5393 u90 90) u109 109),Z1461,Z1461⟩,⟨(R u44 Z2459 44),Z6774,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3491,Z7788,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6931,Z2659,Z2659⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z5142 u84 84) u102 102),Z989,Z989⟩,⟨Z1879,(R (R Z5695 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7322 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R Z5275 u106 106),Z1177,Z1177⟩,⟨Z2145,(R Z5848 u112 112),Z2145,Z2145⟩,⟨Z3333,Z7621,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4562 u106 106) u112 112),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1560,(R Z5417 u90 90),Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z7842,Z3524,Z3524⟩⟩,⟨⟨Z783,(R Z4841 u109 109),Z783,Z783⟩,⟨Z1738,(R (R Z5534 u102 102) u109 109),Z1738,Z1738⟩,⟨(R Z2689 u56 56),Z7016,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z5179 u84 84),Z1056,Z1056⟩,⟨Z1940,(R (R Z5736 u102 102) u112 112),Z1940,Z1940⟩,⟨(R u57 Z3020 57),Z7421,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R (R (R Z4359 u56 56) u91 91) u120 120),Z387,Z387⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5310 u56 56) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2253 44),(R (R Z5872 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3382,Z7705,Z3382,Z3382⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1601 u91 91),(R Z5448 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2602,(R Z6846 u28 28),Z2602,Z2602⟩,Z3575⟩,⟨⟨(R u65 Z851 65),(R (R Z4895 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5583,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z7082,Z2757,Z2757⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5081 u84 84) u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1830,(R (R Z5640 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2847 u56 56),Z7164,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5215 u91 91) u112 112),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R Z5775 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7515,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4458 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1359,(R Z5361 u90 90),Z1359,Z1359⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3445,(R Z7753 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4708,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5484 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z6893,Z2644,Z2644⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5114 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1857,(R Z5666 u106 106),Z1857,Z1857⟩,⟨(R Z2876 u120 120),(R Z7256 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4266 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5258 u102 102) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u112 112) u120 120),(R (R (R Z5832 u56 56) u109 109) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u112 112) u120 120)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7590 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z532 107),Z4506,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1484,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1484,Z1484⟩,⟨(R (R Z2478 u46 46) u64 64),Z6788,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7801,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4781 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z5504 u91 91),Z1720,Z1720⟩,⟨Z2663,Z6966,Z2663,Z2663⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R (R Z5152 u84 84) u106 106),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1897,(R (R Z5705 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z7337,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4315 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1187,Z1187⟩,⟨(R u107 Z2228 107),Z5855,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3351,Z7626,Z3351,Z3351⟩⟩,⟨⟨Z575,(R Z4570 u106 106),Z575,Z575⟩,⟨Z1574,(R Z5425 u91 91),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6821,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩,⟨⟨(R (R Z809 u72 72) u112 112),(R (R (R Z4856 u56 56) u102 102) u120 120),(R (R Z809 u72 72) u112 112),(R (R Z809 u72 72) u112 112)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5548 u56 56) u106 106) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2700,Z7036,Z2700,Z2700⟩,Z3738⟩⟩,⟨⟨⟨Z158,(R Z4144 u84 84),Z158,Z158⟩,⟨Z1070,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3033 57),(R Z7452 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4363 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2257 44),Z6215,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3388,Z7724,Z3388,Z3388⟩⟩,⟨⟨(R Z621 u14 14),(R Z4654 u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1605 u91 91),(R (R (R Z5454 u91 91) u102 102) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6858,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3591⟩,⟨⟨Z864,(R (R Z5058 u84 84) u91 91),Z864,Z864⟩,⟨(R u107 Z1799 107),(R Z5588 u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7090,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5066 u84 84) u112 112),Z879,Z879⟩,⟨Z1819,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1819,Z1819⟩,⟨(R u62 Z2780 62),Z7123,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z166,(R (R Z4160 u84 84) u109 109),Z166,Z166⟩,⟨Z1076,(R Z5192 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7467,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4384 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u44 Z2262 44),(R Z6409 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3417,(R Z7735 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z651 u109 109),Z4674,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6876,Z2620,Z2620⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R (R Z5089 u84 84) u91 91),Z924,Z924⟩,⟨(R u44 Z1835 44),(R (R Z5650 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2862,(R Z7192 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z247,(R Z4215 u106 106),Z247,Z247⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5232 u56 56) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),(R (R (R Z5783 u56 56) u106 106) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4472 u102 102),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1365 u28 28),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2423 u43 43),Z6751,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R Z7761 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4723 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5491 u56 56) u91 91) u112 112) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6899,Z2649,Z2649⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R Z5131 u84 84) u112 112),Z974,Z974⟩,⟨Z1867,(R Z5681 u109 109),Z1867,Z1867⟩,⟨(R u57 Z2939 57),Z7276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4276 u90 90) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5266 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z5838 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z550 44),(R Z4540 u102 102),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5406 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z6799,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3510,Z7811,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4805 u91 91) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1728,(R Z5511 u106 106),Z1728,Z1728⟩,⟨Z2670,Z6990,Z2670,Z2670⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5167 u84 84) u109 109),Z1044,Z1044⟩,⟨(R Z1923 u109 109),(R (R Z5715 u102 102) u106 106),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7372,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4332 u91 91) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),Z5299,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2235 107),(R (R Z5863 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,(R Z7650 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z584,(R Z4582 u106 106),Z584,Z584⟩,⟨Z1582,(R (R Z5433 u91 91) u106 106),Z1582,Z1582⟩,⟨Z2581,Z6834,Z2581,Z2581⟩,Z3564⟩,⟨⟨(R u1 Z823 1),(R Z4864 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1765,Z1765⟩,⟨(R (R Z2718 u84 84) u120 120),Z7051,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,(R (R (R Z5070 u56 56) u84 84) u120 120),Z885,Z885⟩,⟨(R u44 Z1823 44),(R Z5626 u109 109),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2792 62),(R Z7136 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4172 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1083,(R (R Z5200 u90 90) u109 109),Z1083,Z1083⟩,⟨(R u7 Z1993 7),(R (R Z5766 u106 106) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3106,Z7490,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4409 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,Z6583,Z2310,Z2310⟩,⟨Z3425,(R Z7741 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4683 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1649,(R (R Z5467 u91 91) u106 106),Z1649,Z1649⟩,⟨Z2632,Z6886,Z2632,Z2632⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z938,Z938⟩,⟨Z1845,(R (R Z5655 u102 102) u109 109),Z1845,Z1845⟩,⟨Z2866,Z7210,Z2866,Z2866⟩⟩,⟨⟨(R Z272 u14 14),Z4231,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1135 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5788 u106 106),Z2041,Z2041⟩,⟨(R Z3234 u64 64),Z7573,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z514,(R Z4486 u112 112),Z514,Z514⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5380 u90 90) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2444 107),Z6766,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3477,Z7771,Z3477,Z3477⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4728 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5495 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6923,Z2656,Z2656⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R (R (R Z5138 u84 84) u102 102) u106 106),Z982,Z982⟩,⟨Z1871,(R Z5689 u112 112),Z1871,Z1871⟩,⟨(R u57 Z2943 57),Z7307,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4294 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5272 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩,⟨⟨Z557,(R Z4548 u102 102),Z557,Z557⟩,⟨Z1553,(R Z5414 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7826,Z3519,Z3519⟩⟩,⟨⟨Z778,(R (R Z4823 u56 56) u120 120),Z778,Z778⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨Z2681,(R Z6996 u28 28),Z2681,Z2681⟩,Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4020 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R (R Z5173 u84 84) u112 112),Z1051,Z1051⟩,⟨Z1931,(R (R Z5733 u102 102) u112 112),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7406,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4347 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R (R Z5304 u56 56) u120 120),Z1210,Z1210⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5869 u56 56) u120 120),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3376,(R Z7695 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z595 u108 108),(R Z4627 u109 109),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1594,(R (R Z5443 u91 91) u102 102),Z1594,Z1594⟩,⟨Z2586,(R Z6841 u28 28),Z2586,Z2586⟩,Z3570⟩,⟨⟨(R u65 Z845 65),(R Z4884 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5578 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2740,Z7077,Z2740,Z2740⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1827 44),(R Z5637 u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2840,Z7153,Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5207 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7499,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z456,Z4419,Z456,Z456⟩,⟨Z1352,(R Z5357 u90 90),Z1352,Z1352⟩,⟨(R Z2319 u46 46),Z6720,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3437,(R Z7747 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4698 u56 56) u120 120),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1657 u128 128),(R (R Z5471 u91 91) u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2640,Z6890,Z2640,Z2640⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R (R Z5107 u84 84) u109 109),Z956,Z956⟩,⟨Z1851,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1851,Z1851⟩,⟨(R Z2873 u120 120),(R Z7251 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4246,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5252,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z5824 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3256,Z7586,Z3256,Z3256⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4502 u56 56) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2461 44),Z6779,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3495,Z7789,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z736 71),Z4772,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5501 u91 91),Z1712,Z1712⟩,⟨Z2660,Z6957,Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z992 u28 28),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1885,Z5696,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z7326,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4306 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5276 u106 106),Z1182,Z1182⟩,⟨(R u44 Z2151 44),(R (R (R Z5850 u56 56) u112 112) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3337,Z7622,Z3337,Z3337⟩⟩,⟨⟨(R Z567 u28 28),(R (R Z4564 u106 106) u112 112),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1563,(R (R Z5421 u91 91) u106 106),Z1563,Z1563⟩,⟨(R u121 Z2544 121),Z6813,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,Z7848,Z3525,Z3525⟩⟩,⟨⟨(R u78 Z785 78),(R Z4842 u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1741,(R (R Z5535 u102 102) u112 112),Z1741,Z1741⟩,⟨(R Z2691 u56 56),Z7024,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R Z4038 u56 56) u120 120),Z141,Z141⟩,⟨Z1058,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1058,Z1058⟩,⟨Z1943,(R Z5739 u102 102),Z1943,Z1943⟩,⟨(R u57 Z3022 57),Z7439,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5311 u56 56) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2254 44),Z6029,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3384,Z7710,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4642 u109 109),Z599,Z599⟩,⟨(R Z1602 u91 91),(R Z5450 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6849,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3577⟩,⟨⟨(R u65 Z853 65),(R (R Z4898 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),(R (R Z5584 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2758,Z7084,Z2758,Z2758⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,Z5642,Z1831,Z1831⟩,⟨(R Z2848 u56 56),Z7165,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5216 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7517,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4459 u56 56) u120 120),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1360,(R (R (R Z5363 u90 90) u102 102) u106 106),Z1360,Z1360⟩,⟨Z2404,Z6737,Z2404,Z2404⟩,⟨Z3446,(R Z7754 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R Z4709 u56 56) u120 120),Z705,Z705⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6894,Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5121 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1860,(R Z5668 u106 106),Z1860,Z1860⟩,⟨Z2877,Z7260,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4271 u90 90) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5261 u102 102) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),(R Z5833 u109 109),(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7591 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4515 u102 102) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1485,(R (R Z5401 u90 90) u112 112),Z1485,Z1485⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,⟨Z3503,Z7803,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R Z4787 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5505 u91 91),Z1723,Z1723⟩,⟨Z2664,Z6969,Z2664,Z2664⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5153 u84 84) u106 106),Z1023,Z1023⟩,⟨Z1909,(R (R Z5706 u56 56) u120 120),Z1909,Z1909⟩,⟨(R u121 Z2957 121),Z7347,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4322 u91 91),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1193,(R Z5292 u112 112),Z1193,Z1193⟩,⟨(R u107 Z2230 107),Z5856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,Z7632,Z3352,Z3352⟩⟩,⟨⟨Z577,(R Z4575 u106 106),Z577,Z577⟩,⟨Z1577,(R Z5426 u91 91),Z1577,Z1577⟩,⟨(R u121 Z2551 121),Z6824,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3546⟩,⟨⟨Z811,(R Z4857 u102 102),Z811,Z811⟩,⟨(R Z1761 u102 102),(R Z5549 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2706,Z7039,Z2706,Z2706⟩,Z3739⟩⟩,⟨⟨⟨Z162,(R (R Z4147 u84 84) u102 102),Z162,Z162⟩,⟨Z1072,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1072,Z1072⟩,⟨(R Z1950 u46 46),(R (R (R Z5747 u56 56) u102 102) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z3045 121),Z7456,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4364 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5321 u90 90) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2258 44),Z6271,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3390,Z7726,Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R (R Z4661 u56 56) u112 112) u120 120),Z625,Z625⟩,⟨Z1606,(R (R (R Z5457 u91 91) u102 102) u112 112),Z1606,Z1606⟩,⟨(R (R Z2612 u118 118) u122 122),Z6861,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3593⟩,⟨⟨Z866,(R Z5059 u84 84),Z866,Z866⟩,⟨(R u107 Z1805 107),(R (R Z5595 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7096,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,(R Z5067 u84 84),Z880,Z880⟩,⟨(R u44 Z1820 44),(R Z5611 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2781 62),Z7126,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z182,(R (R Z4162 u84 84) u112 112),Z182,Z182⟩,⟨Z1077,(R (R Z5193 u90 90) u91 91),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R (R Z5762 u106 106) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7472,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4391 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5342 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R Z2264 u43 43) 44),(R Z6411 u28 28),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3420,(R Z7736 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z679 78),Z4679,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1637,(R (R Z5462 u91 91) u102 102),Z1637,Z1637⟩,⟨Z2621,Z6877,Z2621,Z2621⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R (R Z5092 u84 84) u91 91) u106 106),Z926,Z926⟩,⟨(R u44 Z1836 44),(R (R Z5651 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2863,Z7197,Z2863,Z2863⟩⟩,⟨⟨(R Z268 u14 14),(R Z4216 u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5236 u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R Z5784 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7558,Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4473 u106 106),Z493,Z493⟩,⟨(R Z1366 u28 28),(R (R Z5376 u90 90) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2425,(R Z6754 u28 28),Z2425,Z2425⟩,⟨Z3471,(R Z7762 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4724 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5492 u91 91) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5132 u84 84),Z976,Z976⟩,⟨(R Z1868 u108 108),(R Z5683 u109 109),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2940 57),Z7284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4283 u90 90) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5267 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R Z5839 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,Z7600,Z3321,Z3321⟩⟩,⟨⟨Z551,(R (R (R Z4543 u56 56) u102 102) u120 120),Z551,Z551⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5407 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2522 57),Z6801,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,Z7821,Z3512,Z3512⟩⟩,⟨⟨Z754,(R Z4809 u91 91),Z754,Z754⟩,⟨Z1729,Z5515,Z1729,Z1729⟩,⟨Z2675,(R Z6992 u28 28),Z2675,Z2675⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5168 u84 84) u109 109),Z1046,Z1046⟩,⟨Z1925,(R (R (R Z5725 u102 102) u109 109) u112 112),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7377,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4342 u91 91) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5300 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5865,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3372,Z7679,Z3372,Z3372⟩⟩,⟨⟨Z586,(R Z4583 u106 106),Z586,Z586⟩,⟨Z1583,(R Z5437 u91 91),Z1583,Z1583⟩,⟨Z2582,Z6837,Z2582,Z2582⟩,Z3566⟩,⟨⟨Z833,(R (R (R Z4865 u56 56) u106 106) u120 120),Z833,Z833⟩,⟨Z1768,(R Z5571 u112 112),Z1768,Z1768⟩,⟨Z2719,Z7052,Z2719,Z2719⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z5071 u84 84),Z887,Z887⟩,⟨Z1824,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1824,Z1824⟩,⟨Z2825,Z7140,Z2825,Z2825⟩⟩,⟨⟨(R Z191 u84 84),(R Z4176 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1088,(R (R Z5201 u90 90) u112 112),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R Z5768 u106 106) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7491 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4411 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5352 u90 90) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3427,(R Z7742 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4684 u56 56) u120 120),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5468 u91 91) u106 106),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2635,Z6887,Z2635,Z2635⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5101 u84 84) u91 91),Z940,Z940⟩,⟨Z1847,(R (R Z5656 u102 102) u112 112),Z1847,Z1847⟩,⟨Z2868,(R Z7217 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4241 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1137 7),(R Z5247 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5819 u109 109) u112 112),Z2052,Z2052⟩,⟨(R Z3235 u64 64),(R Z7578 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4487 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5390 u90 90) u109 109) u112 112),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2446 107),Z6768,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3488,Z7777,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z4754 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6926,Z2657,Z2657⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R (R (R Z5140 u84 84) u102 102) u109 109),Z983,Z983⟩,⟨Z1873,(R (R (R Z5690 u56 56) u112 112) u120 120),Z1873,Z1873⟩,⟨(R u57 Z2944 57),Z7309,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5273 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5845 u112 112),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z559 44),(R Z4551 u102 102),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1554,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7832,Z3521,Z3521⟩⟩,⟨⟨(R Z779 u14 14),(R Z4838 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1735,(R (R Z5529 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2682,(R Z6999 u28 28),Z2682,Z2682⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z5174 u84 84) u112 112),Z1053,Z1053⟩,⟨Z1934,(R (R Z5734 u102 102) u112 112),Z1934,Z1934⟩,⟨Z3018,(R Z7413 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R Z4352 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5307 u56 56) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5870 u56 56) u120 120),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z596 u108 108),(R Z4635 u109 109),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1595,(R (R Z5444 u91 91) u106 106),Z1595,Z1595⟩,⟨Z2590,(R Z6842 u28 28),Z2590,Z2590⟩,Z3572⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4886 u56 56) u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z5580,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2741,Z7080,Z2741,Z2741⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5078 u84 84) u90 90) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨Z2842,Z7158,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5212 u91 91) u106 106),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R (R Z5772 u106 106) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7510,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z460,(R Z4432 u106 106),Z460,Z460⟩,⟨Z1353,(R Z5359 u90 90),Z1353,Z1353⟩,⟨(R Z2320 u46 46),Z6726,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,(R Z7749 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4699 u56 56) u120 120),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5472 u91 91) u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2642,(R Z6891 u28 28),Z2642,Z2642⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5109 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1854,(R (R Z5664 u106 106) u109 109),Z1854,Z1854⟩,⟨(R Z2874 u120 120),(R Z7252 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4248,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5254,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z5825 u56 56) u109 109) u120 120),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z3257,(R Z7588 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4503 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1470 u30 30),(R (R Z5397 u90 90) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,Z6780,Z2463,Z2463⟩,⟨Z3498,Z7790,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),(R Z4776 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,(R Z5502 u91 91),Z1713,Z1713⟩,⟨Z2661,(R Z6961 u28 28),Z2661,Z2661⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3903 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z994 u28 28),(R (R Z5146 u84 84) u102 102),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1893,(R (R Z5699 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z7327,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4308 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R (R Z5285 u109 109) u112 112),Z1183,Z1183⟩,⟨(R Z2161 u46 46),(R (R (R Z5851 u56 56) u112 112) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3339,Z7624,Z3339,Z3339⟩⟩,⟨⟨Z573,(R Z4565 u106 106),Z573,Z573⟩,⟨Z1566,(R (R Z5423 u91 91) u109 109),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z6816,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3528⟩,⟨⟨(R u78 Z787 78),Z4845,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1754,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1754,Z1754⟩,⟨Z2694,Z7026,Z2694,Z2694⟩,Z3735⟩⟩,⟨⟨⟨Z153,Z4042,Z153,Z153⟩,⟨Z1064,(R Z5181 u84 84),Z1064,Z1064⟩,⟨(R Z1945 u46 46),(R (R (R Z5740 u56 56) u102 102) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3029 57),(R Z7444 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4361 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z6031,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3385,Z7711,Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z4644 u109 109),Z615,Z615⟩,⟨Z1603,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1603,Z1603⟩,⟨(R (R Z2608 u118 118) u122 122),Z6851,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3579⟩,⟨⟨(R u65 Z854 65),(R (R Z4901 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1796 107),(R (R Z5585 u56 56) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2761,Z7086,Z2761,Z2761⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u44 Z1832 44),(R (R Z5644 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2849 u56 56),Z7166,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4195 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R Z5777 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7520,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z464,(R (R Z4460 u56 56) u120 120),Z464,Z464⟩,⟨(R Z1362 u28 28),(R (R Z5367 u90 90) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2405,(R Z6738 u28 28),Z2405,Z2405⟩,⟨Z3447,(R Z7757 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4712 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5488 u91 91) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6895,Z2646,Z2646⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1863,(R (R (R Z5669 u56 56) u106 106) u120 120),Z1863,Z1863⟩,⟨(R u57 Z2935 57),Z7267,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4272 u90 90) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R Z5262 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R Z5834 u109 109),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7592 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4516 u102 102) u106 106),Z546,Z546⟩,⟨Z1487,(R Z5403 u90 90),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6794,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7807,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4789 u90 90) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1724,Z1724⟩,⟨Z2665,Z6970,Z2665,Z2665⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),Z1024,Z1024⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5710 u102 102) u106 106) u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),(R Z7357 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4327 u91 91) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5293 u112 112),Z1196,Z1196⟩,⟨(R u107 Z2232 107),(R (R Z5857 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,Z7641,Z3353,Z3353⟩⟩,⟨⟨Z578,(R (R (R Z4578 u56 56) u106 106) u120 120),Z578,Z578⟩,⟨Z1578,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1578,Z1578⟩,⟨Z2560,(R Z6829 u28 28),Z2560,Z2560⟩,Z3547⟩,⟨⟨(R u1 Z814 1),(R (R Z4861 u106 106) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5550 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7040,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3741⟩⟩,⟨⟨⟨Z163,(R (R Z4150 u84 84) u106 106),Z163,Z163⟩,⟨Z1073,(R Z5188 u84 84),Z1073,Z1073⟩,⟨Z1977,(R Z5748 u102 102),Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z7458,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4379 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R (R Z5322 u90 90) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2259 44),Z6359,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3412,Z7732,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1614,(R (R Z5458 u91 91) u102 102),Z1614,Z1614⟩,⟨Z2613,Z6864,Z2613,Z2613⟩,Z3595⟩,⟨⟨Z869,(R Z5060 u84 84),Z869,Z869⟩,⟨(R u107 Z1808 107),(R (R Z5598 u102 102) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7097 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,(R Z5068 u84 84),Z881,Z881⟩,⟨Z1821,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1821,Z1821⟩,⟨(R u62 Z2789 62),Z7127,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4164 u84 84) u112 112),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1079,(R Z5195 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R Z5764 u106 106) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7480,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4396 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5346 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R Z2266 u43 43) 44),Z6431,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3422,(R Z7739 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4681 u56 56) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1638,(R (R (R Z5465 u91 91) u106 106) u109 109),Z1638,Z1638⟩,⟨Z2623,Z6884,Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R (R Z5096 u84 84) u91 91),Z928,Z928⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨Z2864,Z7201,Z2864,Z2864⟩⟩,⟨⟨(R Z269 u14 14),(R Z4224 u109 109),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1129,(R Z5237 u106 106),Z1129,Z1129⟩,⟨Z2030,(R (R (R Z5786 u56 56) u106 106) u120 120),Z2030,Z2030⟩,⟨(R Z3232 u64 64),Z7559,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z496,(R Z4474 u106 106),Z496,Z496⟩,⟨Z1439,(R (R Z5378 u90 90) u106 106),Z1439,Z1439⟩,⟨(R Z2426 u43 43),Z6759,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3472,(R Z7766 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4726 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5493 u91 91) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6911,Z2652,Z2652⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R Z5134 u84 84),Z977,Z977⟩,⟨(R Z1869 u108 108),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2941 57),Z7292,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4288 u90 90) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5269 u106 106) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,Z7603,Z3322,Z3322⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),Z6804,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3515,Z7822,Z3515,Z3515⟩⟩,⟨⟨Z758,(R (R (R Z4810 u56 56) u91 91) u120 120),Z758,Z758⟩,⟨Z1730,Z5516,Z1730,Z1730⟩,⟨Z2676,(R Z6993 u28 28),Z2676,Z2676⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1047,Z1047⟩,⟨Z1928,(R (R Z5728 u102 102) u109 109),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7383,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4344 u91 91) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),Z5301,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5866 u56 56) u120 120),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3373,(R Z7688 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z589,(R Z4584 u106 106),Z589,Z589⟩,⟨Z1588,(R Z5438 u91 91),Z1588,Z1588⟩,⟨Z2584,(R Z6839 u28 28),Z2584,Z2584⟩,Z3568⟩,⟨⟨(R u65 Z840 65),(R Z4866 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R (R Z5574 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2722,Z7063,Z2722,Z2722⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5072 u84 84),Z897,Z897⟩,⟨Z1825,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1825,Z1825⟩,⟨Z2836,Z7146,Z2836,Z2836⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1097 u30 30),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5769 u106 106) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7494,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4412 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1312 u28 28),(R (R Z5353 u90 90) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2316 u46 46),Z6717,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3428,(R Z7743 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4686,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5469 u91 91) u106 106),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2637,Z6888,Z2637,Z2637⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R Z5102 u84 84),Z942,Z942⟩,⟨Z1848,(R Z5657 u102 102),Z1848,Z1848⟩,⟨Z2869,Z7222,Z2869,Z2869⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4243 u56 56) u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u7 Z1139 7),(R Z5250 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3254,Z7581,Z3254,Z3254⟩⟩,⟨⟨(R Z517 u43 43),Z4494,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1447,(R (R Z5391 u90 90) u109 109),Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u112 112),Z6773,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),(R Z4762 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5498 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6929,Z2658,Z2658⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R (R Z5141 u84 84) u102 102) u112 112),Z986,Z986⟩,⟨Z1876,Z5694,Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z7314,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2140 44),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4560 u106 106) u109 109),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1557,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7834,Z3522,Z3522⟩⟩,⟨⟨(R Z780 u14 14),(R Z4839 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1736,(R (R Z5532 u102 102) u106 106),Z1736,Z1736⟩,⟨Z2686,Z7003,Z2686,Z2686⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),Z1054,Z1054⟩,⟨Z1937,(R (R (R (R Z5735 u56 56) u102 102) u112 112) u120 120),Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z7418,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5308,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u107 Z2241 107),Z5871,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3380,Z7700,Z3380,Z3380⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4638 u56 56) u109 109) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1600 u91 91),(R (R Z5447 u91 91) u112 112),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2596,(R Z6843 u28 28),Z2596,Z2596⟩,Z3574⟩,⟨⟨(R u65 Z849 65),(R (R Z4891 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),(R (R Z5581 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2744,Z7081,Z2744,Z2744⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3822,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z1829 44),Z5639,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2843,Z7162,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5214 u91 91) u109 109),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z5774 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4444 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1358,Z1358⟩,⟨Z2321,Z6734,Z2321,Z2321⟩,⟨Z3443,(R Z7752 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4700 u56 56) u120 120),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1659,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1659,Z1659⟩,⟨Z2643,Z6892,Z2643,Z2643⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,(R (R Z5665 u106 106) u112 112),Z1856,Z1856⟩,⟨(R Z2875 u120 120),(R Z7255 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4254 u90 90) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7589 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4504 u56 56) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1472 u30 30),(R (R Z5399 u90 90) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2472 44),(R Z6783 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3500,Z7798,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z4780,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1717,Z1717⟩,⟨Z2662,Z6965,Z2662,Z2662⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z995 u28 28),(R (R Z5151 u84 84) u106 106),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1894,(R (R Z5702 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z7330,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4311 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R Z5288 u109 109),Z1184,Z1184⟩,⟨(R u107 Z2226 107),(R (R Z5854 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3341,Z7625,Z3341,Z3341⟩⟩,⟨⟨Z574,(R Z4567 u106 106),Z574,Z574⟩,⟨Z1572,(R (R Z5424 u91 91) u112 112),Z1572,Z1572⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3531⟩,⟨⟨(R u78 Z796 78),(R (R Z4846 u56 56) u120 120),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5543 u106 106) u109 109),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2695,Z7028,Z2695,Z2695⟩,Z3737⟩⟩,⟨⟨⟨Z155,(R Z4142 u84 84),Z155,Z155⟩,⟨Z1067,(R Z5182 u84 84),Z1067,Z1067⟩,⟨(R Z1948 u46 46),(R Z5742 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3031 57),(R Z7451 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4362 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R (R Z5314 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2256 44),Z6077,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3386,Z7718,Z3386,Z3386⟩⟩,⟨⟨(R Z620 u14 14),(R Z4647 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1604 u91 91),(R Z5452 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2610 u122 122),Z6856,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3589⟩,⟨⟨(R u65 Z856 65),(R (R Z4902 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5586,Z1797,Z1797⟩,⟨(R (R Z2766 u118 118) u125 125),Z7089,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5087 u84 84) u90 90),Z917,Z917⟩,⟨(R u44 Z1833 44),Z5646,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2850 u56 56),Z7172,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4207,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5220 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R Z7529 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z467 78),Z4464,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,Z6739,Z2409,Z2409⟩,⟨Z3449,(R Z7758 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),Z4716,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R (R Z5489 u91 91) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,Z6896,Z2647,Z2647⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5125 u84 84),Z971,Z971⟩,⟨(R Z1865 u108 108),(R Z5670 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2936 57),Z7270,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4274 u90 90) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R Z5264 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2083,Z2083⟩,⟨(R Z3263 u125 125),(R Z7594 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z547,(R (R Z4523 u102 102) u109 109),Z547,Z547⟩,⟨Z1490,(R Z5404 u90 90),Z1490,Z1490⟩,⟨(R u57 Z2512 57),Z6795,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7809,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R Z4795 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1725,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1725,Z1725⟩,⟨Z2666,Z6976,Z2666,Z2666⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3992 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,(R (R Z5156 u84 84) u106 106),Z1030,Z1030⟩,⟨(R (R Z1921 u102 102) u109 109),(R (R Z5713 u102 102) u106 106),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u121 Z2962 121),(R Z7360 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4330 u91 91) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R Z5294 u112 112),Z1199,Z1199⟩,⟨(R u107 Z2233 107),(R (R Z5860 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,(R Z7643 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z580,(R (R (R Z4580 u56 56) u106 106) u120 120),Z580,Z580⟩,⟨Z1579,(R Z5430 u91 91),Z1579,Z1579⟩,⟨Z2567,Z6831,Z2567,Z2567⟩,Z3550⟩,⟨⟨(R u1 Z817 1),(R Z4862 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5560 u109 109),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7043 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨Z164,(R (R Z4151 u84 84) u106 106),Z164,Z164⟩,⟨Z1074,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1074,Z1074⟩,⟨(R u7 Z1981 7),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7463,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4380 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2260 44),(R Z6363 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3413,(R Z7733 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5459 u91 91) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2616,Z6867,Z2616,Z2616⟩,Z3596⟩,⟨⟨Z875,(R Z5061 u84 84),Z875,Z875⟩,⟨Z1814,(R Z5602 u102 102),Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z7102,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33726 ok33726)
