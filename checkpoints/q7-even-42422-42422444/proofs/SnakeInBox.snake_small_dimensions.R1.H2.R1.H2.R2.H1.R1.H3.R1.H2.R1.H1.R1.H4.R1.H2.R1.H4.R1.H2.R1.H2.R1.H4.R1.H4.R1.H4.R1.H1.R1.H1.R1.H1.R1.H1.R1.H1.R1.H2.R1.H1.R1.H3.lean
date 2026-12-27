import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 7305631306099873546252) (lf 90117)) (node (lf 125905692565667) (lf 5771804696) (lf 1071978769453793374) (lf 125905692565667)) (node (lf 15638012103) (lf 1008900880973873196) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 119859250413626) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3408249) (lf 8560009907512451268628) (lf 112711552868493)) (node (lf 97318390292621) (lf 17046683672) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 102258474139700) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983726) (lf 9150566955237920948296) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 105557411659787) (lf 972888580253368342) (lf 46731190542357)) (node (lf 11437512780695877238806) (lf 9150539909450900865052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844703002698) (lf 1035947767908483124) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 69826438225983) (lf 125358553464916) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 1053965465221333003) (lf 8560199067492894195748) (lf 2214846487)) (node (lf 1597507) (lf 1116998268757737512) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1035944469373550646) (lf 6913040483) (lf 6913040483)) (node (lf 3244321) (lf 139653278580836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3359067) (lf 972870987395973132) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1026926274868150296) (lf 1044957173837004894) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 7527172396562072010796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 918839882871832640) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187979) (lf 3383707) (lf 999900282278887444) (lf 1187979)) (node (lf 4228243495) (lf 8412490002516081475612) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 954865381221548084) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 116561923440716) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 116553870131211) (lf 7453250302382673575962) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 9371972895929856196636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843405) (lf 1144040757645852724) (lf 1843405) (lf 1843405)) (node (lf 3195139) (lf 1117012562409111638) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 16644137080) (lf 999900283486847014) (lf 12819095703)) (node (lf 55530505150531) (lf 1035944469373550632) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 1053962166686400566) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 101166210834470) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 7453376395475658784780) (lf 13221601413)) (node (lf 25841543503907) (lf 1144026463994478616) (lf 25841543503907) (lf 25841543503907)) (node (lf 59928551710789) (lf 8486457131592242069548) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407411962059) (lf 12885606464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 196619) (lf 972891878654083092) (lf 5436088337)) (node (lf 35737416622121) (lf 837755296490635292) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 1026930672914726964) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 9150593979034708475980) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 1008911876090232843) (lf 936849888300892192) (lf 50031738707987)) (node (lf 69823216672799) (lf 3624304680) (lf 69823216672799) (lf 69823216672799)) (node (lf 105784551419033653416149022) (lf 1144016568389681206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326221) (lf 1144050653250650198) (lf 3326221) (lf 3326221))) (node (node (lf 106113677893777) (lf 94560953106456) (lf 118759605223466) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 1026943867054456872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 1117019159478976566) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 3441003) (lf 8559964871516177481748) (lf 221195)) (node (lf 8633859947400709554314) (lf 1026940568519524376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 9150566939844758159404) (lf 13758980237) (lf 13758980237)) (node (lf 61030076833839) (lf 128655746220096) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 1144000075715018763) (lf 972874286601994262) (lf 5570224147)) (node (lf 3557187619) (lf 864776896133988380) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 1026937269984591924) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307144808) (lf 1053958868151484500) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 15944730714125) (lf 14227767303) (lf 7674638258362913259556) (lf 15944730714125)) (node (lf 1144019871287591070) (lf 128649974431784) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332689952801) (lf 1117002666804314166) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424537) (lf 9372063002007264231514) (lf 3424537) (lf 3424537))) (node (node (lf 12013838499) (lf 3624304664) (lf 1071964475802632260) (lf 12013838499)) (node (lf 1035941177416278210) (lf 918828887084269612) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214755541699262988326) (lf 8265060181606887161914) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 6125012663782550487052) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 828752500785184780) (lf 548875)) (node (lf 1026915284114751620) (lf 128649974431768) (lf 1044953873959944260) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1116987273641377836) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 125356808634426) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 972867689397911572) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 864776894657396764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 116553870131252) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 125357748158536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801122309) (lf 119852807651339) (lf 6125039693076896153626) (lf 46732801122309)) (node (lf 16644571321) (lf 1026906483659030556) (lf 16644571321) (lf 16644571321)) (node (lf 14967070923) (lf 1144034160575987764) (lf 14967070923) (lf 14967070923)) (node (lf 14093884496544365527102) (lf 9150621005030519259220) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112411) (lf 1144037459110920203) (lf 1044953871812460580) (lf 4228112411)) (node (lf 13356277955) (lf 13422362664) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 1144030862041055286) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 136355146301546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 7453277316283856453644) (lf 1409392645)) (node (lf 126455515504802) (lf 918844280247222296) (lf 126455515504802) (lf 126455515504802)) (node (lf 129207314784459) (lf 7822338316140471222316) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108541542600) (lf 8486421113790339317824) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302667) (lf 3539327) (lf 7305793440084505690132) (lf 1302667)) (node (lf 11879702695) (lf 85765531271196) (lf 11879702695) (lf 11879702695)) (node (lf 123709085524113) (lf 12482723892) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 1035940071327055948) (lf 2023603) (lf 2023603))) (node (node (lf 10604437650) (lf 125351036895243) (lf 118759605092378) (lf 10604437650)) (node (lf 104466155389082) (lf 136349911810076) (lf 104466155389082) (lf 104466155389082)) (node (lf 1679517) (lf 16643981364) (lf 1679517) (lf 1679517)) (node (lf 3318163) (lf 1117015860944044118) (lf 3318163) (lf 3318163))) (node (node (lf 35736342749213) (lf 85765396856856) (lf 972886382303821862) (lf 35736342749213)) (node (lf 55531042086981) (lf 119852807929896) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520101) (lf 1026943867054456886) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244337) (lf 127555697860712) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3457381) (lf 972888579582279692) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1035944469373550616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9371900847131911159852) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139978) (lf 8634058116775067467840) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879456909) (lf 85765396856843) (lf 1071975468502990868) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 981870486713974812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 112155958018100) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 9371972922318135263308) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008792731) (lf 1117002666804314123) (lf 972891879459389472) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 5771788328) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 981890277923356726) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 123159932829786) (lf 3260687) (lf 3260687))) (node (node (lf 1008894837821505680) (lf 128649974317080) (lf 972891880533131312) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 1053967664244621352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1044961022799544484) (lf 1144042956669141046) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 972858892767887372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1269899) (lf 3211631) (lf 7231817312605183361044) (lf 1269899)) (node (lf 1417261) (lf 1026943867054456856) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 123156845821996) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538450182190) (lf 8412634141893413404744) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 116553870016523) (lf 118759605059606) (lf 14161191059)) (node (lf 12550824099) (lf 9371810766343270563868) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 1117009263874179124) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708339416) (lf 8265123246295321624660) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1279038238836817932) (lf 119852807929867) (lf 936849888569327652) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 864793387331960872) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 981896874993221686) (lf 15101321433) (lf 15101321433)) (node (lf 3244315) (lf 126458870415456) (lf 3244315) (lf 3244315))) (node (node (lf 15235080355) (lf 119852807651352) (lf 1044943977549987910) (lf 15235080355)) (node (lf 1646665) (lf 1008900880973856812) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 8043735281518988918842) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 7231817308207136849932) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 828753600296828940) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 1026922976333217816) (lf 1044953874094161990) (lf 30239321546787)) (node (lf 15638077641) (lf 8412553061706957799468) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738633) (lf 9371981919621785370682) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 139275) (lf 3375485) (lf 6494019607249497178132) (lf 139275)) (node (lf 1433647) (lf 1053928081825529884) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 125351036895284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 9150639012831959007304) (lf 974947) (lf 974947))) (node (node (lf 116558702747794) (lf 1138740) (lf 7453205266386399789082) (lf 116558702747794)) (node (lf 1531963) (lf 8265123215508996046876) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1117015860944044084) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 9371999948313946046548) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 15301959780) (lf 972870989140803622) (lf 6375858207)) (node (lf 13624729795) (lf 1026932871938015272) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 126450683002934) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 666609718516678668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 936849886958714892) (lf 4630683653)) (node (lf 26940786663461) (lf 1026930672914726936) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 8412634126500250615852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030211084363) (lf 954868679890862144) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695903) (lf 112155286503435) (lf 8560172037099036901396) (lf 1695903)) (node (lf 12819226795) (lf 981870486713958428) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 981890277923356724) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 135255098540210) (lf 8412697194487219961932) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1261025489527685140) (lf 954865381221548043) (lf 972867690203217952) (lf 1261025489527685140)) (node (lf 35738356244527) (lf 864785690750451752) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 102260353220662) (lf 53332690034767) (lf 53332690034767)) (node (lf 3514795) (lf 1144039658134208598) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732817) (lf 85767678558232) (lf 1044953871946678310) (lf 35736342732817)) (node (lf 125907840311491) (lf 136347495612456) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1117015860944044086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 5682263784414951669772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1179780) (lf 3408231) (lf 972891878117212172) (lf 1179780)) (node (lf 102815948431523) (lf 1144030862041055256) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386380) (lf 1035922479141011500) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742821) (lf 8634085138372831739968) (lf 7315742821) (lf 7315742821))) (node (node (lf 1712273) (lf 918820090991050763) (lf 828750302432985110) (lf 1712273)) (node (lf 106114751766673) (lf 1144000075715231772) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 1035940071326974004) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114800375) (lf 9150639015030982262860) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 1008918473160097803) (lf 972868789983297572) (lf 120409073868947)) (node (lf 140200686117039) (lf 136347495333928) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 12885426230) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227925) (lf 9371972930014716657754) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880453062800) (lf 864785690750451736) (lf 999903583229689918) (lf 1008911880453062800)) (node (lf 98530627489893313900199942) (lf 15435874344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616163) (lf 7527136375461634375738) (lf 61029942616163) (lf 61029942616163)) (node (lf 3309887) (lf 6272568601973985820684) (lf 3309887) (lf 3309887)))) (node (node (node (lf 42334217707533) (lf 3342703) (lf 8559982885914686996500) (lf 42334217707533)) (node (lf 26941055082509) (lf 1144037459110920216) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 9150611975841031946284) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 8486457146985404858440) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013756563) (lf 94561490010123) (lf 7305793441184017317910) (lf 12013756563)) (node (lf 1387172460461703204) (lf 8412634117704157593628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123159866671304) (lf 125351037157428) (lf 123159866671304) (lf 123159866671304)) (node (lf 136904768684216) (lf 119860995244116) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10537361557) (lf 1008926169741606923) (lf 1071957877390688292) (lf 10537361557)) (node (lf 106115691389105) (lf 1026922976333217832) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 1053954470104891446) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 136354475212896) (lf 3375389) (lf 3375389))) (node (node (lf 29140078338083) (lf 128649974415384) (lf 118761215950928) (lf 29140078338083)) (node (lf 57729796874309) (lf 1144008871808237612) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 116560715481146) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 972862191302819852) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 7010528436916257636364) (lf 1597573)) (node (lf 56628540153895) (lf 918839882200645656) (lf 8781650089261079969866) (lf 56628540153895)) (node (lf 58829174317131) (lf 7527136367765052981292) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196222757368004680) (lf 7822320312737077985344) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 385055) (lf 3473789) (lf 891813891221798932) (lf 385055)) (node (lf 7449485359) (lf 774704901438930972) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395921) (lf 136347495350324) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007699) (lf 954875276960628812) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 109955995058183) (lf 828753601236353050) (lf 1237015)) (node (lf 11585104751532957843482) (lf 8634085118581622439964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794261) (lf 15301640244) (lf 1794261) (lf 1794261)) (node (lf 140203706269886) (lf 1008926169741606998) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966595743) (lf 15704342539) (lf 891813892429758502) (lf 14966595743)) (node (lf 15235375299) (lf 116554004594728) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 139646433148982) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 909811795379175450) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1351813) (lf 3408225) (lf 7305766414088694906892) (lf 1351813)) (node (lf 10920940892388331929636) (lf 1026932871938015256) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609034) (lf 116561118134336) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 123151744958475) (lf 7674755343157132083220) (lf 2214731789)) (node (lf 16040583343) (lf 1053928081825628188) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 918844280247222324) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 9371927886321861476428) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 12482723851) (lf 972868789714862112) (lf 1269787)) (node (lf 69823350956087) (lf 1026915279751708712) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 1035930175722176566) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 15704342614) (lf 3195149) (lf 3195149))) (node (node (lf 87045020344130017658339344) (lf 1053928081825431576) (lf 7231916403891613597738) (lf 87045020344130017658339344)) (node (lf 125907571875973) (lf 1053962166686400552) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678058756990325784612) (lf 1117018059967332406) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 6272559594774731063308) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1638544) (lf 3309929) (lf 828744804740546580) (lf 1638544)) (node (lf 129204361715875) (lf 128649974693912) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027432139) (lf 8412697176895033917484) (lf 14027432139) (lf 14027432139)) (node (lf 7315693613) (lf 125357211287616) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 1008892084880637963) (lf 972867689532129302) (lf 1204243)) (node (lf 105564995944592) (lf 8633913981795782049820) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 1144026463994478644) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 9372062994310682837068) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 116554004594699) (lf 7674611236765148987428) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 116553870131240) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9371954918371161129118) (lf 1008916274136809526) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277079) (lf 9150639022727563657306) (lf 3277079) (lf 3277079))) (node (node (lf 3422855203) (lf 1026915279751708696) (lf 936856486981271620) (lf 3422855203)) (node (lf 113812943986883) (lf 17046683688) (lf 113812943986883) (lf 113812943986883)) (node (lf 65428391780423) (lf 105565599039546) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 7453160222693544607756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 7231844334202947633172) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 1144039658134208536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 9150638997438796218412) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 13422477384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29138736029715) (lf 11543085063) (lf 8560172038198548529174) (lf 29138736029715)) (node (lf 34638307581975) (lf 8412670146501176623132) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 136347495612468) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007675) (lf 123159530176596) (lf 1007675) (lf 1007675))) (node (node (lf 10537312397) (lf 1117012562409111559) (lf 8560172045895129923620) (lf 10537312397)) (node (lf 106115624272048) (lf 954868679756480552) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101206689) (lf 116554004594742) (lf 15101206689) (lf 15101206689)) (node (lf 3490077) (lf 9371981942711529554020) (lf 3490077) (lf 3490077))) (node (node (lf 55528894308389) (lf 102258474139672) (lf 122060287705182) (lf 55528894308389)) (node (lf 13490512069) (lf 918828887084285996) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 1144016568389910586) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 6125039685380314759180) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 7453205258689818394636) (lf 548869)) (node (lf 125905692565637) (lf 119852807667736) (lf 1071984267011932264) (lf 125905692565637)) (node (lf 119311039013061) (lf 1026915279751790636) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 9371927876426256826426) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3424633) (lf 6272631656766815633428) (lf 95118293049477)) (node (lf 95119232770189) (lf 774704900767809564) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 105557411676212) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 123158724870216) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29138736029701) (lf 112155286732811) (lf 8560226081394077073430) (lf 29138736029701)) (node (lf 11437512784544503480342) (lf 9371900838335818137628) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696389844703002650) (lf 1053962166686400564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 9150611997831264501844) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128799) (lf 15033171979) (lf 972891879727824932) (lf 4228128799)) (node (lf 4765294659) (lf 1144019866924613672) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1053958868151468086) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 128658296356966) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3391835) (lf 8191120057635816423436) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1053947873035026456) (lf 8781695136252470034526) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 8412616112101741101100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 8043699256020504772672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302673) (lf 3408255) (lf 1044936278552674324) (lf 1302673)) (node (lf 7449468967) (lf 8486276978811053899804) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 981886979388424244) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 9150539935839179931724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 5771804683) (lf 7674611231267590848538) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 126454307012636) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843357) (lf 15704342580) (lf 1843357) (lf 1843357)) (node (lf 3227907) (lf 1144034160575987798) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 17046683659) (lf 1044936279760633894) (lf 14966579351)) (node (lf 46734412161093) (lf 1053958868151468072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 14630469686) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 101166881923120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 8191246158425383026700) (lf 11074183301)) (node (lf 58826892337187) (lf 116554004594712) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 8634031084182186917932) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 1144019866924793920) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 1138712) (lf 8560226080294565445652) (lf 5436219409)) (node (lf 35737416605737) (lf 864776894657511452) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151171) (lf 13422362676) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 8634103159368411021388) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 12885426187) (lf 118759605141536) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 102258474123304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664121374) (lf 918839882200645686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 8412724223781565628506) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 3489988632) (lf 936849889374634032) (lf 123708011454621)) (node (lf 7822338331541218279556) (lf 1035951066443415592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 1144040757645852726) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 352267) (lf 3457387) (lf 6051225691885624573972) (lf 352267)) (node (lf 8633913991695816810634) (lf 1053962166686400536) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432133) (lf 9371927868729675431980) (lf 14027432133) (lf 14027432133)) (node (lf 69826438324303) (lf 9371999937318829768768) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 3489988619) (lf 891813891356016662) (lf 10134659219)) (node (lf 3557187603) (lf 8412580074508629049372) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1035944469373550644) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 14227783764) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 14227767307) (lf 972874287541518372) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 442408) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193520556818512) (lf 1144024264971190326) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490073) (lf 8486529217773582450784) (lf 3490073) (lf 3490073))) (node (node (lf 15235063971) (lf 109955995041816) (lf 936857586492899398) (lf 15235063971)) (node (lf 126457260597442) (lf 954857684640104492) (lf 126457260597442) (lf 126457260597442)) (node (lf 108203214782563297027211302) (lf 8412634134196832010298) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195205) (lf 6272586616372495335436) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 7453223273088327909388) (lf 286739)) (node (lf 125355399856260) (lf 442392) (lf 8781650085962545086532) (lf 125355399856260)) (node (lf 15638012101) (lf 1144008871808253996) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 9371972912422530613306) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 8560027921910960783380) (lf 7527046280383705464964)) (node (lf 96768634470540) (lf 954848888546983964) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972615) (lf 5771804724) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 9150611991234194735176) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 125351036878859) (lf 828750302701420570) (lf 83417800140907063963435012)) (node (lf 2031801) (lf 1035913683047989276) (lf 2031801) (lf 2031801)) (node (lf 14967070875) (lf 1026943867054456884) (lf 14967070875) (lf 14967070875)) (node (lf 140204310388959) (lf 9371981933915436531796) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596059) (lf 1053967664244621323) (lf 1071975469576732708) (lf 6375596059)) (node (lf 13624713411) (lf 954875276826345512) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 119852807929910) (lf 6913024035) (lf 6913024035)) (node (lf 3227943) (lf 139653681234026) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 972874285930905612) (lf 2483134469)) (node (lf 15436406946) (lf 954873077803057176) (lf 15436406946) (lf 15436406946)) (node (lf 129206509461699) (lf 918828887755554860) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355080093896) (lf 8633995066380284166208) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 85763786211339) (lf 7453367392674450538516) (lf 1433739)) (node (lf 12819243183) (lf 864776894657495068) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322191048) (lf 1144016568389681204) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 13690912844) (lf 1859795) (lf 1859795))) (node (node (lf 1237138) (lf 442379) (lf 6125057710773940551712) (lf 1237138)) (node (lf 102816283967642) (lf 139648446742556) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008926177527169180) (lf 17046683700) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3326211) (lf 1035953265466703958) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293663) (lf 85765531074584) (lf 8191246172719034187814) (lf 53330676293663)) (node (lf 46734412128261) (lf 123151745466408) (lf 46734412128261) (lf 46734412128261)) (node (lf 55531981545509) (lf 1035951066443415606) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309873) (lf 1044949471014486096) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3506533) (lf 8191264172823892541452) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1053958868151468056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 981879282807259180) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857656139946) (lf 119859653066816) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14026940557) (lf 85765531074571) (lf 8560289130689348747284) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 1026906483658768412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 981896874993221684) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 126457528238156) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 954875276826345483) (lf 999917875270238240) (lf 102814874558611)) (node (lf 106115691405487) (lf 123151745187880) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862875) (lf 1026926274868150326) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 9150593986731289870426) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453079196) (lf 327704) (lf 999917876343980080) (lf 1008911880453079196)) (node (lf 8412670172896167501956) (lf 15301640232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 16643981366) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522875) (lf 8191020978444014092300) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1400971) (lf 3244399) (lf 7305604288900155785236) (lf 1400971)) (node (lf 26941055131685) (lf 1035951066443415576) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 9150593961442522431532) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 112163608428616) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 125351036780555) (lf 999900282413105174) (lf 10403111059)) (node (lf 12550824083) (lf 7822320292945868685340) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 1144030862041055284) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905708339384) (lf 8412697198885266473044) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1279039888305586188) (lf 123151745466379) (lf 118759605174308) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 918836583665713192) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 1008918473160097846) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 9150621011627589025888) (lf 3277083) (lf 3277083))) (node (node (lf 12013887651) (lf 123151745187864) (lf 1071965575314260038) (lf 12013887651)) (node (lf 44535120453701) (lf 1053936877918650412) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 8265096210403906191418) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 7305604284502109274124) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 7453232280287582666764) (lf 1138821)) (node (lf 56627600613411) (lf 1053944574500093976) (lf 8560289158177139441734) (lf 56627600613411)) (node (lf 15638143177) (lf 8633913990591875072044) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738601) (lf 136351925076026) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385041) (lf 3391869) (lf 972874286467776532) (lf 385041)) (node (lf 3288719403) (lf 10469310492) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 126450682740788) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 136352864600136) (lf 974931) (lf 974931))) (node (node (lf 116558232961156) (lf 139646432870411) (lf 7674566195271317061658) (lf 116558232961156)) (node (lf 34638576050203) (lf 119857237147676) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1144037459110920244) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271902) (lf 136353669906516) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805829787) (lf 1144039658134208523) (lf 828759099599880230) (lf 10805829787)) (node (lf 14161600707) (lf 1053954470104891432) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 128649974693942) (lf 15772459235) (lf 15772459235)) (node (lf 3408169) (lf 666609718919331852) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 999900281742016524) (lf 4630814725)) (node (lf 57727112241189) (lf 13422362648) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456714) (lf 8633995055385167888428) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 59930565173323) (lf 8043735284817523802176) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695919) (lf 116553869885451) (lf 7674737328758622568468) (lf 1695919)) (node (lf 16040452267) (lf 1008892084880834588) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 1053947873035026484) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 8634058123372137234508) (lf 991349) (lf 991349))) (node (node (lf 153933305790484) (lf 102260353220619) (lf 8560027928508030550048) (lf 153933305790484)) (node (lf 69823350956091) (lf 918828887084204072) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 981886979388424246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 15435874390) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 981870486713761816) (lf 8560289140584953397286) (lf 53330676293661)) (node (lf 125908377182403) (lf 139646433148968) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 1035953265466703926) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 5903624713299868942348) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13422952580) (lf 3457383) (lf 8781650055176219508748) (lf 13422952580)) (node (lf 129204227498147) (lf 119852807929880) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249124496039062568972) (lf 11543429164) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742797) (lf 123158187999296) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879587985) (lf 954848888546885643) (lf 972865490508840982) (lf 11879587985)) (node (lf 105564995961004) (lf 7084387479601361141788) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1053954470104891444) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 9371999943915899535436) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 13690830859) (lf 8560036937906308562980) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 139646432870440) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479630) (lf 1116998268757737526) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162391) (lf 126458467762266) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 918828887084204056) (lf 1044939579503476798) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 15704342568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 7822284280641524072506) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 6051252713483388846100) (lf 42334217805837)) (node (lf 59926672416805) (lf 1035953265466703896) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 9371972904725949218860) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 8634031099575349706824) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 94561624227851) (lf 7453367393773962166294) (lf 14161240211)) (node (lf 1387172460461703188) (lf 112160655638556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354476007636) (lf 126450683002932) (lf 136354476007636) (lf 136354476007636)) (node (lf 1040507) (lf 9150566961834990714964) (lf 1040507) (lf 1040507))) (node (node (lf 10537361549) (lf 1026940568519524363) (lf 972881984123027492) (lf 10537361549)) (node (lf 106115691389089) (lf 12482723880) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 13690830902) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391773) (lf 139653010145376) (lf 3391773) (lf 3391773))) (node (node (lf 55528894275619) (lf 426008) (lf 999913478834339920) (lf 55528894275619)) (node (lf 12101532530700077023300) (lf 837764092583657516) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805726941351) (lf 9371900854828492554298) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457353) (lf 8191048000041778364428) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 7305676342096147333132) (lf 1204363)) (node (lf 56628540137507) (lf 954868679756480536) (lf 8781695125257353756746) (lf 56628540137507)) (node (lf 50032947060803) (lf 7822284272944942678060) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282128667113555558440) (lf 8412616123096857378880) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647199) (lf 3506557) (lf 909828289731313684) (lf 647199)) (node (lf 3154468903) (lf 6862963500321660567580) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 139646432886836) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007667) (lf 8265096220299510841420) (lf 1007667) (lf 1007667))) (node (node (lf 47830433718291) (lf 109955995058187) (lf 7453232287984164061210) (lf 47830433718291)) (node (lf 11585104749883086422042) (lf 123155772080156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794253) (lf 1117018059967332404) (lf 1794253) (lf 1794253)) (node (lf 1148553160883421374) (lf 1026940568519524438) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579287) (lf 15704612970) (lf 909828290939273254) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 981901273039798312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1008926169741606966) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 101165808181280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3440993) (lf 7453340366678639755276) (lf 1613957)) (node (lf 1333122667058085924) (lf 1035940071326973976) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535388921925) (lf 954857684774584364) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609002) (lf 981890277923536960) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 125351036649479) (lf 972888580119150612) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 10469408796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 954873077803057204) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 8486511192379956658252) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 12483387450) (lf 8560036935707285307424) (lf 32437673631771)) (node (lf 69823350956063) (lf 11543085096) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 1053944574500094006) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 1144042956669141078) (lf 3244301) (lf 3244301))) (node (node (lf 87046200935750735069642768) (lf 10469212184) (lf 7674638261661448142890) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 14630469672) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 1144039658134208566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 6493920523659648335884) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13422952580) (lf 3342697) (lf 7305586274501646270484) (lf 13422952580)) (node (lf 129205167055019) (lf 704536) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 8486484153190006341676) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 9371972915721065496640) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 1053928081825431563) (lf 8560027923010472411158) (lf 1543675923)) (node (lf 1466419) (lf 102265050841116) (lf 1466419) (lf 1466419)) (node (lf 1531287650685190164) (lf 116554004594740) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1693419988264583272) (lf 981901273039814740) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 981901273039798283) (lf 972870989006585892) (lf 1286173)) (node (lf 1144019871287689390) (lf 5771804712) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465621381278) (lf 1026930672914726966) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293463) (lf 9371999951612480929882) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 1035922479140667416) (lf 118760410644548) (lf 2886000675)) (node (lf 127007083520195) (lf 1144050653250650152) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 109963645616186) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 7674521151578461880332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 81000834017453136398098442) (lf 3506547) (lf 7305631310497920057364) (lf 81000834017453136398098442)) (node (lf 11068532857727317475340) (lf 15435874328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 9371999926323713490988) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 8412697192288196706376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004465171) (lf 11543085067) (lf 7674737329858134196246) (lf 29139004465171)) (node (lf 11437260579116744491030) (lf 8486457122796149047324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 139646433148980) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 9150593983432754987092) (lf 1007725) (lf 1007725))) (node (node (lf 720662262378037388) (lf 1117012562409111563) (lf 972886382169604132) (lf 720662262378037388)) (node (lf 106115624272032) (lf 1026926274868150312) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709622460577) (lf 981901273039798326) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 128658162139236) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 105557411676184) (lf 127557845844072) (lf 55528894341157)) (node (lf 119311039013063) (lf 954857684640120876) (lf 119311039013063) (lf 119311039013063)) (node (lf 8781695141208057757862) (lf 8265123232001670463546) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 6272613637970259607564) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 7674566187574735667212) (lf 155659)) (node (lf 94569074278532) (lf 125351036895256) (lf 972886384317087812) (lf 94569074278532)) (node (lf 14027399365) (lf 1053936877918666796) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 123157785346106) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835717) (lf 3449251) (lf 6493992585651732906004) (lf 112711552835717)) (node (lf 97318390243469) (lf 85765396955164) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 109955995058228) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696787118) (lf 9150593976835685220424) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46732801155093) (lf 116553870114827) (lf 999917874599149590) (lf 46732801155093)) (node (lf 1573049) (lf 981870486714236956) (lf 1573049) (lf 1573049)) (node (lf 12765696389844702937114) (lf 14630469684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529086) (lf 9371972926716181774420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612447) (lf 1117015860944044039) (lf 8560226089090658467876) (lf 6375612447)) (node (lf 5033730115) (lf 954873077803057192) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 14227767350) (lf 6778806307) (lf 6778806307)) (node (lf 3227941) (lf 136354877866086) (lf 3227941) (lf 3227941)))) (node (node (node (lf 873787397950750852) (lf 3440987) (lf 8781415867995595816972) (lf 873787397950750852)) (node (lf 88859811120685952352403462) (lf 12885426200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 109962706092076) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835899593) (lf 8265060184905422045248) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433745) (lf 3441023) (lf 1071957876316946452) (lf 1433745)) (node (lf 7449600047) (lf 8633850931400998748188) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 1026922976333217844) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 9371900864724097204300) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 119852807667723) (lf 7453277323980437848090) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 9371981903129110954012) (lf 104466155454634) (lf 104466155454634)) (node (lf 1745101) (lf 1117021358502264884) (lf 1745101) (lf 1745101)) (node (lf 3260675) (lf 1026943867054456918) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 85764591550488) (lf 1071957877524906022) (lf 14966841503)) (node (lf 55530505183301) (lf 14227767336) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139264581) (lf 1117012562409111606) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178801) (lf 114361558327376) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 8781541968785162420236) (lf 13221666949)) (node (lf 58827831877675) (lf 981901273039798296) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710733) (lf 116559775957036) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411765419) (lf 8412697187890150195264) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187981) (lf 139646432641035) (lf 999917874464931860) (lf 1187981)) (node (lf 35737416605713) (lf 954848888547098652) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 1117002666804314164) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 125358016593996) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 1144019866924613643) (lf 1044936279357980704) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 105557411659816) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424395685918) (lf 954868679756480566) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 8486511200076538052698) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454609) (lf 109955994943512) (lf 118759605272624) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 15033172008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127558718603460) (lf 15704342582) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 614411) (lf 3506539) (lf 6125012668180596998164) (lf 614411)) (node (lf 8633913990596238000266) (lf 14630469656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936861435992506508) (lf 8412724198492798189612) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324271) (lf 136352327729216) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 109955994943499) (lf 909828289865531414) (lf 10403094675)) (node (lf 3959873587) (lf 8633941003393546321948) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1053958868151468084) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775325369) (lf 1117009263874195540) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279039888305635348) (lf 14228217940) (lf 882806693040783396) (lf 1279039888305635348)) (node (lf 1581121) (lf 136347495350312) (lf 1581121) (lf 1581121)) (node (lf 193520556818464) (lf 954875276826345526) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522841) (lf 125359358771296) (lf 3522841) (lf 3522841))) (node (node (lf 11476983971) (lf 112155286732824) (lf 118760544862278) (lf 11476983971)) (node (lf 126457663258823) (lf 94563771777068) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407277777123) (lf 112162668904506) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 828747003226963980) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 972867688861040652) (lf 548883)) (node (lf 125355869642884) (lf 139646432886808) (lf 972891882009526342) (lf 125355869642884)) (node (lf 128107668971721) (lf 7527109346167288709164) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500754985) (lf 8634112156672061128762) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 828753600833699860) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 981870486713860124) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040714439) (lf 119852807667764) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 126457259802696) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 425991) (lf 7231844337501482516506) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 1053928081825906716) (lf 16644571321) (lf 16644571321)) (node (lf 14698504347) (lf 1053965465221333044) (lf 14698504347) (lf 14698504347)) (node (lf 140204310388927) (lf 128657088397396) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 15301640199) (lf 8781695104366632828964) (lf 4228112407)) (node (lf 14161584323) (lf 112155958018088) (lf 14161584323) (lf 14161584323)) (node (lf 7181459523) (lf 123151745466422) (lf 7181459523) (lf 7181459523)) (node (lf 3260711) (lf 9372063010803357253738) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 882806691430170636) (lf 4630618117)) (node (lf 15436464295) (lf 109956934729752) (lf 15436464295) (lf 15436464295)) (node (lf 129207314768067) (lf 8043699245025388494892) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080077512) (lf 112163071557696) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695883) (lf 2684551179) (lf 7674728321559367811092) (lf 1695883)) (node (lf 16040468655) (lf 900805692213329948) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 918839882200645684) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 1117004865827684428) (lf 1859763) (lf 1859763))) (node (node (lf 1294487) (lf 1138742) (lf 6493992592248802672672) (lf 1294487)) (node (lf 1564735) (lf 94561624227880) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 918836583665713206) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1053967664244621398) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 864776894657298456) (lf 972891879862042662) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 126450683002920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 1053965465221333046) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326257) (lf 1071978764957499486) (lf 3326257) (lf 3326257)))) (node (node (node (lf 581639) (lf 3539301) (lf 8560199054298754662412) (lf 581639)) (node (lf 102816082665643) (lf 14227767320) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124497688531386436) (lf 1008900880974135340) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857655943338) (lf 9371927879724791709760) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1319057) (lf 837755296490422283) (lf 8781695095570539806740) (lf 1319057)) (node (lf 11215908654132681310224) (lf 10469425180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 1008918473160097844) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 9150621000632472748108) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073885339) (lf 112155958018059) (lf 1044953871544025120) (lf 120409073885339)) (node (lf 106115691405471) (lf 125351036878888) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862863) (lf 1035933474257109046) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 8634103167064992415834) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773776) (lf 136347495235608) (lf 936853188446388286) (lf 8265006124671624773776)) (node (lf 1630279) (lf 1117018059967332392) (lf 1630279) (lf 1630279)) (node (lf 127558718357668) (lf 17046683702) (lf 127558718357668) (lf 127558718357668)) (node (lf 3244351) (lf 8559955859918876213260) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1663115) (lf 3285391) (lf 7674539170375017906196) (lf 1663115)) (node (lf 26941055131661) (lf 1053965465221333016) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8634103141776224976940) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 8043735289215570313288) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013723795) (lf 327687) (lf 1044936278686892054) (lf 12013723795)) (node (lf 102266595197074) (lf 109961632350236) (lf 102266595197074) (lf 102266595197074)) (node (lf 136904298930377) (lf 119852807929908) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708208312) (lf 8486484175180238897236) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 88521223397517) (lf 704523) (lf 999900283352629284) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 954865381221548072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 1026932871938015286) (lf 15101321377) (lf 15101321377)) (node (lf 3293467) (lf 128657893703776) (lf 3293467) (lf 3293467))) (node (node (lf 15235113123) (lf 125351036878872) (lf 936859785516154954) (lf 15235113123)) (node (lf 57729259987013) (lf 11543150636) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 8412670162993851039802) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 7453178237092054122508) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 8191102043237306908684) (lf 1204357)) (node (lf 30239724216359) (lf 12482723864) (lf 8781650087062056714310) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 9150422824656682041388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731139051561) (lf 139650460008506) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385035) (lf 3416479) (lf 855785094202769428) (lf 385035)) (node (lf 3288719399) (lf 1116978477548240924) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 128649974431796) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 139651399532616) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 102258474139659) (lf 972865490777276442) (lf 954848892909928580)) (node (lf 11585104751532957909034) (lf 9371927859933582409756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 1035953265466703924) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271870) (lf 139652204838996) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829783) (lf 15435874315) (lf 855785095410728998) (lf 10805829783)) (node (lf 15235342531) (lf 13690830888) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 704566) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 792710508485935116) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3342687) (lf 1044936278015803404) (lf 1155205)) (node (lf 57727649128487) (lf 954875276826345496) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058123378647646346) (lf 112161729380396) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076801099) (lf 8412670166292385923136) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 927837191354318986) (lf 5771558923) (lf 972886381095862292) (lf 927837191354318986)) (node (lf 12819226791) (lf 1026906483658752028) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229187940496) (lf 12885426228) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958565) (lf 119860458373196) (lf 958565) (lf 958565))) (node (node (lf 153933775577110) (lf 981886979388424203) (lf 6494001599448057430048) (lf 153933775577110)) (node (lf 35738356211759) (lf 94563771711528) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034719) (lf 1008908577555300406) (lf 53332690034719) (lf 53332690034719)) (node (lf 3383707) (lf 1117019159478976598) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 1026906483658555416) (lf 8781650069469870669862) (lf 53330676293657)) (node (lf 125907840344261) (lf 1008926169741606952) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 1053967664244621366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13422952580) (lf 3178857) (lf 5903633724897170210836) (lf 13422952580)) (node (lf 129205167038635) (lf 123151745466392) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124497688531337228) (lf 1116987273641639980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742765) (lf 8486529200181396406336) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027071633) (lf 85767678558219) (lf 828752501456273430) (lf 14027071633)) (node (lf 97318457409680) (lf 8043618171436002656284) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531287650685304900) (lf 13690830900) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114783975) (lf 136353133035596) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 13691347020) (lf 828755800930730020) (lf 8043492070650799079562)) (node (lf 140200551866543) (lf 102258474139688) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008928926708908190) (lf 918844280247222326) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 9150621008329054142554) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 954857684640038936) (lf 1071961177267748926) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1117021358502264872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 8412580091001303466042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 7010438364923710062604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 6125039689778361270292) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 1053967664244621336) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 126455380754476) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 116561655005256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 954857684640038923) (lf 7674728322658879438870) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 954848888681562140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354006204616) (lf 128649974693940) (lf 136354006204616) (lf 136354006204616)) (node (lf 1007723) (lf 9371927890719907987540) (lf 1007723) (lf 1007723))) (node (node (lf 10805813397) (lf 1053962166686400523) (lf 8560145024297365651492) (lf 10805813397)) (node (lf 106115691323553) (lf 1116994970222805032) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101272273) (lf 1117004865827602486) (lf 15101272273) (lf 15101272273)) (node (lf 3440925) (lf 9372063005305799114848) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 136347495333912) (lf 1044949475108126800) (lf 29140078370853)) (node (lf 119310502125765) (lf 864785690750533676) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143297191) (lf 1026922976333447226) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 8781343810401557757964) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 7453250294686092181516) (lf 1335435)) (node (lf 56628540203047) (lf 105558888153112) (lf 1044953874765250640) (lf 56628540203047)) (node (lf 58829979623499) (lf 8633941012189639344172) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196222757367775272) (lf 109964048269376) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647215) (lf 3539325) (lf 936849887495585812) (lf 647215)) (node (lf 4228243499) (lf 7822194192156302082076) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 864793387331960884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 8412670172889455689804) (lf 811091) (lf 811091))) (node (node (lf 47830836387863) (lf 112155286749191) (lf 7231889373497756303386) (lf 47830836387863)) (node (lf 105015911276715) (lf 9371954881531346681884) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794205) (lf 1144039658134208564) (lf 1794205) (lf 1794205)) (node (lf 3162371) (lf 1035947767908483158) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 1144042956669141003) (lf 936849888703545382) (lf 12819095707)) (node (lf 1613893) (lf 1008922871206674472) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1026940568519524406) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 792723702625468452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 8191210129628363997196) (lf 10000375941)) (node (lf 1333122667527872548) (lf 1053954470104891416) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 59928820162635) (lf 8043735273822407524396) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288167125515646877738) (lf 1026926274868330560) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5435957261) (lf 125351036649483) (lf 8560199058696801173524) (lf 5435957261)) (node (lf 1450033) (lf 1116978477548339228) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 981894675969933364) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 8634085144969901506636) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 954868679756480523) (lf 972874287273082912) (lf 50031738724379)) (node (lf 69823216705591) (lf 1116987273641295912) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 12482723894) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 16643981398) (lf 3260685) (lf 3260685))) (node (node (lf 106113677910173) (lf 1116978477548142616) (lf 972874287944171562) (lf 106113677910173)) (node (lf 125907840311429) (lf 1117012562409111592) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304034852) (lf 1053968763756265526) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 828743704692031500) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3359083) (lf 7674521155976508391444) (lf 1138699)) (node (lf 129205167022243) (lf 139646433148952) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980293) (lf 8634058105779951190060) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 126456722931776) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 10469212167) (lf 828753600967917590) (lf 1812111379)) (node (lf 3691421747) (lf 9371783744745506291740) (lf 3691421747) (lf 3691421747)) (node (lf 14564368581) (lf 981901273039798324) (lf 14564368581) (lf 14564368581)) (node (lf 1693419988264583272) (lf 1008922871206690900) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236565) (lf 1026937269984591883) (lf 828759099465662500) (lf 18143888236565)) (node (lf 1144019871287689374) (lf 125351036895272) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1144036915530023070) (lf 1053952271081603126) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326231) (lf 136354072559706) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 1053936877918584856) (lf 999906881764573252) (lf 11208532131)) (node (lf 127007486189767) (lf 94561624293420) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 918836584336949306) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 8781325796003048243212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 7674566191972782178324) (lf 81000834017453136196747268)) (node (lf 11068532859376786243596) (lf 15704342552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 136350985551916) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 8634058121173113978952) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122323) (lf 3624304651) (lf 8560181045397803286550) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 8634031075386093895708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1008926169741606964) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915397509228) (lf 8486529211176512684116) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1302559) (lf 1144034160575987723) (lf 8560181053094384680996) (lf 1302559)) (node (lf 106115624206496) (lf 1035933474257109032) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 1008922871206674486) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178785) (lf 9371999957110039068772) (lf 3178785) (lf 3178785))) (node (node (lf 55528894275589) (lf 112155286749208) (lf 130856380727406) (lf 55528894275589)) (node (lf 14027399367) (lf 94563771793452) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 8412697184591615311930) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 828750301761896460) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286731) (lf 3293521) (lf 972865489837752332) (lf 286731)) (node (lf 125355869642914) (lf 126450682740760) (lf 972891881875308612) (lf 125355869642914)) (node (lf 128107668906181) (lf 11543167020) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731273498697) (lf 8634103149472806371386) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552966797) (lf 3473785) (lf 828752501322055700) (lf 112711552966797)) (node (lf 96768634470564) (lf 85765531172892) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966972619) (lf 112155286749236) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712428351662) (lf 8486529204579442917448) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801187861) (lf 5771788299) (lf 6051252716781923729434) (lf 46732801187861)) (node (lf 16644571321) (lf 1008892084881113116) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 1117012562409111604) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902398014) (lf 126458065109076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 999917875538673700) (lf 2080595991)) (node (lf 5033746499) (lf 1026930672914726952) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1117009263874179126) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 139653412798566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3473755) (lf 828759097855049740) (lf 1089541)) (node (lf 11678310562) (lf 1144019866924613656) (lf 11678310562) (lf 11678310562)) (node (lf 129206375243971) (lf 9150485875051465343020) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355080093924) (lf 8412634137495366893632) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 3506559) (lf 972881983049285652) (lf 1695889)) (node (lf 11879702699) (lf 94568469331996) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 1035930175722176564) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 1026932871938097228) (lf 2023635) (lf 2023635))) (node (node (lf 10604437650) (lf 123151745204235) (lf 936849887898239002) (lf 10604437650)) (node (lf 104466155454618) (lf 128653330300956) (lf 104466155454618) (lf 104466155454618)) (node (lf 1745053) (lf 1144042956669141044) (lf 1745053) (lf 1745053)) (node (lf 3293443) (lf 15033172054) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 774704900767711256) (lf 972885282792177702) (lf 1318945)) (node (lf 55531042054213) (lf 1117009263874179112) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 1144034160575987766) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211569) (lf 14497022075) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 7674755338759085572108) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1026937269984591896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 9150539918246993887276) (lf 59928820162629) (lf 59928820162629)) (node (lf 129207851638955) (lf 8486484164185122619456) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 774704900767711243) (lf 1044953870738718740) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 85767678771228) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 954875276826345524) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 9150611993433217990732) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 1117002666804314119) (lf 972888580924456992) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 116553870114856) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 105558888153142) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 8634085152666482901082) (lf 3244303) (lf 3244303))) (node (node (lf 864779649745649808) (lf 116553870016536) (lf 1044936280431722544) (lf 864779649745649808)) (node (lf 8412670170696942895236) (lf 1117015860944044072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127558718603428) (lf 1117021358502264886) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440955) (lf 7674512144379207122956) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155211) (lf 3162479) (lf 828747003763834900) (lf 1155211)) (node (lf 8633913991695749628042) (lf 1144034160575987736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 8634085127377715462188) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 139650862661696) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 112155286634507) (lf 936849887629803542) (lf 12013707411)) (node (lf 3691405331) (lf 105563585773596) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672278) (lf 14227767348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136904835801273) (lf 1144030862041071700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279039888305635340) (lf 1144030862041055243) (lf 891813892295540772) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 139646432886824) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 112155958018102) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195163) (lf 9371972933313251541088) (lf 3195163) (lf 3195163))) (node (node (lf 12013854883) (lf 116553870114840) (lf 999907981276201030) (lf 12013854883)) (node (lf 126457663250626) (lf 981879282806980652) (lf 126457663250626) (lf 126457663250626)) (node (lf 128108608643239) (lf 9371864826031473524794) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 7010456379322219577356) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 8560027917512914272268) (lf 548899)) (node (lf 1368103) (lf 864793387331960856) (lf 8560226107782356140102) (lf 1368103)) (node (lf 14564335817) (lf 8043618180232095678508) (lf 14564335817) (lf 14564335817)) (node (lf 57731273269289) (lf 126456320278586) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 972868788909555732) (lf 7527046286980775231620)) (node (lf 96768634421388) (lf 1026906483658653724) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040845519) (lf 123151745204276) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 128656283091016) (lf 1007735) (lf 1007735))) (node (node (lf 85771907383428) (lf 425995) (lf 7305631313796454940698) (lf 85771907383428)) (node (lf 16644571321) (lf 10469687324) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 15033172020) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 9150639019429028773972) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596055) (lf 15301640203) (lf 828755801064947750) (lf 6375596055)) (node (lf 15235326147) (lf 981896874993221672) (lf 15235326147) (lf 15235326147)) (node (lf 7181459491) (lf 125351037157430) (lf 7181459491) (lf 7181459491)) (node (lf 3309863) (lf 139654620758136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 909828289194442764) (lf 2483200005)) (node (lf 126455515504802) (lf 981894675969933336) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 8265060173910305767468) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 9371864829330008408128) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 3624075275) (lf 972885281584218132) (lf 1433759)) (node (lf 11745452199) (lf 918820090991247388) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 954868679756480564) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 1144026463994560588) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 918836583665713163) (lf 828752502127362080) (lf 18143619768341)) (node (lf 35738356244535) (lf 837764092583575592) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 954865381221548086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 15301640278) (lf 3449251) (lf 3449251))) (node (node (lf 53328528777241) (lf 900805692213133336) (lf 999917875672891430) (lf 53328528777241)) (node (lf 125907571876035) (lf 704552) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930430971941) (lf 15033172022) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375413) (lf 5534689831825006821388) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490069637) (lf 3359079) (lf 8781559983183671934988) (lf 13490069637)) (node (lf 129204361732267) (lf 1117009263874179096) (lf 129204361732267) (lf 129204361732267)) (node (lf 12248998395249496195084) (lf 1026915279752052780) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 129207784521898) (lf 8412724209487914467392) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1450129) (lf 864776894657298443) (lf 828747003898052630) (lf 1450129)) (node (lf 106114751783085) (lf 1116978477548355612) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1026932871938015284) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 128656551526476) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073901723) (lf 981896874993221643) (lf 828753601907441700) (lf 120409073901723)) (node (lf 140200686117051) (lf 426024) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 1053947873035026486) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 125358956118106) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079184) (lf 94561490010136) (lf 118760007991358) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 1144039658134208552) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1144050653250650166) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 8781316788803793485836) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155085) (lf 3309935) (lf 972862191839690772) (lf 1155085)) (node (lf 24741897609229) (lf 15033171992) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 125355869110316) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 8412670170690432434248) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161207443) (lf 327691) (lf 1071957876451164182) (lf 14161207443)) (node (lf 29140480991253) (lf 7822338307344378200092) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454554312) (lf 123151745466420) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531562716496056) (lf 8634058127770183745620) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805813403) (lf 139646433148939) (lf 1044936279626416164) (lf 10805813403)) (node (lf 175926222913568) (lf 102260353220648) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 1035940071326974006) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 9150639026026098540640) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 126450682724376) (lf 118760813297738) (lf 1351717)) (node (lf 57729796874311) (lf 1116987273641361452) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 8634031091878768312378) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 7674539165976971395084) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 828755799320117260) (lf 1335429)) (node (lf 56628003282983) (lf 1144016568389681176) (lf 8781695123058330501190) (lf 56628003282983)) (node (lf 1663051) (lf 9371783753541599313964) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 9372062984415078187066) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385031) (lf 3441021) (lf 882806691967041556) (lf 385031)) (node (lf 4228259887) (lf 774704901304713244) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 442420) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 9372062992111659581512) (lf 1007715) (lf 1007715))) (node (node (lf 116558702747780) (lf 105557411676171) (lf 7453223280784909303834) (lf 116558702747780)) (node (lf 11585104751532957909018) (lf 8412724189696705167388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843419) (lf 1053967664244621364) (lf 1843419) (lf 1843419)) (node (lf 140204243140798) (lf 9372062998708729348180) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819112095) (lf 1117019159478976519) (lf 882806693175001126) (lf 12819112095)) (node (lf 14161633475) (lf 1117004865827602472) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 136347495612470) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 101165002874900) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3375457) (lf 1071957875780075532) (lf 1220741)) (node (lf 57727649128485) (lf 981896874993221656) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 9150503889449974857772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 8634031095177303195712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 119852807421963) (lf 8560181044298291658772) (lf 1187857)) (node (lf 16040452263) (lf 1035913683047710748) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1144019866924613684) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 9150566957436944203852) (lf 958549) (lf 958549))) (node (node (lf 153933775577108) (lf 1026922976333217803) (lf 828753601639006240) (lf 153933775577108)) (node (lf 35738356211743) (lf 1008900880973791272) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701911) (lf 1026922976333217846) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 1144040757645852758) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 1035913683047514136) (lf 828759099868315690) (lf 53330676293649)) (node (lf 125908377215173) (lf 1035947767908483112) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 15301640246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1638532) (lf 3228009) (lf 6124994653782087483412) (lf 1638532)) (node (lf 102816082649251) (lf 125351037157400) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 1144008871808516140) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 8634103152771341254720) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 981870486713761803) (lf 7674584207470803320854) (lf 14027202705)) (node (lf 105564995960976) (lf 8412553052910864777244) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531287650685304852) (lf 1117004865827602484) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139654621749478) (lf 139651667968076) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 8043618172539944263818) (lf 1144026463994478603) (lf 7231889378995314442276) (lf 8043618172539944263818)) (node (lf 140200551866527) (lf 105557411676200) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479582) (lf 981894675969933366) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 128657491050586) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 981879282806915096) (lf 909834889216999492) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 16643981352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 8486367067296275890234) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 7231799293808627335180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 828750302298767380) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 15301640216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 128654404042796) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 9150539933640156676168) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 981879282806915083) (lf 972885281718435862) (lf 1220629)) (node (lf 1387172460461588500) (lf 8043735265026314502172) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007624) (lf 704564) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007707) (lf 8634085149367948017748) (lf 1007707) (lf 1007707))) (node (node (lf 10805813389) (lf 14630469643) (lf 7674728330355460833316) (lf 10805813389)) (node (lf 106115288670369) (lf 1144016568389681192) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272225) (lf 1144026463994478646) (lf 15101272225) (lf 15101272225)) (node (lf 3473693) (lf 126459138850916) (lf 3473693) (lf 3473693))) (node (node (lf 55528357437477) (lf 139646432870424) (lf 1071971072872398928) (lf 55528357437477)) (node (lf 128106595147973) (lf 900814488306368556) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 12482953274) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 6051252709085342334988) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 7674611223571009454092) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 981890277923356696) (lf 8781650092559614853200) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 105564659515436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 7822338327135587500096) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 118759605043220) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 774704903586414620) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 918836583665713204) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 8634031101774372962380) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 112155286749195) (lf 7305676349792728727578) (lf 47832447000599)) (node (lf 105015911276699) (lf 125354795368476) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843413) (lf 15435874356) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 14630469718) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 16643981323) (lf 118759605190694) (lf 14966579355)) (node (lf 46734412128323) (lf 1026937269984591912) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442819) (lf 1035947767908483126) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 101166210785318) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 7453367388276404027404) (lf 11074117765)) (node (lf 1400875) (lf 13690830872) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8412670155297269645356) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176132714901618730) (lf 1053947873035206720) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288604689) (lf 196615) (lf 8781559987581718446100) (lf 3288604689)) (node (lf 35737416622125) (lf 1144000075715215388) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 1008916274136809524) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 123158993305676) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 105558888153099) (lf 8560081971703559094304) (lf 50031738740763)) (node (lf 69823216672815) (lf 1144008871808172072) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418591) (lf 1116994970222805046) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 17046683734) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454623) (lf 1144000075715018776) (lf 936849888971980842) (lf 123708011454623)) (node (lf 125908377182341) (lf 1144034160575987752) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425509) (lf 15435874358) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 7010429357724455305228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3391851) (lf 972859992816402452) (lf 106507)) (node (lf 6862972516324592599178) (lf 1008926169741606936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 119858310889516) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 9371981922920320254016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 10469212171) (lf 972868789043773462) (lf 1812127763)) (node (lf 3959857203) (lf 7822284264148849655836) (lf 3959857203) (lf 3959857203)) (node (lf 972894631594852500) (lf 1008922871206674484) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716307161204) (lf 1026937269984608340) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888236557) (lf 1053958868151468043) (lf 7231916400593078714404) (lf 18143888236557)) (node (lf 9371810785588751483038) (lf 126450682740776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 13422362678) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 139652607492186) (lf 3408153) (lf 3408153))) (node (node (lf 11476967587) (lf 11543085080) (lf 1044942878038360132) (lf 11476967587)) (node (lf 113263121064130) (lf 837764092583641132) (lf 113263121064130) (lf 113263121064130)) (node (lf 108203214782563847118798886) (lf 8043699252721969889338) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 972865490374623252) (lf 95118293082253)) (node (lf 97318390292645) (lf 16643981336) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 139649520484396) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983758) (lf 119860189937736) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 29139004497941) (lf 102258474123275) (lf 7674755344256643710998) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 116558702215196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1026940568519524404) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 8634103163766457532500) (lf 2089087) (lf 2089087))) (node (node (lf 2214846491) (lf 1026943867054456843) (lf 972888581192892452) (lf 2214846491)) (node (lf 106115221553312) (lf 12885426216) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859683) (lf 1026937269984591926) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 136354743648356) (lf 3211553) (lf 3211553))) (node (node (lf 88255274378863047984037892) (lf 116553870131224) (lf 1044957171689521246) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 981879282806997036) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266164902) (lf 8634058113476532584506) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 7231844329804901122060) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p36392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c05982d4a767037c17c9346a7631b3c92453af8a5e37e29d6c0a705ad4eae15986848e9b1d3404f53a990fa1c8a9d3c70106914e9605180af05a94e8e31b8422a743158492e539f8e86027a106c20d044121de44a88770d452d561998b54a73b047c6fc539b86260d0a9ccc36705994e5e2b084a2a6474c8c11147cf90da1f3a9cac7570ed14c5e008809f262e1c823cdc8330f354c6e035931aa7271584236925ca723068c09447e590fa1f929c7c1df05154e360ca81288fe31f4c3f8538b86e20b5a99cd339013d4e2601f8283270f077c10247458e8a027a98cc313013e4c640a1538586ee0c3a92ec09f094649743a153838db20c2a123c313048d4e06260852f0a054dfe2978f66a6fb0674155835ea6eb02bc9ba537b80c6091a9aec6b326b94de6161836ea6ef228c3e2c8950f894dd605182d6a6e700dc9385371806e4a629b7c6e7061d4db606982d6a6d720243e987408e7f1e6c419873ea6d30aa416b4afd91061f62396c72d10112ae657e89f119ca040455c4afda6d203fc0828afca6d3292c08389b8a6cf20cc3934285850a0b529b2c2a9044d1b7636e93638dfa220444a8892a6c31ed43cac8730f29038e071812a8dbf1acc25d86de8e631cc4409535f896a15929aec6bd0db94d6e4518823912a208a441c88511051d2e3a5809ea6b3207441f88a6901b225440647d58d720b7c17947c386d21f543e147078d8e14dc383535785be0bc29aac19d06c54d4e172833d062d227e450889f25d14d4624180b4a5a31ae4968534f8342049a968c2df25a14a5e01c9296a69b076c2ed8224a69721f43c55349834204b29a3c049013e4c9409252d185e24b4418b534591421f0a3d3c6b905e24b9c36e47978f2e1e9c1644739911e1ce29a1d3070591492635186fd249221d29a0c7350e0d4cfe359873525d14cce031804b03b64ccc1248789267b223c3cb5323a6461e2a99dc04b26654ce63a1888d0e6d4cde05d827105911cb604f872d0e991d1e3a3809e8fd721f43f553358f1e20cc3f7533383b60882998c38709c60f5a997c03924d94cb603a82c70e721e9e44787a6a65700dc028532980da4c9e23e80b48eaf21f43ab53258eae4c8e43e87468f57027c3a582cb0e531ca43d55321807e08123a9c88d0ea54c7e0fc8beca63b0ad4113476b90da1daa3b3c88f0ecd4c6e0ef82668fcf22343f353198ece4c5e4478744a62b1df40dd415780d2055a989c0c500a11d663ac886d0f191d3e447874ea6231ca43c7530f9146217e44a885e841b1e3c04f87290e95081e103801704194c36204805682b301a40ac530b83b6087a0acc0eb02b14c261639307813e1e944468742a60b028c0528362a6070ad4980c1dd044d4bfe35e870525fb48ec36d52fb87120f8a97cc0190046081292ac03b24a94bde36292f58e0a1cd644f87351123224437e523d819e0b523e0c06902b10d7635e923c86b70d74057835a8e671ccc3e052d1a5a21f0a979c1e703d21ac2978c21921bd4bbe31186e88dbf135c40986df0e631cc444452ed835e1592975c13d02c94ba635e92d4a57b4af43e152e791021ec644a87b08e5f220c39787d906d14b9615e83688e3f1c7c400849ea5c71b2c1e784e4a5c302cc2ad47d58e6a1f5296fc6c90e0d4b760da836aa5b71f543ddc8a10f754b66406889510714b5e0d9836aa5ab1bcc38347b38f660dac39787d8a5a7227c968c8a10f5d4b3e17992818dfa4a043d952cd8d661b7a965c11f05fd4b2616e821905f921e643c86a2a58f1dd4407c885101d208641088a10ee14b1636887148ec71cc43b152c3905220fc3e452c190164afe4508820a57b228443f52bb8e5e1efc17f52b99016205e4508816a56f0c9c19482e904c14ad63ba92b3910a1eca958c6cf255f047c27352ad8562097a955c2af04c14aa636d92a78ac612d64418885107512ae25580a709694a96364833905f94a8e35b84b909a94a8600a802107854a7e0f081df06554a76193832b00d6077c1588260a5370d3c1935299819e014294ac51f25294a5e2098056a52b072c0e4819706f14a4e073810ea4b30e4492c529180da12141c88436a51f383c3068b72a51b043c00f820a8f0f0b243c3888d0f494a2e05180a70aa94a2605380b10391014e0668052a50f1fb4942c86d0eb14a0e37e88472503221444b527f83c2078c358527d890a0f7a93dc6d10aa549e637486d307cd49de06a840f00a549d624780b4a4e706642aa46ef8da61bba938c0cd00a149be06681d18812014a0e5c1d10146072a936c41100a949ae27686f0a4d31b443765267890212ca932c2d7015e0732931c0cf00a949862058054a4bf034c1bb82d6a4bb2234400525b855a1a1a92cc06d090a10ba2abc1990ada07222a9c5570162154a92bc47f07fa0f8292ac0d1080a014a929c47f07fa0f7a928c6fd06d2224c44a87d6a49f1bdc20e8653249b1404925c6fd104249264508890a48f079412f52458d661b742db8881108b2254422427984f2490e37e87a310e62262920c6f7083a141a91fc4a5095202d291ec6dd0e0a48ee43f92399142227a91bc6b30d821b7a91ac0f302a948ce35986170dc148c635986c30dbd48be26484cb004948b635986df0d2a0bc2915c65517a548a637c82e5065e0c52117c1e5055e08ba913c6f70a5e13042805225843208e236dc6b30db5) (ReplayFast.packedGroup 6 0x1664324545b852e0d9c3a587d10685516605d8443005a4bfaa2bd04f0bb64102a2ac0350111514e15684830d055146075938ca89f174c335544d80ea509c0dd544b819e498601d92608e7f0a6c0ed873ea89302f4016844900f1511e2078058a7d316849f4544589f61552a21c6ff0ab95106989817a87270e541c986b0a633018c14e93188af715ec255543f90da2094280543d87fe0152a1dc01f021d50e633b8712a86f4d3ca1ac01500a14c563a99314a867164c2e25431862606240a1477f8ece1dfc0dc542f869a02d2a16c2ab034a4f32a0fc1a5283d1a16343868528571664327542987060f429f6c1a127d9509e39c877ea84b088400783d2a82f123ca0b542389160f9aa10c2950baa19aaa0fc2b924e9507624583e4a837164c327541989160f7aa0bc7112805505616f8314a827112403b526d81a249b2a08d2bf106e158aa07c47f07bd503617887b10fae0da2a05c123250a1c92a04c3890785501e14a85d50f0f1e1c110540589c60492a01c2b90d0d500605f8796a7ff1c442ae85170ab54ff60d28554a7e34fc41ac53fb87120f9a9fcc31106b14fde39587aea7eb00e402853f38e220d7a9f8c2b90e254f7e2eb93c787060f4a9e1c20503c6193a949c7110ab51e5e1498796911b207435146e3911a4a4c08785bf01d21ac4371830a8e7f01d439f8248871f1bf43ee836a871b0e3c1c686b0a767062c41f53a388de127a9cfc2fd27331eec3d75397852609ac0eb87978f2e09229a9c7350e054d3644b883d0ac54cce0219332a683149c0895323852a08c405d802b04e24c8a99fc44d0ffe225a99ac4bb07461352999c1130a4e043a998c6e70c55088e111932da66a0f4a991c05f26594bfe02f93c6841b012c10652df80964c8a968c6f326814a5602593de848f018c123528d88da4e5a932c2972731228603293a2913b01949e1489b85424eca44cc04d26992256239933091271bcc99f435d8de60d72447c52725292236021928c910b034c93241218302048243ec29b266521e637c92d090e71be49a948718de64bfa437c6f325bd18fe37a863e8c7b1bd431e463b8dea18ea31cc6f50c71141637b85048a031bdc28045b98d6a16e22ddc6b50b75050e0308142843f012c10f407980be01e203ec05f00f909260318248828b01840a2414780c2051a1e9c04d07a501d602f80748843019421043d1809a0f421ebc04d07ad0f5602683d4844b012c112422180960882111c04b04450496024812482470124091441f80ca107a03bc05f00ed01ee02f807a85eb1ae417a42f38d720bca17bc6b905ed136e35b84da89b31adc26c44d78d6e135a178c6b905e1092e031824a8847019421147038de61c0a18ac6f90629141e37b85068a071bdc281431b8df20c6a18cc6f906310c5e37c83168dc31acc37044d58d6e1352382c6f30e091c2637987088b7b1ad42de45b58d6a16d22dbc6b50b6d21b644288789037221440d47bf910a1efa3b0c8850ec1211e442884690cf225444947fb912a1fea3cfc8950f3d1dce44a87728e4721f4391485790fa215a3c2c87d0f091d4643e8750907f22349cf471d911a1c723efc88d10cd1f763ef87dc8f971f7c3e547b98fbe1ee23bdc7df0ef51d963ef8764907b20fc41e4829907e20a240ec83f1039204e41f88128fff20fc3ff4779907e1de2431c87310c5214e43988528ffb21cc3fe47f390e61fca424c87310911cae450872a90bb228442e484f9142213a3e9c7d310e1216e3e9885a906b1f4c41a48098fa62022419c83310dd21664198858906321b4418478390da1e0a390c88f0e411f8e44787e28dfb227437e489791361bf2449c8930df921ee44c86fc90eb225c37e46a390f61a8a395c8750d45004639580108e4f1c9c00847258e4a0042391c72300211c8639080108e3b1c7400853ef8626062414e8342a7d705fc9f553578d724d5a9c0c6f727011c1e3798706a55701ac95552ad80d64ab2949c043252510be036842e811f019c047408b80ce022a218c06d086110d6036843484cf01ac133425f80d6097a130c06b04c1098e0358262a48f01ac923426580d60992044c06701110236033808ca46b01a491a415580d205520a9c06902a549f61c8927ca4c700e4931532f81a24cba937c03b24dd4fb615c9350873716541cd53eb80c203740ae8142a7d3167c01247a38f6a21cc3d142c7852e02fc1b382c6824f065409353e78af6072a9f2c36506094f8e0cc857103914f862b881ca8f9b1d5c3e6539b8ae206642ad530ba512156a3e8c8330fa11e2e150804b03124e6c3c5930aa7bf0a840c4831326160d243c5c78b10fa1f329b3c53718951fe63e987f88f1f00449b3878e8243036c0978120a7bb032416b53db832a02d2104c1dd04114f6605180a70ab94a6601c9298a7af1b2492453d5807201523a4c4ff2491027e3a4809ea62700d498953d3807249c29e8c40100a94f3e06b847f01694f3606b93cb890202d29d4c01127521cea9e4c01700a14f1e99c807895a72b0419c8ad2824f049c00a927080b700ec02d4743855a0b5a38fc09f0e3e1d0a9e2c7670fd14f0e1c393a2a6474c8c04f53c181ae4ef29dfc7e90feb223c3fa53bd80d60a9c05a443380da10ca9ddc0d303914c9604f9325024510de0368436a7732f445e9865f17b14ede15480b4a767062403093b2a76b)) (q (ReplayFast.packedGroup 6 0x443c0b090009fd7058c0ae8feaac231b84b07c7312545583635e8702ac1710a43245609870e107ab03c8812c0b1ec4178540d83f24d5a911c7b30fa9485636886eaa427041426d51b585ba50328d9d57b05e104961128759024946ae90991b32356174c8da5213a446484c2ea9214a447175c2ed9222a9c7538c41b5603867221bcb00c3692bff1f7445455fd8f620bcaaf8d5f1256157ee1a7837cabf3155438b55f7820a57bcafad5530fa957ce2c885fcabe3205c41b52b9a5724ac2af7c10529bd57b62098058abd70144af4c017044d517e0c1945eabcf0a5410655e5833604a2af1c1d52bc30a8c11055cd806a5732986c03b261948be91784deabbf1f943fb55dd891a0f82aedc0b1014e073aaecc0a7014a1c44344445f88be575e1c5842e8a2314443e053a789fa051a0c8c191054a4e9aaeac18701be0492ae9c049031e1d2aae8c3990d61573e14d8224ab9b031402a479d84921e743e9866aab9755d433555c9891219041cc8430ab8f1b043618d94ab8b21ec4318638ab871f244148502ab83218c41355bf8d6a1ebc3dc872b1116169436d49ed93da56fc4da810515f156fe07f8107148d27b64f68ab502023382410c50302cf20840b355bd8daa1c4aaddc03700ad53461d394d109b21a7435085bb2af60bcaa68c811102a21243dc94d0ab731a7c17a55b78b0616d2adac6930d2a555aad9c1972a01566e2c8959aa99f171c2e28047299d56c643d87fd08a956be2998500ab5b021c14555ab875e0ee401255a98cb207dc161827cab4f0ce41b5542b80da01aca1555718d7255c2ad2d18f233618dc8d255a38432468aad0d58126ad567e36986eaab3b0404a6f559b8c421712accc6cd0b0e4922acbc32d0e293f6e13890169faf565c7ed843b1fad565e21f844321e9565617686b0ab27540c2b255918d46563e40984d4ab1b1074913558b910248c2ac4c5550e31561e32e8704ab0b41dc833815f1f79560e17995818f72222c966557f80ce01ac145557d8b6e55ee42487b4aaf30b7407f82f2aaef0b74179557590661d2aab9d07302be3ed21aec6b3067a0d72ab8d28126ad55be44087b126ad55b62c185b6aad7107431c5569820a559e1799565aaa6557aab1c1052abd558620e8500aabf12ec26b555d8026028402852cb8d9e4b2aaadc6cf023e040427392b909ad556620e863caaaf135caaac2f32aa71ee440a534180ce006c0098069268205eaaa8c11905fd17962f286b0aa9f21ec42485b4aa9b004c00e820aa92b525431d55338df2219a4cdc6f92a6526464c886511335552e3e287bca5774aec45255378f7254daaa4c7331115551e4449230aa8b0b7c96755438a66140aaa0c73109ad3fbe0b1815d1fdd54fe05580a105a9528ea518874aa7b532426a553b8dee219aa9cc84510ce1a5c2db553791161b6a803c161200d54d6348869d09c94bde37986550cbe4bdaa99c655048a22449a2831483d707ac0f686b0aa63018c149874aaa5f077411444b18ab6028c25853bf88e20e1c1eb93bf084554b606b84b0aa570324140808a82a706741908152aa531b14382552781a654960cc80b4aa4712341f25521854e09fca8fc1df04bd54760cb82ab06ea0d62a8dd0350052428aa8cc6111d19545e30586051d11227e44f887eaa2b160c2dd5513aa0202d4034832aaa2310fc21d8fc0aa1f4d8c918535ba6b6140aa86c7f900210c0e18286ec85f70bec34a8302aa1718dc9cb550989fa107aa83c5f5045154160c380df0285540e41e8896aa0301ac15880b4a9ff036c06f8fb0a9fb15b40bb81cca9f703c43e0532580924c929cac18702864e5409154f985a2020414554f788f2174c1e954f58166029c114801700a953ce0cd80eb025153c60ce832105620d62a77c32125590b6631d832d047e0c92169c2d9014a0b4aa76d2b30fb153ae19e923124764b52a74cd2929cf2d3c3098d18a9cb123c92d54e3a4721c0aa3cc32d28f153862c085b6a9bf12e426b54dd909e210aa6bc4b929ad536e2b294d9907a229aa6bc70709ae203c4524111822e005408854d58d6e21eaa69c48f0d0d032e06584b0a9a30bd434f85ba87971ae443d43c1878200641e554cf87160f0aa66c6e90d4a171aa65c2dd0f720bc2a64c813112d531e2998564a8eb1944a3a54c5901a21142da869d09a9530e1d4845286330ccc18c54c185ba0ce417f54bf90f6218c31e54bd8776172aa5dc7c725661f52a5cc255065552dea5584d6a96b164c32454b383860deaa58c3b70b8952be2cb8024a95b14cc28254ab902652a644492cca94f018403294730976529641294a3901e135aa50c6bd2599527e3f18802a93b2204966549b8b2e1654012549995fa0daaa4bc10702d15256431887aa9270cb41b5549184aa192aa47c6fd0d1e4b32a46c89105be4d1418d548b84aa0c92a44c2df0635521e0ef8260a8eb01940319474a90b1c5c38a83250566123c3415483a6c64b32a40c06100be51fe0d98166a8fb4e04a3dd477104951e60d3837aa8ef220c96654758b0618f2a39c4bb0a0d4d56158832126a951c602587ef0fd64c443a38007044151be0328475107d51b600a8204a8d70e241fa83dea84f06e4a138074a8d3010404454678a4210caa32c0430415518e39c87e8a50f01242718895250e049239bc7530e6d51860b18074a8bf0a5c1b38342a8bb) (q (ReplayFast.packedGroup 6 0x56d4b8d57798dea1adca41570d86725c321b6c77b0fba06cc195832502720cb4a3f836d00de0af414557778d421362bbac1072b6a5d3abb9c1ef05e15dc60fc94e0aedf1aa494d576d8c0a1b6abb5c7b70f72204c37e869909b15ad6b5a84d8aed31ae4a4156f58ca65bd2bb3c5372b255d9601d8414ad135a2438b57639af60ce477a576186565d7e192819d02a95d7637a85830ca25d6e94185b6ac0f0b74b035759810a0a2aae2c6f50b061944ae25757820e529abaac8811046489aba9c7d505e60b7469b5751836606b4534574f8bfe4b32ba6c53d0a015d2ea6c8562ad935b24571574981620d82ba3c1b313715d1629b8f1aa8ef1af4a3b57438d661ad468d56db865e5b6aba0c3392db5584eb0985ccae7f0a9c133573d803e008413380b3086d5c8e05780b12e455cee0ce835eae73008400c8112ae6f489c7715735897221b2b99c2dd05e95cc608282f28dbf041436f572f8d920ce438256218dea161c35f9620ae5b12e478f54158daa16443005377a6ee5052aa2c6f90d725512b95c33326ba4af4a0a572989b25a5e409884aa97f122415997228d1b52fc345868d0c7a570428354bf912252fc95f9696ae4f492ca3957258daa18021ccc39907161712b91c267004610daa3dc6bd28f65bcab90c2dd27ee55dab8fd57725a61c12b8ec3b52b355c6e96696b791021ec440696b6ae331a8426b5717aaa6135ab8ac1ef2e270e742e5571181aa12cab87d6070dc15c363d99576ad7f0d3cb5f570b91021b82b13c86710ea220495996270db55c269138f3eae0f0cb409c8326ae07187c2c89702ac73187cb1c570585b60c9ab81c6d30bed5c0695982f6adff1ebc17856fd8cbe3da2b7dc65f1e0d5be629985371db526fe0838105137d5bde32f8d1eadeb161ca5f45ff8bfe2202b79c4bb2b5d4b0625d947325821352b78d4c5110126b6083810513595bbe299962e95fb0dbc57e86daa96f12e4a5b56ed82021b7ab75c01904155ba6168828eadcf02bc0e7489f913e4b32b72c5870cbe18fab71c1df0b955b861d392a2a96f041ca5b56df876a172aa5bc6c1296d5896b129230adbb20543dc9576adb7526491856d9877a5b5e10185caadab2ca40838f12ada71acc35b8ce8ada34accabb54bf8dea52fab67c6f310ce22049ae56cd85664c6c14756cb91021b6ab64c1af14415b1e08396c589b65b0eaa982f6ad831ad4b5949a9836a26a2b5fc7190e2e1b54b3856bd8da21c5ab5dc1df04154dde9bb8704ad671bd432896b2ad7341fc860856121895ade26b96b58d420bcaa46c6f929195ace2c194bead631bccb57c6bd29055ab69b186e0ad571b04a4156a98d7a1b0c64d56a78de61bd469356a589725662b51c6f5290553ae36494eaa89b02e4a26531983124c62b50c0cd00b1568e30695a2ad3f030c16644b1890212c2943c18f250d513e23c944ea80f08d4a0351158ca24452b1dc02b2c7557ae15495eaa74f062c9d355198c0a5462a09c0bd282553f60cc94fcaab712e4aad539581be4e52a30c02928c1091e14e8246a51b03049465265817e499244ec4711139226614f8898912b013444a569d83ce08aab33c4692ccd2a0e0cf8a82ad37067cb24563d805258f2a8ac6512a29541e15b9506ad330ce44375437819e50da090c04902414f4606793d08a23067c2885247855e491ab4bc69d0a0d5a56030806329115a4e2479691856602d2b47c48b28d55a3695a82f2ad171bcc37b897cad131aa4192568783f609ea398c731246d5a1644186daad074afc28356818d8e1c0ab3fc34f0e2959f630481f70cb25382b3dc2a904591e4e30481f70cb208ee11d94e1108a1e4ab3cc01f002a082ab3bc1dd045559d6217941aace7164c2e3567189120acc3228682acdf123c0d287110ab1573e0ed95ceacdb010c08a511587525452803d0071ef6195c76750078ca619447624ff19fe2401c88a5517819e0b5a745c32b04fe4a72743ce8b2a2e3a1a288c0f30a2159ae20795ccacd30754150821ea8ab0314a2a52fd8d7a4bf43815667870a10ec20f566586560d8aaeec5eb2bb94aae0f292aaacc703cc28a87c0acc30334af64aa180660fc42d883ac9507121c28985588d031a045418a9703f22a82541c1f503ee2ad2340ca83151e07ec542467f8cfe02cc340565f84aa0a1a92ec2970186497297fc38308d61124016944925fe1cec08e87eb07a1597606795ecacb7016402b80a72cb300641ef56578cae16d2b2ac2dd249157862ed95e0aca71cec3c281feac8b591437044f989ba13e2b28c4bb09a9591644084bb2c89593e381923b259958b60ea962cac9b1cbc3705503aa06159ab25c56f288959262898154ac8f058ca13c0b9284d591640684d4ac8713443584ff182c605747f856418aea12cab1fc18f09c6048aa54c6c109ca2074a5440758e7201d2b1ec163017201dab1dc27100f158e62c885c4ac6f0fa4315472d8e5a1282b1ac6db25ce0bcab19c1db041958c6abd85bca6770a6c99d562f913e4d72b16c2312bcd58ae36886e8ac5354dcabb56278d2a0bcab12c8810f6255dab11c52302a9588636d872b10fd587e3f687eb250a1d1c0028122ac3b1ed43ca823aac371bfc2ad56198b0619442db56178b22171ab0ac1b70419584e316862b0b22172a887c7f50f1117fe3d882f68bf717fc35285faa00306047d74feb9fd6) (ReplayFast.packedGroup 6 0x3a16a5596509ad7520c35c8311112e1ffc40988291ad636c47608e851eea261c4c298851e963dbcb7182dd07461b249279249083a114cc41818b0b1e163401480fd1e2f050c3b587249ad7520c6acc6b9112e204cc0b8d6b1ab24cd46cd4e9ba9061ae474d985f1e2e3bd4b578ef29e2f617c78b52a7a54e4b3278bc6b9313a3c3c751983b1e2d6276a4186b9313a605c6c1983b1b11627635c96b11d49617ec2f865b0ca6310ac2fce9f0caa30a274dd4830d723bec6be8e9b2a1d5e2620e96f2a53b622494e85ca97d75e24c2f8beab1370e8cbe258998a4e339ab71cec1310a3d2c9208f6e84af5fa400b802304ae0f0cb7158979d7a51cc76c841d1f19625625d9240b127005c01183c2b123203443386f70d321bd4c4884d4b03b07bc2e64f478dee1bd47a35543b1124a742e3547b883a51eaa41c6f530393bdea4787b905e21a6c34a94829d7b12ecaa14ba19742194c32a8c2e97433af432d8c66970b2e145d04e9b9d36194c77b4b858c1618345c258919d660e8c73e588f9e1a19546224e7189aa205440987b9111248b25d0ce710c2e2e82c46c6f70dea3bba6c0c6c30d7e3602c45c2dd0d860bf2c44c6ad0b2e5fa2c43c2c306d162167a584bb1df5620e26c8efab103007c089514da43a45342b09220b073007c2689838b0ff6154192587d8d7a5f8ac3dc5370a663c7ac0fc6d1069e60f4962848f0aaa02a4c0f5411a70214bca085879886661b624384892f2d33d667a89f1192a61b4c3bc4c1256161d6280985d82726172c39c6f70dea340ac38c6c30d82322ac37c52f19f161b6681852f19e961aec358d090a5e33eac35c5370a6633b2c34c52f1991619e67b8cd51a0a56346915863b0c62d3ac32cb4f0c2e330ac31c60d1a3d618635996acb0bf196c669585d8a5a5dbac2dc06900d60ca2c2cc48f24e5615e37b8f56b0ab0ba41758024b0a74b346a3c6c30d82351ac21c329064e01ac3549842a59f1ae4967576faede60f2c27c6b905e6613c959868f10e961461a7837ab09f1ae417995832566612c43a584d8dee224495f93810a0e388420e8e3eb0971bdc37a8f589b8f36946cb8d751b8e6126297924e9c931bdc37a8e48b08f1bdc37a8da0a91f222ca475845854e0982c0fc19f303d610e1a792b7065261061598714b07f02cc2aa583d869e1c5ac1dc41d2fbd60e617485970d6160dec1b86530caa30e2c1bcc7b0cb63b4ac07d80f0ca6195461a5835892e39faa94c5870cbe0b64a9458339f12195463e5831b062194c32a8c36b06331e432d8ed0af7f08fcbdf582fb01e194c75a582d8caa301ac15c1c106f960a616d82f0ac035804382582783ea0bc2b40c53d2d01609609c9240b0475dcc2e458218a7a58322fec5fd0bf212341ef581f815e069495b57df8dea224495f887b10c614cca5695af02721a74349863d25a208fcbef5709ae123d7aba6c4c12e995c06b8087a0b03b1bcc37b8f5ab037371c5ea981983ea5e3ac0bc6c32ed15f1637b97c49b7b1afc3618dbcb02b07bc2c898138c061722c08c53725d9603e767865b18ed6036412881b2561602ebc78dc6b0131394bd9c81b10495afeb5f97b2b00f3dec32c8c76b00b1b04bb45605a48a220434f9604b0071a548d958018cae225abffc1fb299505960d78164affb55eca7057fb8cb25fbabfcc4c10a015d162999744afef0ce43834b3783f607e459b570d81fe06b4b8657f598c25e446d257f386160deabf8c5332f8d5fbe0fd97d8afd71b24bf557ed83f607e459e4f298a7a14cc79457eb86724b42bf4c32b064e0ac413057e78d66520abf2c4970ac55f8e35f86c11e6d1b7635986dcafc304e4befc32d06512bf60d98afcafbb1ab419257dba6be4b32b46c2dd01fe5a340b44bc183ea2f02b83d70725d15f6635c94ca98831ae477e97bd18815b8eb718260afaf1ae4433472f8e5e1b6a772d2271dc946d619c91b4afab1304772530faf164c3cbe357d38cb2219aadbd5b72b1f563c4254f2189723c82be8c17305195d56baa86daaf9f041426b56e38b2e5b8abe1c7b92f855f361d4953caf971adc92557c98caa225abe3c65f0d8a1c0abe2c4bb2a79527616e887729393c9629e8f24af871a5417857c1820a5c6abdfc13906515ef60fd975caf7704044fb57b980e640cabdbc4e31f955ed60fa8b9eabd7033caf557b3869e5a22aaad55509b55ec642c87eeaf5f58b47db5365802e4d92bd6c5370e055eae0fa8ba2909f213c43f57218b021b34b9057a985ba1b3439554af8b9a171c1de94aea5cb0cb497257a7aaf60bdabd2c1b52a055e8e3ee9378af4315fc0f785c6ae2f12e4b8b95768a2b1454358553d8d6e54f2bcec6b72f3a225a4d7c105135d5e7e0fd9607ac0e48c2bcec8132bdd5e6eaaa95eeaf33047c40a8765026127ae0d981ad13d55e5e3688712af2b46cc2dd576d8d7e5db2bc6c6f518525e346205793807e023abc6c6532f194f5e16e93d6af2307ecbc7c2dd05e15ace1d486530d6e225c43a96b30ffe211c229826f222957461cb95d0af1b21ec431978aaf0b1944bc2578b8b0e197c31c57898caa194c5f054cba9961bf2bc3c7b905e93b0e76186590cae30ca761cc6d0cb63b0abc2c6550ca630c2bc1d24304f55e06083971aaeff00fc044438f86720e3abbbc84b109a1ee4409977705e95df615e8286aef708641d19196ae37)))) (q (q (ReplayFast.packedGroup 6 0xca409c866498f356ac2e24c6bafbe14cc20e97c71c525a646b746658d72225c4148867114623e4635866505ba31e472396a51c7531e619c972f0e0e197c78e46659b3e362c29b97c68cc75cbcb4c92a52b4e07d40f886650cc614ecb0a4c6b987a3bb4719976325ed23e6bef8ebd0a66107470f96991ac9163635c86fd0f72550c2e382d985b65dca12bc51d00e214a4c078c6b0dea187c3128ba10d72149c0ad83110dfa1ee412b82db18f2018416c8c7f304e2f6216cc6f50d72603c43388a305b21ae437a86fd0f724b3c6428c35180e317c47c86c909761632642c2f10d7231240fa84bb0a66493c5ca4c798dea1ae4c0788971052321463c8f14990b1ae437a889710521bf43dc88671146187c16c8c851d7a3126c138bba85b35bec71c972f1b09095e16c813904ad0b6637a980f112e20a416c8c4918f33b5cc4a8f5e989331e462442d98dea225c4148c8f05b23212647cc792f1a30a420e8c3c990b3af462f42d98dea224442e889710520b6475e8f5298f33c5437a889110ba0b647834c6b8a3a3186294980f17421ae4a4188671f16228c6308dc52d323982630c5331ead311e00f802309a130de4cb814d303d309e082979a974314a45d086b91eda1bd437e87b918d22f140fa978f1b5d0b160119838857f0b1415f809e980b339464486f52a1d2fae053855a932f0d3cc2149878de61bd47c6470990ce228c3844985890e10c212bc257065525ee1d192a292f33c347428d8480e3147403844bf8dea219a038c5290a4e01c4b698beb097e341cc39897a897f149c03884bf19d214a466b8d112da612ec692986f249d12fe29480710a4e5b4cc398beb073f543c64b40718a5201c425f839f1eb9246e16e92ce873f25e425d86b9309660c444b882910265f1426b80fd021230144c2839f186e10749138c54873f1ae4c259831112e20a425d839d130e21d4959815b0622309cacc8c4724820e7c92780610a6a050c3b4959b132e246a623cecd0b221884c114c278976371a4c3c2db05ba4a74c128d74930b0e7425d86b93062149cc2588752566225c414815b06223b044c3898518d65b8c1cf924f0272062c94e814305b60bc474d8768980b1ae4c25983110ea4accc0d8c7892f3149cc2586b93062225c4148efb1e1e3a8c20e8ee4897f14a425f982f12f21bd4c0b97690d82362a4bcd82f0d72368462e82dd291e1ee417881f5177124660ef9844897f14a40388919097d247638e87e10759246625d86f70d720fa44bc889710ea605cbe2881310524acc441839d09ae03f4084891d123212ec92092cd0dc248b4c0a8dbc97ef16442e4491d873a168c5fc891d123304e4c44922d12321b8248ec91d123e51cc1c283ad0fc21c740f8922c92f31bdc602458f8a5a1c5a16cd2f70cbe161c16c44bf8dee149cc2f84bf105e25e420e8bf68b1b1ae437b887525665e3c01782dd112e20a4b2a858f0b192fde35c86f7112e20a491398171af125e6c2f86b91886360c16e887525665eac178482f8a4e3a822c6c6f7249e21b4920818b0b1a037478b44bf8a4e3be2038c52900e22fac29384bf105e335c6628ce91a0e1144692482f80e214a429384bf17d661ccb69882f12f225eea878c8c92f32facc3996d312f225eca878c8492f712ec1d183ab2ca210744099547192925e65f5950f190d2526153837c928f1404c2e8506905f01c4294852717d661ccb6993632462322225fcccd197e323c6888cdf1ad633f2038c52900e1114625d841d07570e8c24b83ab09a9106620e987524810eae22687fd102101c60ad807108a2311c37f86b9075660c4c258867112e1bf441c87ff10261ee44a38e811b4a3d644bc897b18c23adc1d184972a7a136c95195030ac6113425e84bf0212061420c8547123620ba4a3d8310d721bf43dc88971052204c0ad8ed509761ae418884d72f8a03f408483a3073e35844a48947184e3a4492792410a6a050c3b4891b8e4607c4bc7491983de604a1d5c6b91cee0eacc179891110248c435c98471aae225c1d1881309aa1a4cbb443ab9cee1bdc60284bb0dee1ae418898912f8a225c37e981711020eac1d1839f102620a43dc891b123235745fb84d72482493c07e853502861da49168e9b83e21c8a73bce77305e3acc6b48e858dea605a73bc6f71cee301660286c32d5d39de37b98171ae535ae1d18d598d863a12623cf711e8e2e846ac44518a4e35acc2f8e9b1cee311c75184971de61ae4c4688971d463c3c20e87ff08a201bc6c382dd0dfa1ee4a8181a72f1e613c13780f70d1a04e40bd4e9bb0be6234c0b8d849ad7617cc4686b91df6543c6be40718a4e3a6c0388d6a9d2f14eca134071a9061ae47b79831112e1bf444887ff102620f43dc885d1d2e3a046d28f5912f225ec6308eb71ec20e8c24b82dd2a7a136cad88563089a1a7425e84bf021201c4239853b05e207c413787230c7619943a34e978d72224491c88971052625c768989b1d2e5e247484ed18d723b4476c8d752fbe1b2429982dd0e9218d43814f6fa9063dbcc1b982f0d7a5abc602d3350cb6194c60256af89761ae416e92cd11021ec4406887705e259442bf9714a66b35c432a8bf89edf520c35c98171ede5ac46d34f6f8d72225c41e98172f8a3dbc1d18d6328f635727b7cd771aaa5b3c29983f10ac535ae2938e9b02b62e846b54f4b8746) (ReplayFast.packedGroup 6 0x7ec28e89d6970f125c37a86b52f4a14744f44a2d8dea1ad461088752566211c61883a52a2a07ec2938c1a8fff01c43318451089a149c28e8e6c889b1bd435a8a19089a1ffc4f28497074a107499f49e58dea1ad443a92b313ca219c3eb81b52b2627f629694932d791ffe22686f50d6a28644488875257e4acc4fe841d244e1ad4ae2865d2f2e14b437a9593036a28b2226cb8718421bd435a8a19112e21d43ff92b31862125c1d2841d089930c660c97911a8530862938cae970f149c70c44518cc61142517c87525665e3c0fa8b86903b35b4618881d10e9287e28e8d0293fb30846aa9791197111460388a190a3a27f42288a1f1cf63d345308eb1092e1bd4672445194321bdc5178c4b18c2114424b8ce514e931866608a311c8e356a625cccf1472391c6b64a2f9c4e386c2288e5693fb28644fe8a1f145e340c73e8a6318ba04140fd94d0945f1adc37a8c4b145e125c67289e913ae07ec7424a2f997a355c61d8a2e9897332c51b8c3b1ad1287e6588a1f1c92352461dc105123527f650c86f709765f3425d86f70d6e225c43a881325662794aaf953d020a0e9c65c4663986e198a40ecb9125666062331c663103a27f437a8c2909d614747774c298da20c0a4fec81d0cc601c450c85270a3a398240ec66300e2286428e8f5709a61bd4625466380e2286437b866313fa58ac275881d1dfe318c35a88171121207640e86f7143210746148c610d7222444338875257e20e4959922718763b7cbc88d7898c3338466d86b518831304c244c298dee286471a8caf1a8a38c435a858305ba13049d8481d998e3a7c6148c770d7220746cc49fd8dee286430186230a4e39dc67386b913fa38dc6218a4b177e2e8a4fec6b90dee27f4620886718c220e461d49fd9c6a32bc60d86b52f79198e37b8a190d6e27f43318d172f8a225c1d4881314ea57bc7964d179d7a345a331ca1913fa12ec35b84d309f61b4433181391d360b6c76097c5075261246784ec189761adc50c95692f8a493c1d4852f14ad3af61d497c494335e1476149fd89761adc37b8a19112e21d440992b309ae27940da810530d2564a4f2ca3913ca274cbc889fc94331bdc50c8e212f3a32b261dc9d5187606d45c7c52f0ac920de2608ebc8cc71adc20e98950cc64b044128829106e0ea440d8b8f1b3227625c7c4bb0d6e2e3c2b28d990a5e313a74dd7e90656007c74d4ebd8a5e60349c04eb787260f9a74dc02309a207aa74cc6b52eb9198e95f885d0cc53a0674090ba9d235a5c2de4e85a50644525c7c1b51c7a2e3c6a54e81a20204bc8a34e619dd630f47198b9b1cc2291273bca351c3e30a45c58e9d1cc31ad45df49f799f627dc64d986b2561391e16e95689c531714023820480e314740384dbd8c4a58aa6ccc6f52f91360e966923b0e0901c629480709ad71b04a3e40718a4e01c46878ce70d6e61ccc078891257e619a413c825104e220c43186db0d2218ea6b0c0b3056656226aec48f0aa93446077812a9897312c35b8ef099cb1adcbd24cdfabe2158a666c6d50e293316bd99226997f14bc52d4c6b8d665ac2625cc5f177629947258bbf836a5e8c37e4bb3890e10ca5d0d2bf0a0516360da959280e314740384257802e6202038c07104ae607c293852917421634c0794830d7221d44078891102e31ac7ab458da9061634293807117421ae432988910dfa48e495f88170f7233945df841d244e5bcc62b8bb3303236625dfc66509722efc36385370e061394be3865d079a5c0c7a946659b16312cc0c8ba88b1b149c0388257198a2e84c0f8529290619947698e9f1ae23acc36482dd301e12ec35c9249112215fc95f858d1d791996294980f29061ae44489239197e520c35c8529301e21d440786fd0f72224440b92bf0b22199463b858d0976135c75e81051481331603882571742147429385290c4a187cc0f980f0d72520c43388a3198a333435c8cdf1cfe60ec74a4ce59e2a60ec7784cdf892e1ae437e87b910ce20e42b18cdf07465f14a9e8c5f17761a84c134cdfadf23c52666cf0d1d1e626c7ab4cc59d9e32fe76b8eb52fe23b2a12bc51d04ad325624b8e1c8757125c73a425780e2095c2948ba10a4e0eac6424c8f8a5a0cb4b5e4c85860a485263bce991aca312451a4c6b98c612ec26b810514f9318e6c18ee1149631262608b8f8a5e4ac2332cc2d1ad25e3c0fa8b8e8cc7107492085050d3a14b431c865d2f2d0eae312861f301e1ae433186f50dfa1ee41d58da318be0b7462443ab875638e471684511c390eae35c86f50dfa1ee4332841d18c6318462283ab1849318e7838e8d075712ec1d54c61883a1ae437a889110ba225c41486fd0f72161cb7a86390cba5e5c962852d065a140492886a104d60bc2332cc351ae660645ca4663b0ae603c35c86fd0f7231dc5e998191b89095e28e948304ae2e8435c852718c219942e785910a52603c37e87b90cc631ac5dfcda718c65e3c0fa8bbe98d7173c2c886630d72520cc07889710523b5c47cc41d2e11198ea41980f11f21ae443388a30fae1ef46d18c5f12ee392c16e86632fb123e635c980f112e20a443388a311f2163609c858c8ccb3184a418ba10a4e14a43328f151ebe603c25d8f870d7231ac16e8dcc98d756646e646658d72520cc0785271122217443388a318d63d4c362865f0b0e1c1431d832d047e)) (q (ReplayFast.packedGroup 6 0x353e29e8d4e9ae312ecb964d5b823e43a26abc2ab06c1355619c836896ff184c5bf4d4f89824aba250d36b0941352636984ed25dd3516363853d09824d6c3814d2791461c12692c52300e1345e25d97d49a1b0d54c2083249a131accb514d07867227da681c6b32d5533d637997ee99cb600c2db4a418d862902669c6c7023e5a649ac84e699831a842814cb9910221fc41192392e0e140a659cd6b19ed227e35e889e98db04e46b54c678e0e51dc4524c5d8a323412038c52700e125e63098bd8889b0b74364886c80e311344bc807118ba31b437a86b318ce313a62ec44d00e225e462e4c6798c65aaa62ecf7b0d661bd432a950f192260146c7444d92f201c42268f7e98971ad432c8c4a98b34dac24e4c578d6a3bdc43397c50b625c2a626c0c3093d312e0fd8ef6988319ec2484c0581860a649a14a418d6a0b7439595912b7e21fc17885b10db528b6361949c92f325e45168a4118821bd43288c049883319cbcf8dac980b1ad443a96ab25663134bc88d8c948325e451686b51a1a33bc37a86512d5528b62268f7092f301c463186b512f214745208ef703f628b4b558c52948325e428e86b5089a01c4c3994e92d5925e64bc851d0d6a1134c258a4110ea4accbfa8c052f8a160c2d5980a980b1ad4c25887525665fd425d8c052f1e31ec0fd8c54980b14a46e34a4197de341c6928a410a52335a4bcc07118c6113478986b512f2301260ecba10f5d2efe36782dd0d452ea611f863c8fff5a5c88a477f8ffe58aa226c44d00e23d94226877f1ed9290637a8a4093ef1b1c260853d26b64b5247cc41d2e991dfe226851d18d2160c37a86b51b5e3d246878f2703f60b7426086cf27ee5e3a332d6bd103a155231ad6fd1ee5163616e9730889b1134038858d0a3a520c33297451a321ae431a8f4d1e5a36d42608ba910ce20649588a748c6b01c42c6851d089a199468c8c4b2906149c47c86b92e8a18d43bf48f98a525e1231ad7df10ce228c3818635177e3cba3bfcf1b18b23bac32a979d14c11996a418f311ea23df46398d1d1b76130429786550d72219c40c92b114f11636038858d13ee1dfc28e85270cca23e45d4c5291d8523e633286f30d6a21d4959880f175223e4770956314b123e63798867114614cc47c832d11224afc9c08cb9027201ac95b82a706fa069cac94ba99b425e4462e46658d6a1bcc32888750b061994bef8bbf1dc6365425d93d68ccb4acc2c186b50cca1bcc7788ba91b451dfe4fb858d089a01c428e85270622520c35a836502b6318c4488875257e203c60e8f5b1e763c449c0852f2bde1dfa60ec6b510ce206443a85831882315c60e477f90ea203c433883929be564c2b193eb02fe03043bf4c57901e315c25d956314ba283463dc2dd0d9e21b262bcee71b1261dc5284c418b061ad443a8c1d186f14bc79f4c1d9e46369c77a8ba985ba1b3cb9a49f780e227dc28e86f30d6a318c433889110324afc5d48cf51a052ea637986b50b06341467b84c1177e56ba4fbc6b5089a5a9c67d8d270ca2147468484c110ce20644fb4a19a9b64b5247cc70710de364a2c6c51d00e214a42c68a19089a520c72c88f917525d1460e8c370d72346261bc8673076228cb4c8db4983b28647538ccf0d8e1ae496883391ad92ea67648f7d1e623474260852f0d72493a47ccf511e365d143638cff0d724b4419c8d9c8b1b01c4294844d0a3a2ea435a8a19290630742c688f90a6660ec43388a32d32371247cc6b52906224495f88f918f6563462b48f98d6a520c44892bf0dfa1ee447c8d2703f65e3c6e4458d943230742c685330d6a520c50c886711465a646b94bbf91224afc43388a30d8e1c1c9c08bbf0e91163635a94830b19307635a9483188230dc659983b183932ce35a983b10ce1bf44488cb31c7e228c3dc92bf03f61c1c9c0832d027260a41934c378a661ad47158e210b061b1c26092d1309a49245dfc32d02725c125d4c0710a52113428e94831c963d7c35a8a1917525fac5df4a41883a5aca2c6ceaf148214bc2c64bbf8b1a280a5d4c537184630dc5df8ba8997b1a4c2814cb9a7025f843834c419c5e390c7268c411cc531de0828875259e203cb8c4c63b00e19543288c6e98c3538c2b24c4b8d8e1b246c74c378a664d9a619d69918634b4cbc74c238a6614dc5294c2183f65c0413d4a2f83f228ba5c3c1f7138528bebc7957b2ad928b637b86f518b9287e8d9956c94131bdc37a8f5693e31bdc37a8f4c8f2708643c949e5a9da0bca4ebc7b10ebd211e10c85de903b4b1424796bc889b14a42264663890e1552228d5c10c71113661b807108a2113433185271dfd198e22684510cc601c437a88471432275c4f2881d13e2149c28e8eea93e31ae437a84972f4a225c414841d244e295a40ec6b9143220724f2c6b90dea286471388971052279428e8e4493cb10749138e3c93af149c6704847943233046118d5b0d7228ba3ffc2f10c0655f2226c4510cc601c450c844d0ffe211c4eb8a1f13ca1a5c34d89f1074a147462e81fb2f2927c674f85191d65279635a89e493af149c71b48478d6a1bdc42389d713cb21d495989e5092e5e944ee97911411279661997911ae1275e66984972f4a27c2423c6b519663074bff8d4e8fff149c739444d8d6a1144331807114321bd422687ff145a279424b83a5170e21d4bd288472a2a) (q (ReplayFast.packedGroup 6 0x4bc7de544781a2511ab1dc0390b8a082ab10c0cd032a073ab0fc5912c2b187c2e3560f83ca0abc1135605a60200e40528050a6d3033c9b44113806e044aafec0cd039d57c600a8054ab8b12141c883e6ab7f1754af1879110b6186aad8d47107a62b86004800f0419287650e81b5036626c250eca1d035e2b82accc2ad275a496aac8c6550cd5563623d846f0ac555b623d866eaa8f01240258300aa8718142f044c38eae1c8c2618ee4aa830adc1165539820a57f2672d5390d223392a9cd6050db528b635c8a2caa5b11a424f482d890e10ba2a0c541028a1d9c416445b808e3baa065c45b0195549eb0794a097071b245c155178bb617548f4532797a6194c5ca40d5832601a406a9326aa2b0e140198724a5e74bcc1154aa188762a82a87c3e7004608aa9e5c0d1034a4f2aa02c471070e0f420f6c26304be07b432440eb81d65a6a39bc18f28090486b1e87370241540e32293aa8bc7164c32544e18bc6138418054fda33e0be48e754e38faa536eaa994de8b1f0cb42c744e189c21caaa6cc7e5075953462cc9490a5771b1c95d8706a98357fc76854bf81860dba10ec21d0bbd5276325823f2911526623c81d525a5523620b8648a9071914218547d827a4e02a3bc1072aed51b616e918aa8c30b7c18b5055835e4152a2dc2e505f9139625c84e4a85f041c26d5427aa821b6aa09c2e5065e0bf29fbd49104aa5f729ebc3b72b351e3e0ea878f2cd14ec614c969ea58304bc96053998c8a52fa9b3c0bb2c754d6e06394fca6b302e4a304e038de6380a99fc6b92e854bfe02492fea66b1ae4b2a532d8dea566297bc18328b54bae024961ea5a7176c99695e0a583060477252b18d6a5f4a957c56329b24b5294ec6b52a714a0e16882cf0169166e2cd83dea4831b4438982b92d7948b601b8054a44b148c088467d8daa19f438a51bf820e1f52686c7150566343419480f102a946f60e2915aa36f526436d51b385be462e07f9582a2ff12ec08084d7258e4baa8b1c2ad2a4d456e1a98351016927964f28ed0a2ab06cc2b251479f12194c76a5115851e0a341678266a20314cc43750bb80fe5ba2815c03b00ad408632592470c01403678482d49fb71a9c35480f4811703140454f8d8b2a0ecc2e249f9866627e27bec5970402171a7b7c0a52dcd3dae0c987c09ec3065c0bd4f5b86721cba7acc53726993c5e16f8f169e9b09ac1b44e038dee1be47014f4780d201ac1954f3ba36e3f6c8aa4eeb80da3baa796c1a5064d3c8679091bd205609bc8b14f219e4209ac13890209e434034136915a9e2f0ccc18b4f11865e326a784c2a7055a192a760c5930b8e3b0477dc0470b8938a6016941283c31ab40f08e289de706743e04eef803e51b2775c38b00493ba635996ce9dcb036c0914ee18562099a1cbc397085d1ece3d982f09dbb1ae4b69468985721a22769c6c929813b46199836a9d9f473c8fc870123f93a6e68b8f211de52e0ebc7939929812dde5b38b77065e2e0a5aace9b16aa2d5a766c1f5058609da11cc1f5047103be07786b09d870294051835e9d83164c32793870b8d3af605280a70d113ace35996209d4f12042564e9b86720cf45b44e85856e08a26c1c6bd1b0539f635e964e9cf7125c2b34e6dadf239b273bc6b9291939ce8e791c506ce450a50bc32f142d39b676e853d1dd1308e6118a5f0a7a2952533ca671cc314bc52e4e4d85da0e32724c7bf1149390e07380e90d6138fe18286ea9c7b55bc9ae4c3198625cba71bc2192549329e5e382191ed52d0e36d935d2fc51cfe6538b4304323202181c51d0a46164c12a864b0c9e1224294842f072e0e2c2e286030b96008c71f8e3700da056c3178e3d0cf219c47218e61044e028c05b807f05b60a2c15e952d01a6149c724862506061b9c73681ef04d23934818919d237e4764016873e9cdb36bc5e28e831ed23afcbbd8ef886071aa41814e4d9cc639b46b98b951c9a3b2a736c4971abe3a347268b889cc7335424b8cc29c9b48949b082f09c930b6c30181ef1eba39240bd80f71a2e34a417a87b50f6e1e5440984d71b0e2e9c9128f089c930c7c2aa96889c7b148c2c982550c96193c2448529085e0e2c2e28e3f1c6e01b42938e3d2c7218842778e489c7b1a1ca0180a51c7a0ca2724c3071eba3e3c724828b055a545a724c07f02e60ca4a0f8f2923f138fe2918e3e9c8b13042834e3f8b260954327864b091210bc1c585cb1c6e171430181ef072e006420b8e3f00fe0a2c15e80d31c8a19c437088810f6220344118e491cc2149c0f78e4c9cc30c9472bc70d0d61393616d8e4d02f603dc17a955f19cd393609c831f0a0a14b4b444e498dc2221c3ca8da3177648947a94e458c0619746d083250652149c16d81391c8a3924b878d2a9c934d7497e85331102208ca398ef89c8b368c7258f5f067221c271fc59304aa192c327848900da38fc721c679016a0d5c7184e3f9c7a0ca4a01862100a938f60a48173016a0ab41454e3784aa164c327864b091238ac0368e350652052405a82cf02e60a2a71ac34b285d38c60a483289c5f14a42174e2b80fe0b441454e278c262cea70dc4c118a53866bcf8dcc9a9f1b3c260841d0a7a353cbd985009b8f5d940284db58d7a1b0c6e64dad8c0a347a6d3c53d19ed368605280a306c136668ad917f0c6e462a303c6071f0935e630886131711) (ReplayFast.packedGroup 6 0x4ec411a82371f6e3ed49e993031f663efc0c1820929ee0e0400483870e9a497438f8fc50fa6158421c944f1f9618bc4c24209a8c206ac9d882371f6a4f4c7d982351f6e4c0c7df818301860a64165826908d601343f787eb10661d1ca2780630c5e4aac7dc41ab835608d411b8fb71f6a4f4c9818fb306ce3efa0d5d4610ba60fbc14c80c308d601347c88f93059206ac1e987ef0fd6216441988050c361874a27866d2b22128c958889111462174a3a8747067614ec97441ab8532030ca3082c90ba60fbc235804d001206ac1ea87ef0fd6216441988050e8e1874336959109460cec29d88928357002414c80c328c20b242e983ef08d601347c881ab100a21ac3a384a30cda564429c86c706764b420d5c3831f82003c00482990186518416482690ba60fbc235804d1f223e4c9a588570442186c7db85a30cb200ec1048fb504d63ee4955862f289e1f4c3ef874d1002128c0d585392b2551862e983ef0532030c23587a90f4a1eb43f587df101253dc1ea944f0cda31342518381070e14dc31784391f8a26147e55437a9e63ec272fce5f1f9a08cc9e2d2991f69397eb5884011f86512c7e080cf00c60a8c02585db08f20e0c0938fb3286e3efc02c83e908220f4c9e28fc68bd352eca3045e58bd217926ffc6f51bfd396e4ec8e118cb628e2705c6590cae30e24e9c65713a5213ebb6884f2a85375672f95849a9b3534708832f1b8534e66dd8e5b065e382a513ca271a960cf46ea4a2786720ccc69b4a179a9a0ce41998d38941b27e450b8a2693f327e450657ffa46236eaaa1c5812a855fd637c92ceafe326fc5284be38a5204424eac9d517c62a740828a9697c703fc0808be293ab27544d38107139d37fe37b86f91bfd5fbea8890aca1735fbc85c84431f8d5fbe224843b1f895fae1c194f6afc700641f057e1808e0f22befc43b138618dc40187f5084154b60228114938710eca9649a59386271c08389a4af7712341f35175a6d6127a57dd32525d6003600683d0957f0cac0ce832493f726dc57d8105156d27e64fc89fa937f26fcbdd8abea2a7436c8a982f922e9529625d94a50a0134d619983391a695f6632d827aafab033c02d520d87e24832b58c0cf00b1117622e85092d614af608392cea0d748c495e92289fe33fc48354991a856264297ac6bd25e95f4e16f95689fff3ffcb4c4451883a194c2288500a993537c35b94c8af9b1b4c374508584de09b484257c9a586141aab9c6a90d5a17da883c07308a941ce36492f48d0b1a1432649e585be2792831d57320c53fde7fb910702c241ca7fcc1611ff141963d8978e9fd73fac83257c79f6a16c47e057bd867a4b42bd9c7eb07a54f163f895fe912b22549e293a6adfb1b542cc96fcaf57184c0fc85ff26b95e96011802105d95c162c89704af47194c37a86b90982107463d88610c715e7637a865310cd28be3288a2eaf370a349de828eaf2b0a04155832b033a02d2b7cc6132df15e362c9802104aa0baca48941b065612240a8842eadaf01ac036941a877f0efcb6b578984aa597cbc2c28d01920222171c2e301f60bcabbed29906fd500e244940293c327844ff810713555d8e3028a7a9a1736b468c4c658a2649ca5f4d76319c12f0636195372f1d2d2e5a58d0b03ee2fa259bcb3717823192bbdc69f05e15d8e0fb8be2a6c74d8cbb656cb8cb25b2abaec081051d5d363f387e0ae8706347724b018d8646da55ecb01020a2af2b9acf010c0a3c1ab98c6131e5d308e0828a7e94cf308c5338a70a60f030c983572d8b32192ab8cc1f91c79211e3668846a3a7468c87682f923a508e69b08238ae1706640c9976eae131664338864aae0f0cbc9148369047e5df2b82d60f0c015c061a78378ab2f1974acb56cb83f63392a62d4c52d955bf633885f6adf307e467256f5819a07228b1c48f22c5552619e86c30c1a516caa4935cade7123c243945c9e5b067c79656e98daa19c42fc545b8432516ab11d797285a4b12aefc5332c194aa6360852f2551304628b962297bf0e1421095df0759022e01a808a965f30445ef81f9165d558619e82e50629442e26095608a2b14541954fe584aa0ca419286ad01e25a6c32749e78d6e1ae44f34e5f9cbe442c7f24fe18f520b2272fc1631fc9375e0b1815d1fc1088e1c185d70542088a6a6ce5f1bae0cf46a655ff830603043a6540f8cfe1a0c2478716a38f0acc133510d8d9a0864a0947c3a4520cbc3e14cbd997a45bc8e38231234532f665e82370466464a65ed15d046a453a381c53324724afc65e8702a0ff456c38b4fffabfe569a7f4cfe902c205747ff4fe99fd2058c8865065a0ca3f0a7fecffd1f6d41e6a07906f80320152835cfc920de057c83f5069a0d2057c83c5065a0f6057c8354ffda0ca057c83a4fe59ffa05747f2510b82c2442ab71cc032dc62f5ab73cbcd16a207ec59e4d1b83ea07dc68d4c03adce5ba45e54bdd97ba32440fa8c0297bb07e40fb8bdcadd318145e856e78c1a184c7bb56e39efe18247c256538c2a3dfa091c02b04e2594c9b340df81be048ab69c61315255ace0f5825ea5cf1b0430b86db25ce609ab58c4872bad5abe0f285ed04515ab686584e3216d5aae27d8154ad4b07ac95656a38db218b2b4fc0a3016212bab34c2e5062d068e0d1812cacab018c0308fe2a60f0a6498393b09c9b008c0108e4cac9f))))) (q (q (q (ReplayFast.packedGroup 6 0x1facadf883187d2104c2048fcd27be3f02005d4af1f8e30147d980c108d64f247db804b02fa028c0058fbf033a3ec4030959110621d1c3f583d52bc30fa402c4831ab2252bc7e38c051f66002c7df81a51f96158423580c11f924f247db817d01620a8c14d82951f9e3ee47dd96b107d210241ea8fc10fda1fac41888050a8a127437f9503217156467e493c91f6e028cac8400ba95e3f1c6028fb308d603047e493c91f6e028c150800b2b23175caf68fcc980b4f2460254af9f9252bc7dd840f2d6152bea57840f1f9152be9e48fb72b223f3411a80a300aa006400a93d52b223f3492a97c701525a7ca578bcaab7f028c02c55919f92103405880a32c8156160f58266aa87166432285f8aa6302fca7fc6191f6553de05880a307fe596402a53c9815e089c05193c8a9774aac02c43fb87f649f2a4fc4e307a95186117828ca89f09fc16a53cb83ca3ee4011801d053e3f3c9e5941f1f96138c7e185f52f754f2e14980cf1f750e16234838508414aae2098fc8a4af3f1ca238fc88c3330149558fcd0c324f4c7da82372bd63eea7c8c3fd20de495a602cfb725563f340668c051f9e3e447dd929900b201447da83e9007608ccbe395be980b3edc6028fbb1f234aac7e682350c333f249558fcd019a511c02c93d31f8e0ffc7da86191f8530161568c048c3318647c842af870a2a82092c5cf024a3f1c1578fb905523eec15b8fcf00920a44a9888330cda02cc05786ff0e023f2c9e5855a824b0abc7dc806305523eec15b8fcf00920a4405980af018611bc3a687450fa61d9c335866d0c6e1bfc3808fc51f96157427d85131f6253fc18981468017063402482f9000a1d1c9a3934b00160892002c005000e0492077c2250eb25752076c12901da03baa22d4171f9d0b2e27182caa7ff06949ff543787fe3f22a10c62f04cd501e2e78686a7b7033c05a53cb8ade3f229e0c063053a1d1a9d0c29505363eec9e08fb8a4a70e449295385a4ba497c7dd8469018201340329261270a3f2c0c293a0a70b0cec930804d00ca11a406087450fea20fc7e4846900ca104c94b8fb50bde3f0c9c2855f261a01647e080a3014e5114b3345efa83a173c2f797aea70b11a4400930d1f8254441f5849ca4c30a44149829505323ee47db96af1f9d49761f58fc100760fa402b49858462075414a846b009a030c053848f09123f2c7e28065130a3ecc0c285612bce20fc2eb88011f9a49741f592611f814976235849d24c254424c2c06508d6013492e89850fd61d1c0c7818b1f5e51447d84985870e26149b2c3d30bae3f3215dc18f03160aea997c1dd1f6a4f24981c1e903ca3ee40f780a7019e3eec144826b260610041fc8fcd0b925f1c11b8b38a607008c1ef52d387be029c02a457388ee15cc7e552abacc23f2292fd65d1f9130169b683771f792616a028985024e3eba4c2c0cd09c63f247e584130ae24f8c42cc52709e1186e00a80528c330e0c92e846b2aba186492f85b11f76030c4c285d71f6e0adc30d83d110b212247e289c3293e2a8242cc0cd27b602d47d781992f6d186e2d883830fd21f8c5508fc50fde216492e861924be12247dd861b0ba63f3c2eb8fb7056e1facaae846b009a030c60280cd016a05f40cb8747052e3efa4c2c98507a5497e7de8619055a497a30ccfc924de3f041c1925d1f9e06ac2e994f71f761fbc94c88592f8e186436c93851f7949de06184a2a4bb0fac7c8cfc924de3f02602c5cf00ca3f140318fb9035659c47e74985af62186a44fd36500a921ae9808fb48f3b0a7c3ce485b870e0e147e18fc107f2016a29dc0632c650cee0c0817f057750dc7d740eb81a203ac1f493d481d703ac05f93d31f6503ae9978fcd054611e42ed8669057621ac335862f0cda1ea406882bd2b620b340be833b1f7e14ec42d8fcb25a612041c3950101d63f12334c23504623f347da831d265e3f1a18ec1ab1f9a4a5c7e442bb8bb611e43f5934b07a6003caf040eb88fa3eec7dc829b03b6176c110934b0f521e443e984790cba083c03680d100724cbc7e6866d01d63efc15d92650e0202d47d981991f9503ae23c80eb1f9608247d992771f91082605f818504c503ae23e829b034a0c741048fb302fe03ac7d88513086508263e98479041115ce238846b1f8a3f1c03693ca863b0a4c0ed85d7046a08843c887d3034a018c0d58479063a3f1c05f84811f6608262b982088a7f14fc7dc933b0f221f4c335862f0c6e3f1428992908a7f122c0d29501064203347d981811f5e142c0ac453b852a08d42ea86690c5e216c110879110121fc423d82630cda061429d853f1f66128c1ea8fc71f860ff4b50485b8baa08d4aae82950096074c003800f03b63ee4158826104ce09a419082c91f621ea43f594f71f86216c7e5847b03160c7242dc2b1091606949e595011f8e03342378c0502fe3eca334c32d0baa557414a94210cd211bc23d8fc71f96216c0ed8fb905624f2a42dc5d5046a0a54110879110b6227c30e42638baa08d414a831d00c601840038fb91f62501c1108321056209a43c882630fa618bc335431d852a012c106874b2686074c0ed883304d23ee433594ef255a18bc18e97e890bb19ac21c862f0861215e7e384690a7349f47e240eb830205fc7d78fb10a5203aa165c1291f5d08262ed961b0cd906ae14c80c308d601341f794610356) (ReplayFast.packedGroup 6 0x3f3c0a18fbf0e22006c1258fbb01de002ca98821f016a4d947d7818700c2012404c80d90e8a1d9c1b18311028e13ec9ec414384963eec2f38fb726ca3ebc17c8142849703ac7e7801b00160ab4a1093db043f03ac7e793651f5e061c03092d31f86012404c84670912123c241874d1f8a3f2c7e387f1043d02760758fcf26ca3ebc0c3806125a63f0c02480991f7654c4211874d0fe20274244848f09063f147e58fc7043f0e1c271925d07a102767dd953126ca3ebc0c3809900c20124211874d106a1d1499e85e71f6e087c7de82f91f7e03bc0758fcf0272008400a801b00164ffc7e5809d1f720d1c2f38fb703b64b4c7e193651f5e138c0c380990042002c37f85470a8a13ec27e8fc5086e10bc317824b06220d641b98fb30ac211647e3409da5a63f0c9b28faf001603ac7e78fbb01de087c2f38fb705f23efc9ff8fcb09c6006c05a9531030e0264030804908461d3441a87450ece0364010809d0dfe151c27d84fd1f8a191421b409d80163af41b1864506220272211d3651f5e179c7db821f05f23efc7dd80ef01d63f3c09c92d31f86008400a801b0016119c23b8471016a3f2c7e287112bb219141a3c36330aa599210fcfbb01de4b4c7e181431f7e15cc7dd81431f7e54c40758fcf26ca3ebc0c3806125a63f0c04c80d9268e138ca0b8fca828703bca9880eb1f9e179c7db93651f5e061c03092d31f86012404c801b003e002c10f87450e96226c9f781430ece1fd43e884e31f720c447e58fc92742099c05a862f0c8a3f141c3842309f64f642aa86ff0ae20d1c1b38fb2843f4b4c7e1801b0016119c23580b501a23f1a077d53101d63f3c2f38fb726ca3ebc0c392d31f86026406c8021001602cc15c82b31f7e3ee417c8313043e4fbc0a3847708e213ec7e58fc5086e19e42ae40eb8bce3edc9b28faf030e01849698fc308f203ac44a80b325a63f0c2f38fb726ca3ebc0c380d900160a9c1558fb91f7e076c18982f901de22649888fcb1f921e249e487671f8e592c0a34895a5a63f0c2f38fb70bb64d947d780d90036002c9c580b7279254c494380b51f8e3eec17c848108fa3efc7de8fcb1f8a0dc49fc8894a7174b4c7e184790bce3edc9b28faf030e01849c580eb81d63eea9c5d3651f5e179c7db93111f7a0be49c58fbea6234b4c7e1847926ca3ebc0c3809900c201243a687f10e964c442f38fb70bb64b7c1128669001e07547dd83d31f6a0fa49315287a5a63f0c9b28faf01b2006c00580b7279202d47e3848108fa3f2c9438fc48bcf179c9d3c01f0455179e00f931d0bcd4bde38893d88bcf173c7df942d1f9a17b42f393a682874b4c7e193651f5e01840c380d901324d1c7e484e31f9601243a587d10e8a1d9c97b834302863ecc1b2815b27c14fbe9698fc326ca3ebc030818701b202649a38fc909c63f2c024874b0fa21d143b3943106264fbc0ad92f706ca4f847d953a7a5a63f0c7e7847926ca3ebc0c380610092026406c8021003e002c3b48fbb2a62089cb0787450e9602cc7dc876710660c4c0a384fb0c9610dc7e28637274e19bca218fcaa85b4d9496981390c0650b415b8542a85b3f6cab985f70d5603d2969d437004200549694857814e0f7a3cdd43701a2215a3b6d3651f5e006c005942d01ae3efc9db82f91f6d1d663ac95ce8ed30aa42a14247816608a210fc76d0fa21e6c3b4934b03b60be4123821f05864fba075d5310bb658b47da831d01d63f1a9d0c46701b2007c246848f09123f0c7e58fc509fa4e9c1c393a0a9ef002c11a94f6a843006c00580b7279202d42418fc6a743108c1889420a6cb002c09640998522007c11380988a87007c113409da74e3f1204cc2910036002c7db82951f764f6c7db82a11f7e0a44005809906c60a8c7e784891f8a12347e18387091e3f2c9d08fc705363ee414a8fbb05423efc04e80d906220c847d884fd274e1da43b787eb0ff2599c7e0944b24ba4d9204cc2a31f9e12247e2848f1f964e847e3829b1f720a847df809d01320a4406c801f0dfe19dc133831106423ec427e93a70ede20d42a1856129fd4e861518fcf0016120c9d046438e1a190c35856418e261a943245393830a4e4a077c2a309c6176c07752ab88de0a943a3528d9f864a342e992ab1f994a367e1838308d60fa41e987eb100a4a329e0cfc11f860e0c235804d00da0fa49e4800b090e59047e786191f66033c9ed93b7277a0aac7db8fb91f7e176c0c197b32781590600584872c670ab49ed4aa1891a002c156955d27b51f8e14a80bf03aa08843c493110fc62a847e5846d2ba656fe032853895431234a0e927d2d1e0f7c2f58fc51f820e045508fcca663173c2eb8fcd08264cc29e8c2b92717033c9c55351855a4d42936d2eb07a117be06880588677506400c95bf1f9a49b400c93d11f760e447e280651f8e11a47e486191f6602fc19d85ef2c374a5c7da55bfa8320e441c48fc12b7e119485c8fc707e239aaadfd41901a241baac8c00b05220a64a7bd3db1f7552be11982351f6a498c7dd53df87fe49f2005c00b1f8653dc7e453c9818253fa005c00b2b7d30161f59428801752bc7e3846b00163ebc0cd8fb100c205f49e48fb7009606547d980c103423efc15087470fd620c47e4400ba95e3f1c23593c91f6e012c0be8fc9180a3ecc060800b09c63f2c0d2819f1f7e3ec415080610e8e)) (q (ReplayFast.packedGroup 6 0x3eeca98834324c9082604d8fcb01d63efc38086191f66061423d955d2b22002c06793bd1f724cec29d879127921f4c7e3956d0c6e494c7e240eb88f603bc7e6955d0c323ecc00582091f760aac9ed409baaba564430c8fb301d6026c0c1817f1f7e14fc7d840eb81de3f34aae95910c323ecc0758fbb2a620d0c9328fbf04c611bc7e3833b87fa0cea1a1c04b2aba00143d487a5269651bc11095e31f8a074c7da839100720092075d55d2b22002c06793bd27b63ee41558fbf06860be40754343a6761e343e787890fea033c002800b0686108c94a84110691108e1b2933b0f124cf40ed83330a8d0d0e002800b0f160d0c208cfb106221f0427d85131f8a11d442d88a0841b18647d9800524ca4d3c7df4143852a11ac1f785d724ee20143f5934b284903be0a18fcf01de3f0c20081e5abba006402b40ef82863f3c92f8fbb24c20b2c7e393c90c323ecc9b28faf030201242358fc9082603bcb27902b252e3f047da83eb041a1d1c3f581e504964cc47db420d80c623947dc82311f6e17b411740ef82863f3c1658fc70c323ecc9c28fc509124d947d78005001608342718fcb01de01847d8969b0a260c76291855481df18647d993651f5e0b2c7e393c924be3eec9308fc9082611ac0c080490e8e1fac07789c503ca4a5c7db82311f6903be1658fc71f92104c077420d8c323ecc9b28faf05963f1c9e4925f1f7649847e4841308d6060410680ef15f5083692f8fbb24c24d947d782cb1f8e11ac30c8fb303024f247e48413001249b4077c3eb01dd050e92f8fbb063a3f247e182cb1f8e08347db866902850c7620095bf08020c741658fc7279211bc9b28faf0092497c7dd92610c323ecc0c084010ac21cb429c82cb1f8e40aca88431d86763f2a165c4110bdd0aee2449632855318647d980050ac24e447e5424b88d60fac9e3420d882618647d993851f8a11acb2e8059261a015c0f28fbb014a029c7e0801700321fbc3f5829907d608a44198805189a173c42e41439f8606ac7e6820d1f6e0c742ed8fb52bc64d2c3d48142841b06ac7e6841302861ea43f581e588d601649868057014a3f0400b83eb070608a42e783d282874ec41b2936f1f79049630c8fb308d6123c7e5925d0ac249da078cfc3014e3edc0788fb5130a3f3c0d594bb1f9903c614a804d2792119c002800b063a3f3c244848f1f8a3f2c032838724ba0aec3a387eb05960f42075d3651f5d02767dd9531091a12147e78fc5045207740f28fb51f7208dca8540998b26172a00dc0d726a1001601092d31f8602747d880f101e60014233847908ee11c42358fcf1f963f147e38513086e10bc32086b10e162a0c25385ee800b04947db80051f964b4c7e1800b1f92006c9e4953101d63f1c7dd80b30ade1db415682a70aaa3f3c7dc85db2b9e443c211401ba6ca3ebc00d818129fd006e0928fb725a63f0c1258fbf00360aac15882b91f763ee47e7806303b6176c33495e68037006c0a185431f9d006e9b28faf024a3edc00d8fbd04963efc9698fc31f9200147e5809d1f62012404c800b0e8a4cf4154820d042215147dd837129e20d647dc83110a8f4dec13482d28a8b58b411a8546841b04947db809d1f624d947d780490132007c29d820d1f72075419094ef29e23ed4a90826906ca4c247dd42a98b9e176ca22401b84963efc7e480051f960aa42a28fcf0286123c38894070035092e9b28faf1f9204947db804901320be415485451f9e050c3a387eb024a3edc9698fc3002a092a00dd3651f5e02640248747269604947db801b25be0894a7b81d50a8f586c7e64545855204947db92d31f864d947d780490132176c2a1874725be4d2c33482251f7607549e24543a5a63f0c0928fb70bb619740028fcb013a3ec4010801b0016018c03289951f723f142438513086e02d49ec86472e490aa60529434824b150c9d382a91f7654c49b28faf056a3efc0c68124884702747d892d31f8613ec289889d1f890d1e2438c6481d7006c00580b7279202d42408fc6800b007c0028fb7263a03aa0a8d5bd26a903ae7df80051f6e1da47dd953126ca3ebc0c7801f045604941134005a6ca3ebc00282f908463efa002c0eb1f764b4c7e181511f9e176c1a393651f5e063c271809901b24a1c0029346884703ac7dd92d31f8605447e785db068e14b40058fbd06e20d84bcb830c868f4b4c7e193651f5e036415382ab1f723efc17c87590e6d05460758fbb26ca3ebc0c792d31f86138c04e8fb10132036400582ad2842050c9a3815105f23ecc7df837501a60d640a581c6828702747d88021003e018c0328fb902863f120a8c0eb1f760ab4a1093651f5e063c9698fc309c6026406c9325268e593c17c93d11f7d03ae9b28faf031e4b4c7e1804901320054a9886191f6603ac7e781510e9a1fc47e4824b9062015a0a8c01f00c601947dc8fc502a2087e32291c681d754c49b28faf031e4b4c7e184e30132176c33480ea82a302747d892d31f864d947d780d906220c847df82f90e6e1f34a2f4143891219141338151086d03aea388ae107ad02769698fc326ca3ebc024809900c2061c1258fbb013a54c42e780eb1f96138c23b874d0fe2527c1eb83e9070603be8158fc081d7050c7df801b04963eec077800b2a62087c0758fcf02724b4c7e18021002a1c4421184711f8a540c1a3442381d6) (q (ReplayFast.packedGroup 6 0x1be037826d1e750e4e1c983de8f5b27ec3d68101020e27ba3d6ca4901fe338a3d2c6d50e2d1e8e9f887168f3711f42174791887611049a6478d88e654222dac8750d2e16d23c5c2552f1a0c0cbb04089807a02223c4c0ff0262275cabb476f87260f8a3b6c53318c1181ec1a8eb488bf193c146848908bd03c607886070c22182c7bb46078c0e3dfa2dcc1f90b720bda3b4c3210a211d6601c80568e6f1be4bf3472d84aa0a32336c8450f6256e42db466985be1e9a320c34f103918761d496568c331a5c92245b9aaf616e22f9c68f30c1043e0108019021d17c62f88101020a2aea2f8caff01fe339a2f3c5e715ee03fc66e45e782020414558457380da121ca9245478a8e09b4137915f089245822a3c54704e246e422491ba8a8f455c22491588a8b2ca407f8d288a870124026905a8a7f3ad432b8f4e8a773d24c3d8f5e8a73067c33144a79d0a192a23ac1072bea136a21bc65b00e65e0a211c2770f460bc2208c6a529610f5632e85e287a74a04c0c439584ba56aca194349817e4d0a1a3c339310d0b3625c83a909a90b2616e9539110248da15dc1bd02de04b47ed42a9834a156a131c2550c9d0836214864e813b02fc04e4209a19e057c7e9415393f2283419c833d141d000e23680bd087e13f40a2876f0ed61fe439e841f000601da0a1c19d1ec1049628d929081e33a1ca8c8e9281df19fc34384890c9d03b619081530a3a1f0204dc571068d002e2b792668013142c0aa4005841a173c002800906923eea004d257000a08342e782091f86026c7e780ef1f9a5574005846b07de03c415b80b5091204947e28805070e5eca002c0ef1f9a02940678fbb02863edc002823710d50016106809b1f9e050c7db85f30be2002c00280ed1f5d00160a18fb701de3f340678fbb01a23f1c1048fc307de11ac05b820d0b9e013430c8fb3000a06041319277100a201c40087eb0e520f4c12583d524ca00241c38fc11f7e20fc7e2803b27963baa131c20d01363f3c0688fc7019e3eec05b80a70b9e08247e180ef1f9a18647d9800b1f26157c2b08fcb04c60a5c9498fbe84c706041f7846b009a098c3f3883f00120f4a131c18107de11ac3d2880110aa0b34164849f0c3a06d432d8d0325d60f520a1c2091f8603bc7e680d11f8e0fbc23580cf1f7602dc05380a5041a173caae86191f6653dc14a82a9028508361048fc301de3f34aae86191f6608347db85d704c6029405380b7019e0344a7b8fbb1f8e050c14a846b07de0aa615490012b61098e1048fc301de3f341068fb70bae026c7e7955d0c323ecc00580f105763eea078cfb70412026c7e7955d0016098c05a848301e23f1a131c0ef1f9a08d41048fc30bae026c7e786191f660acc15c8fb91f7e098c99d434984123f0c04d8fcf01de3f34aae86191f66002c15dc01b055a0aec7e380b51f8a4f2423583ef091e0e1c7e583d30ac21fac402849d2a22088601d8050841b026caa08fce8413082404d8fcf091a50dc1f2420981de3f3404d8fcf15423eec10480d11f8e54c4aae80050b9e17d47db8295046a08343d487ad2696202411081d303aa3ed401c802507120e447e08fc506770fc44e1420d86763ee404d8fcf15423eec0778fcd0bea3edc11a82950b9e08240688fc72a6218647d9820d05923ebc134943706863ed43f18fc8868700e49c3433b81363f3c5508fbb01de3f342fa8fb7046a0a542e782092a6218647d9933b26961ea41068faf03021e6c29d420981363f3c5508fbb091a03bc7e6955d0c323ecc00580b505220adc15982b91f6e3ee47df823503b608242e7822104c74d2c3d49264841318647d9809b1f9e0ae47df818305663ee40318aa11f7603bc7e682b71f6e08d402582912a6206ac7e392650f4a20fc2348fc507225eea04dc0ef1f9a5574002809b0b9e17542e98fb71f8608bc7dc81ab1f8e4f2423782631f6a00e40ee952f004a02941c08389072208247e08fc507d25f7a131c0ef1f9a026c2e98fc30baa3edc2e78263014a4c0c114426381de3f3404d85cf0ba63f0c2ea8fb7286e082602a94f52fc506ae0688f908137026c92b40eb854e513a04ec2990e8d026e04d8fc301de3f340d58fbb2d623f2404d8fc301de3f340d58fbb07de4f2430c8fb308123f04125928d0fd63f2c40293c113863f1204dc0ef1f9a026c053847f090a3f1c7e2809d1f7603ac1ee926300b63f04232951117ee5f1c1f88e6881d7026c0778fcd08fe3f1c04e8fbb01d618647d9848b1f9615847b4857d07fe52bca7a8fb681d72f442428fc508fe3f1c05380ef1f9a0f74931805b2f8e1194a888bf71721027604d84851f8a019430c8fb309163f2c0c2847f1f8e15849e48467014e0a6404e8bd111da0f74396805b2a21027615e80a7016603bc7e68235046e3edc7da809d07ba4f5204dc0ef1f9a5574002809b01d63eec11a82371f6e3ed401c81dd004a0e241ca963a81d7026c0778fcd2aba564430c8fb30016033c9de93db276e3ee41558fb700c6076c72f8fbf009652bc7d7818307fa0be47e3822527924d2c955409baaba002c04d8fb701d63eec06793b681d7026c7db932f0c323ecc0758fcb263a3efc0c1836706763f1c2378fc711de23b498340ebaaba564430c8fb301d64c747df40eb88f61c04932866d0fbe1e9204dd55d2b2218647d9809b1f9606140758fbf0412) (ReplayFast.packedGroup 6 0x4e6e27d842ea727138c86f50d3823e434a9c5c2dd184d3d361978f4d24514e1637b8874a50f0b74943532d8ca64cb27d8c6571f614dbe39892a2a2e353f48745167a2e2459a9b5c6d30dd945c62ed9170a6cb16649b0c6712e494d7e3258070a6a3097419544c7898e48d244dc34f30b6226a9a7d15b0fbd4d3635f86c316bd4d1e0d193492d794cf63df9412a0c70ed42e250058c4a13ac3744ff78c4a1ba47efc6a50b9107762cb81dd0b8d2d2e59b8b4a99fb33f48314b1d963a05840af907c963b00140ae9004960f2c44583853d163933f67fb816302ba3f7a677d86b19de33f299dd33b2062030c813533b817602f48e15331a66235e66bc8e890c2e2f2a998ce932ca62f5a804c17b00e21f02135c26b20114cbe389836290af0e241fc8856a41b0fb49065211a41248441f5921ca1ff392c729852f1c814396224802d07d60e0c125974d07593fb602f80651fd94346358850f8a1e121c1cb50cf98fe0b0c7334fd39ef63d3c78098951d892dfe1618c7c80f311a421f849d26d601e2267c6d916fd1336060939284db1ac426784cd004908267eb826d1fb2112487f4003a1a2433c8728fd321d608240bf8002a63b1c542ae436786ce1eaa988cb270ca62bca5bfce5916fe3992251c46f0945307660e89d6a61759b4a9685caa613098c2449490807f00fc10549e594fe15147098e651a5227947c74e77a37e3c0270bc6f30df2385a14dcf651e5e14dc7c042498cae39da0edc1db05360922983c5a104a6192a981c255051518d631a8f6ca5ff1224a41433b81860cea7b3cc0528c65122689c06b2d252af603093b293d32af44f48adc99df344c29e8cee9e4b3c947b3523b869e0c928a9d23124765cba090d15302414bae0fb81f917e1151e3d680050a8e3b2a96fc5f11376041c4f95085a10a001296ec71522c61c5a96dc35b23994b4e0bd851d1de54b0e16991c29f833f041794adf95be3e3a80dc06300be406a95bd36104794abe12a85e2a557196432b8c34a52b07e4a0686092ff94a4e1c98600a2ff59cc1da862a914322841b54cb1835e45fa651c6f70df2328a64eccb1155604f464e5291833e055a946d2c329594a1e3619634a5031accb13526d8a5a4552933c5e7156149962bf9712a4c31afc30686daa4bf1884b0b525d9e1a194c750458f90721f5c0da858f25b9495e8b591c50462467a2c7c58f0ac9494e2c38846a48b0ed404c524395ce32d407f8a24a377122421747a3832e1e8a8dcc2b906bd2c0e3298cd4937f26fcbf88b0301fe33aa8c8c0210032045263ccde50cae382260ec67528b92ba67be8c7895a704f460e87d495a3570cb3447cf827a1f3a561cc811582041c6974abd95a627a656889e915d1293e0eb81d5232127a619e8ac28bcf179c522810713d127d6afa955e937b26f455e810101fe33a24deca4f137a041c4fa4f119e2232aa641cc9d10e6320a8c0c47b053206140d89342909f1afc42745458a8a29fa8b0c32f2cd12b46199832f15a1457e439815d1cf5287e0fc8a1e93cb06b44f24d399a7234728accdf122af2b6c0838ca887ef172c1fb85c69ca35b443ba4b199f1619447c04ae59b6e19446e242a185420a748c74a6d95ca394458c81ad14d9443e5378a25036626ea3cec47b0f393b460ae8ed0a1e7554c17a50db963e346478097811efd34e678297811641289e5138d38a1171aa43579584a0b70cf4b8f500f898260248855001b0b64ada507c6c5141d3ffe36397ac9f9f184cb8c444d8de611326b0c0af1ac12a862389608870b10ec1c240d781ae2a82602c46b1809227e067889e9f9b122c9cd4fcb8b325ba2065c47d01953f2624495029f8f017cb2a4159833605621c7c6f3071d34361aa8d0c8d1b1bdc3464fc587d64bfa371c0430dc5287e3288a1e9def1ae477b4c578dee315a7e1c6b3291d3f0635b976a9f7f1944adb444d8d72113263dc6b918f53ef632c9686984319646104d6186a235827ddc6490c9e1234b484fb9840e4e3c1054539818e51a2289c5130a71037e0c380de9f6f0674a804009833e03940b880089f6b0fb4bf5476f8d4a1ab43b74fb3856a08b2572cfb3035e06d45724fb3ae8e288a7d8c3a929891e4644b97c510521e442804fafade21b827c9c537255d3e463df82fc98ef14dc63b4f6183820dfa775c6cd28b53af6191975930a93a1e29b97bc9cdf4d7c91b4e698da65c0caf99617056e4c0272fc6232b3d33060cc930a98ef06cc7ff4c658b2252f2630c101284d3136080873129bd16fe0f185bf28c92beea99888095c33d7c09e8b2a95bf3e1432f8f889543120c2594a0f8b0e197c2ef427d80e6490c13e4a0d83ea07dc68c49fb8ce251724fcc6b50d6e39ba2cec5990b3a099a4f7c65b10cd275e3278649138b0acc34341cf81a6073a4e1c11f06011e2608f8788930b5e9ca7048e58d6e528a3efc7df0e2d228696d82fc913b1b0c36e489b869e1f7cc1e489983f216da44ac6f905ca21da24fc46b093d16de35c887b0dfa21243dc85b690d719640fd88450f6216debbd85b690bb15fc34895870c95216eab794a090ab1ae463b470786661c1a090d08b2266403c86d9181230a10fc0904835881a12aa418c0ff020a2b7a403c5ed2a811fbe36a854d0cf61c4a3f1c3b50b991f7e1bd837922c61c523e7d2e90f9b228c3e2882319820c5a136cfd721e5)))) (q (q (ReplayFast.packedGroup 6 0xc021cfc39f221235e41f486032c0e560c0f78a7d2ade34221cfc39f1a4559965ca860d1d95564eb988bae832b04b49a4819506f554c6bb18a76a99314948034fc39396184c53b4f979e02184c5d24b5b8d862d6a164c2c930c635e416486d929d2348cb8e839f96061bd4b4d42c9873e147c164953094833ad43298f56859353245208aff13760b245874a419af22904b8e94c91f2e3c34526925d0dea17c448d4f979af2290436c830b29920b7408892df28ee3e5c3db881329be3f0aa64cd8522135f045054fc3a57a5c74b254a41acfa3f0c3098bd3174a1bd42c18a41175d3f0e7808b1f020e51dc3db881329be3cba520c4b914813e0e1a787a4873f1acc88485251f06348c37a8b03073d3e0e88485251f8635e488483b729923e0c30195932d5e5a7aac9d64f299335e47e193d722133f0c6bc96652212348c5818c970d865de467351099f8635e4b3295931f8635e4884960703de497a884cd85159a35cc6e28d95020e194c37a94c89f871b64a749669221259f4c0b8fc30dea1ee4b68cb272af229f2b61cb230c0a2c7ab57c51914115ab66db86051b7d5a7e35986fd05ba1ee4c0e82f0ad37340c67b5693acaa3612b48ca930c1a2c8ab27d64f16c55a1ebc78d84acfb36dcb36c61316c559a67b28f2f1a322c7c6db878914ed5646ac88daca65f1204241932eaccb5c74ac956579ae21352b2ad7811599594e36086c31b1d593e3068dbeac973aac3298f38ac770b7469e563394f2281419c8a20a21316bc32896071b892faeba28bea9ffb1b0c35f8db29ff34d5cbc78d369a9b37f42978df4942f285c6a64c9d9ffa375c7fc910899071afcb194b7d993a320a5bdcb7b0c0a184c5be43dd87ba15526e4c6f30dea37227e0c2dd020e0ea47e04e0d8df21bd470656338d821b0c6c84d799af254ba7a1cf43050d589e0839554ac370b7495e5617818e0a2a6b1c6d91ac55826185889aa9670c2ca5955e795c238526bccd790b22180cc3295e70b22171c0f795f5ac0e357aaf3c6030b8e07bc30b960716c5578e0fa9606a2a7454ca1355dd9d1e195461255d9aca234128a9c69909a90d26918888b0fba454c23d97411aaa06141a455838d860b740829582ab9f55dc769812f2e81570e0e18070ab7f02bcc1f4c138df21bd460955b9af76508c38955b78bc6506c33b842eab63456417b5593b0c654c6a98860d2b233ccc78394b71645563e5d2860d1e0d561e91b8cf6ab0b4a0c0e2837caaf72c0c6914f839f0618349934f839f06194c76555738776171239ac7351ffd55be53e8a330ca61f8c51f556d94fa19544ef556b8de61bd47c5555799aa348c20e8d04aa7b549c67b4731aa7a1cc2aa9c60d1f0d1cc65a789cb174a1cc45d75531aa622e92a9ec60d14f6347cbe08f06a45748ac59d5531969e5e04549552faa5e2e243068e8caa5f185c3058bd08a7305dc29c552dab8a371a253c22f094d549637c8df2aa330fe4b0295f2a37306748dc4f43aefe0a2a0f0c6ad03c2171a472c10711c92dee72a860d16f53c96359959297d73c947a141ed83da19322fdc0a317d517e615e95108b3717ec2fc848b0b355446143803f0515542e35e8533254d542628f8ba495a71304569427d8cb609f265cc53d098232e491b55038a4e3c02879c4b9020e43cc26b55018db2436a6b1d3311abe27e46b188810f623a2466182dd05e207e45c454ff861647ea3e6c33d220214cc09e87cca9fb4e5c91454f789822b429ffc4bb27fd4aee08f92baa9eb14cc96854bb867a04f4a5d85af10f152ee09e94baa98b041cb1a54bb91224d144394d638db64d743618d62a8b7516c744544f8ce619d405a52dda89e51720b3c1670a0d27e66af92dd15da28cc4fc8e83198639e43c4c1af0f1152c6a07871493f3147c4fc54af8daa19c438d41c7814e02c40e352dd8a4e27e28ebc149250505360e081bd24e6344c0a68328a05f0dd496e502da95e40bc21f843b205940be8eb8449205d52be81891ed08864762a51c54f0d061c62a4fc71730b21c52a4cc30b06fd51be2a79282a4971ae49254393af4a0e4a949c6ab0d5e4a4a4d7c9e3135d50e61a7983d1aba1c52398c7312bdd50de30494e0a1ef047c87b49f99cea50dc4fc93d128723a245768cc3020e5264a2d945f28de146c9f08e7f1d1a12ecb908d5ea933041c9e888971026537c73c548fad8657ba4f1c1070202278aa1cc9f927a214a4744946f287239aa514c3a91451520e9f49490a8e314bc737546f8cae39aaa2fc6511d1d516e32c8c24a89f49f43005223835a03fc91154458a522bb2830d6ad20c1510e08f8e78a86f376ca1b8e74a87321d440782cd1cf150de73c8a332bee330aa16d3d130c1509ea9e86932fcd50961d48fb10d221a4cac79656a84307e42c082dd2f525bfaa0bd57b2cf9471e2d985ad2e1d0ac613391c705621c52810c5992041501e11f864aa7ff22542d396509ec31f7c1a9934f25063d829fcd6fd24b227ea287c6a7072e143ca1c53f18cee5e5a9f7c2552fba098a9e8d3ef1cea4f4428e869b0d322bb466181072aad4fbe28c93d0a7c319c4a6843d5847e0f529e8c6f71cfd4f2e33895bca49b1bdc92653c98a4a04429e3c32102ad4f161c19498a78307bcb0353b7a3ca467c2ed91fca767194cab553b18dee1b729d3c11f21bd41d608081af043241d29d0c46b07a1) (q (ReplayFast.packedGroup 6 0x59ca34bc6f70df2303a30ec6db0dba220437b86970df25d8c4228de90c3a377abe3c5090e255f1630194330591528e05780b106a6528abd4d7a918f95ef64ef865b147d5ede6b0951e86b319c4b9693cb199a093c1ac5783af063f2a868c6d50b324f2c86889faa58f4b1cace57b3a4821a0a739c3a314710aa61548e72aeb35d6476a57b18c9e192433c951ea0d356dc1c5941a9fd33fa4834800486b3153c1ac531d905a1c4a38dc25f255a02bc0598679263a1c6abd7c64b0c9a167c21757ad82ae06740cf8716af53196c76a4ddd9bba377abd3c42b2f3b19dc3245795aca23a8275fcf650cae3afab8fd71f1465420e8429082ac870e34b2157498e1620b43244e0b9c165d22badc6912eb55e1624789d6adf75bec32c813d18bd5e0e9239708aefb195c37e57499d92196c639572987525ca430e4361864a2afc1b050738de641ca518c51914cd28a65158a29146134b6696833d06723742696cd2d0666350ab7dc659154d4d4e0599748a4233c54b7d8f0c9f235df47bf48a5814a029c34347058d921c147c888a4a41b1d7c09952078de64d4a77ac6f30dee3bd2902d211241a481c1f7920487b30e441ec89d6aefb195c76a577baf0a0a1ab9ad7351e25384632c8e108abb15742be57799d5e359c19c8e20aed728fc32b8a76aeb71ad4bad45bd8b7a53841d48ecaaec71bdc37c8dfca6ff1bdc37c8e009ea34dfc7a84427884e193abb0c5530a7647e2baec79b24b21052bacc3a91e255d469558c6f0cb63b12ba6d87d25995d1e2438712a1f343e41f590fcae83109ca0d54a58a665292630c06700da02840568c60ae7f439c8e682f9233942e6aeb89d6a15742e4bf790aa878f00841e35731978a125c5ca5725891a1c4ab8fd71f14dd5c86b0788070bc55c7e24b8a3e8ba7174c2ea85d723d5174e8cc85d323495c668fa91df089240d28d3d1a9234e0fac8d6571381de192ab81d27d0bd652d2806c0d320195bfe325864d00da4fa264ec21919395b868e890eb05f246820e4c0a5015e072248cc27f123130de27191ea8a7730dc29d5523a83a548cbcb5349a692068c38b56d18c3e567a7b9c4971da914ee7938f730a7a14ea61bd87b186e14eab10c2ad0d0548ce8f591a50bae480a6f0c3a71d225b826eecddd0a5e378278bcb1f027a3d3a768cf171da21f5273dc6571dd112d673d84b52465531637a949530c1512e6978d37284a34b29ffcdb50db54b7e548810717450aee36d88811106211415d5265901a4ffa921c69d09b1356637c86dc989b01ac033828c94db5d7405a48478b0e197c4234a6385ba5312525c1ef2e0d288e36c862a93c75734a25828e93bb1304ab849c9865e45840ae8b00937356ac2e5479d989a371462682c90d861b6c44087b10f3a27244dc924313b926e6626879d1392278c4dc82c90d861b6c44087b11446292ca3b8d229447147c16486c30db622043d886d9061a31343ce8a231392278c691978f03de222c3ee8a6d039658824f1c5271a46292c16486c30db622043d8978f2286278c0f7851d14c61bdc25d8d5924ca28b23cec79d189a0b2436186db11021ec4b688d228f3b313496f8d22842308443ce52df85921b0c36d88810f6231342c685271e19490ec0c8d22a28707e4bc74c4d989a282c16491432486313464b86e111121d8c56681ad01fe04da921cc4d2486194c2948d72a4870b2492151439aa2313662692df05921b0c36d88810f621acc4dd979d147e1494526947713e53bfea4088de989b0b2496f8eff0d861b6c44087b10a3e17c4abb8ce71576313467b4eff8db20c3436186db11021ec477f81cb2de2450c27b81cb2286104c8a256f1835a393a96fd2df0dea27cc2948a3f0ca6605a96fc52325bd5ba61618c52ad93606462252df8a4e5b2436c84f325be33dab64c52705921b0c36d88810f621bd42c6852924ba5da2b57c28d2e7e0a3ab4fc6f50ca2618250dc6f5113926b62948cd4906326b44188a1aad3708acb34c01700ad58861b782bd04620a1cb079136a5bf1b641868d5b29e6038cb109440a4871bd4c3045f1a5be17c45264eff996a490cabb4aad8cb60e8c8a949e39dfe163453a49af93c626bc55654958ca635ca4f5c4b91d6526a64f589a8843b161c330821c9c9f2b9c0da8b1a956729f4a368b2689472accba896c91c9d030e06184a28c331a3c30c53c7833a4f1a208c62508213fb60308feca6c71ae4a9944c38d724d8a070c0e1098516d637a949488bf117c32542bb8d6a16d20bac17505751e3e025878e81db06740764d0d80ce5e522a0c0af1a19062e0c5854099eb196467a4fc5817a3f12734c61f1cd10e5603583948c331bec30c546d8d8651b2037c2bd00dd55c635c97a8aa2b0194a8a4b178df255c2571d85b30fd2ace57189b5036a2c5a4d4c9a9156525ee1d1897b2ca23c6a949c6a725250f261648dff30c1011602283c8aa270e9c1d28a34a69f19ec9a74def85921b72630c4b308c90d561ab83552a251e8e3d1871694271be434786990dea2b646f78c61142555be9e9977caaa731247715475869e52c27e1ce0f0c0a382269dcb730c263822684c6f90dea34ea1cfd55317b10b261648527073d1cc64cc9475131d0e7e36c839f1f2e59f47e1958329d10e7eae38d790e625c74966888110fe1ec43dd839f1b0a29345d28ee319ce5e3c08f82dd0466) (ReplayFast.packedGroup 6 0x5e430098290c551156b9092dc87ab441cc0486c30db6220c07a86b32fba0f520bcc8810f8a05e21ead385177505e65ec817916e50eae1f993851a0905e61ae83d52ac103d602d852700b64a843ce8c1313de441cc0486c30db621fc3dd8523110220341b282dd02b6181c1d58455073a172c35586ad0d4a165c2c882b1222a5574143817302f2349416780f5181e52c222aca4107910eae50498090d861b6c440826905ba1acc22a839d0b9615fc2c883ab10ed1156c0486c30db6220440684550969181e50498090d861b6c44082dd0d66181c1ce85cb0afe1ab4352859110ee0eac1a794848757602436186db110e214c74b84bb1e2a0eac7504e979ebe3d5c4238f528c0f602436186db1102208c40684b52cae3c3477c8ef1083a5cda25ad7951d691156c0486c30db62204406915f1482222441e888710a61fec1d5921309b659440848f491eae211c7a9925f1cfe181cbf284b51d2e11521d5d8090d861b6c44388531e1a3be477888472a163c1c92f83aa94834974b288a40a543304c8c5c0992ce660a44f1515f9ebe594478a51539c0259446f851078a3a016a692c5972936020c88a4c1393de6024c128d25220e603c361980918261b72692c05b1a4a441e02d8099073a27bcc04851d0d861b6cc128881101a3114b288c5ea1a3339caab8d050976251a559d5d919cd27be4f798091a462c0c50d4a6387e661824f7c05b313202641ce86c330121b6c440880d254633da1f9cbed0cb6335218dc1072b6a5adc36d405b80b60c6c1f947f3acaa325a18dc05b063660243f98f0d24ba286a3f9c6c3063660243f986db11021ec498894772af51fce18d98090fe6607c3618a628fe71b0c18d9809164e1bd436e4475b0e21b7222fc10725010c6e04c967308160c6a227d53319410fceb498c9686370c6c02d9693192e0c6e36186d92ce618ac04c805b073a602436d888111121ec43e2880d107a0c6c22f982d07e660dc8ac852b2f8e113c9519477161d113e7508e7515fe3c548af8ef887e7016c18d98090d861b6c44387f3110220343fd86d92ce618ac2e78099073a18bc6878cc3169e2aec66a8ce7096a125c95184db2ca2058c1f993bf089d117e02d831b30121b0c36d8881101a1ec404c839d13de2ab4af391532d910c6ec0486c30db622043e286d92ce618ac04c805b2542624c2c98475156660b428b82ed08be434411f983706364562559c47530121b0c36d88810f62016c5569819188a51dc5534aad974a51dc54944758d862ab428b8099305a016cc0486c30db62204406839d08ea339a556c05b30121b6c440880d198633545f68aad19cd016e02d83b70132602455994c51b892ace361910715661bd48c59860a20f348c37a8b0330c12ee637b86f517713e96067828e981f0cb4aa8405b9f4a303c36c9613220e0b4402d54158dee6182883d5cd051d3eae36d88810f62609c34d86dc9f4b147c2558fab30121b8444088890f6220f44f79107282a50b46128c35092e1b64c30830b1f4950b628f8c68a82b07d477b51078a3e1b64c0796730c56441cbf59819184a30d4bf2941518a614dc63f5107afd6606463449ef8d666024370888113de1feca1698610dea348c04c839d1a1e2aec5f68cd5092e441a4f7c6fb17da27bc66a4bb98a322ee27d5d8090a3e5f742558c0f0db21b845ad8889107a2f145c48b952fca5cc477498610e6e14b45ec8fab16e63e0c315583981fe282ac1bd6352c520b7c69e582399ce557c682518ba92a194c16e8af3231628fac0fcd231436325aaf3d8073046607a18dd5612bce0c6a56ac6f915a960d609e8d04a5bb4b74315583184aa117ac17c54f016960b6bc480410e5960a6b39840b0131303e3ce9673181e0264310902ab04b07d45e0447589b659448ac8b1308ea3412b42c68f2d09608e32d8af32f023352c0fcbed303b50bc553581b9e0e3b8c1e78e74981f1e74b39809908161b64607879cb02b2fb45538c072af2277a18dd48906360b9464b58138bd64964a5a4089aef602240528266b01b60b46e252ab8cae19645fc4b39a5562ce2c05c6bd0de64d7436e888116724ac432b8b32b013180cb3982c89723196c7744b399672196c5c84b7f96fe2f5abf7c6f91be11c6e98982cb08c9099638d8264a95f52bc2e355978ce2178aaa1d31325320a2a240c48309021c625cbca95172e01cc59e4b7f96fe3992a86c6031f96300a96ec5930daa19c4aa192dca95f5b7c31553fd97762ebc6b58bc487630ec4b09499b870e54345504151ae1252bc33881508b6b19e433b80b4848b09144cd95970b692236367888c8bef1b5433893cb0e2a5fbc9fe43dd8daa56f438a85f7034a0f72c03cea10cb63112300c5990daa19c4b9689fb24b2180279acf35179507ae0f582b08cfb0d4433e58059d96195c7bb572d8ce2583cb965803847e5ff620b941aafd7301c32d8d72af8f1b5433897c713f55c0e36a867113f64f2c38a848706a61552a0ac6712e065c84a0a4af5afd62bd42608af6afe30d643ce4b5b8d822d6aaa1c5e3296a1884b079542ae075c0c31657ef890e27eabf5c4bb09722c128bfd17f01315fa640587bb06015f8e32b8d72afbf06cca38488d911a312279ac6571729370679a8d970d96370279ac6cd0d9e3cd20eec22b2e420772beecb3b0cb62e526efd67301320edc3154c0f8c56))) (q (ReplayFast.packedGroup 6 0x401cc30981f2df227c21e4c31d0db2084402d84bf062a442416883c92aba16d40de97f28793442416782d116721c5438c86a50c92192c289857305024dc40bd431d80b60844ba8831d0c3218e450d834f0791286e36c91092a7e4ed4b1086d5151d18e618e805b042212fc36c86710cf2286c185863894370c7410886d900b619e425f8a1b06292a3e18587de9437442416a81c12fe50c7630c821100b612fc18a8a1b0db20c741a78dff2ea2618250dc61900b6084425f83150db20c741a88523061617dc31cc05b2ea21b6431386391f524d3436e46399f66189c91e8cbc863b442438c93a5276a0c7230cc21100b612fc28e8314897f1b6416496e3089f5cb4a8643159746084402d83151e6a113c25f8ccd0df22dca25fcf35069e3b5c25f8b610dea333225fcf350d861b6c44084bf1772227225fc6b3097e2e4a227c05b169a2a3c5ae9781113a2e7c37c86f516e249745e4431584222e8c18a8639089e07e430c8a1b2fc616da50dc21117460c5431c844f03f22f02227ca1b04222e8c18a863930e2396c35986db110231e4227851919461b7263cc6b3110250947d54a1b80b608445d1834f1dae401c18a86392df2016c1088ba3069e3b5c69186f5200e11d231cc05b1a3218e473d85192ec6286cb2986dc9437016c68c86391cf6146475f8c790a7e3c5c6b58f2e8c730d3c76b90071b6e286c7bd43159746084402d83150c7133365ad86dc8c733cd431c8e770a3e2d6c6664e77969e1b641a7985b0a2e3b5c8d9865d17762d8c5ca8baf17a6160cbd146399e6a2d345ae905b0d8635645b8431580b60c5431c8e772b8e1b6c44081f90f624d5c63c96f89f5754cc64f4e77862a396c31c805b0a3e61c46664e5b8cae3352666c5170c392ce6aae91b28c730c545d182110db2016c1a78b390a2e3b5c66690070cba18e40fc8e5b0c4e39da72dc34f30b63eaa31ccd230b0633dc6829557098218e4ae08946862b016c1088ba31a32416cb2986db1102147c3d886b31cb654cc18a51b38e3215342a792832211416e36c834f1672616c28b8ccd0cba3b5c7628db71e5e3d3c7bd97a30b0e3ddc7d5c7ef28de3e0a76bc2551fca5a22666c34f30b64fdc6668719294615349414ba380b62e8cba88ed72df23db6b658b3a9daf2d3cba88bed1d3f07dc5e74e77861645ba5d1c05b2ca62f2c68c97511f5631ba59cc30b2e0119b63388ccc862b2b5c18d8dec8423016c59c8ba30cda0b244bc86f30422184c18a8a3d1ced0c5633682110c26016c59c89790de60b245d186d9062a39de73b8d03175d084602d8b390cda25e410882c91dae28f474f4ed78db2016c59c866d05920c541088e9f9eca3824b3e833d18ce564a18ad55d2cbe0954bc482d100325b8c2cc94d126124aaca27814f9c6a053c19442118cda2e8c02d851f0a4625e437982110c2659f45d28a931e6a586a108cb390cda2e8c02d8e9f18d63cd435e82c90a3e18bc134860d1c12396cb3e8f01163e0b7c3d7833d020e48e43dd934525d20c54c45821120b53a7e59c866d0592016c36c978900325b8c2cc851725552fc60fc8b168cdb2fc43368ba31d3e5be45ec4e9f8cae3b5a5f8c66d00b63e02336cbf10a4e19b435e86f31746016c74f8e770db93a7e8d9805b1eca3b1435e8f011dd20a6c79792a7088e549a336cbf10a4e19b2422cf6d1e7235ac7ab466d80b62ce45f88a3d200e46cc9ae8881108a2e8c74f866d26ba220437991d69d3f28f402d8ec51e023dec7b2947b0a3a3d3a51ed65f0e5a42ec033808318e638d498486ad27d2052ca5c466d972a07e4b0c866d147a041474f51b38a462fc65d1805b17e246cc7748e778cae39dc79a51b39dd25dac35e8c7923662c7a92ec2552f12005400c851925561ab4baf94b897e32fc49ae88810f622e8c59c805b24ba4a8477452ab84c64c2421752a19e6a450cbf1525d8d7a1bcc02d8e7b0dba016c75f90070a325d14b178e0b25f939ee58f97811e012fc628f8ba300b639ec5f885f12f55475e32b97d69cf7016c35e86f30dba5dacbe08f009cef3f3c6f24e5b98f239dc58f4bf19e6a3ba25d1cbf11a552e4e5c9942517452fc602d86d929d22fc2639c25527de0ca49fb848923ad2fc66398bf09c4f0954a488abf289e5c4a705c32d0cba4fda68eccd5284a339a639ce7b19a92fc602d8d18979f1864bad86dc96a714641d54b3980b62ce45a9897992f23e025a9c6f3167e2d4c36c94e92ff659f25a9d7510db253a43798b53302e2d725a9c6b307a659f259fce2718dd2ce602d86b316a62ce4b678b3e96a7016c5a98bcf1c164bac5f896cb1a552fc630c85b717e12f3e02d8b5326ba22043d88e5a96a731cc5a98bce98e7602c59f4bcf9a3a36ecc128c7296a75d447744b3f967e2f3cb658b529cb7396c774510986160de272dc6592556195c8a18be09c235e94ae849d39cb638444e951078be2427a74bd25d30c134960fa915c80f302f403c40898cba523201ec03d0111304e2ca85ca981f07241be4a418b96102c2e344078b96101c2e349ef820e4c42303ce43261503d635992f480b7016c29380f4896b52546e243d59b0a59146d141798b26604c9b040f581ea36148848c9681eb03d40bc910707a910665d28bd3172a2eec25d841887ab1b0cc048a09264e1b720bcd8090d861b6402d83d50606441c36d967301ea) (q (ReplayFast.packedGroup 6 0x1bdc56a45df8bbe3c54bc08b2a909f1c9c691884f112622761a78ed691270cd4449851b19466182449c6b519ce325c65486c30db62204932851b1a09213e2ef8d2a908b5bb44f94827ad9631fa393c7270f2f149419a4743954a0c6c62147278e4e5b2c622831b154d1c9e19a851b0dc2339c6828881097620342f884d68d2f5b2c60546758d6a219c94e8ca303f61a5a2efc5df0ca23ba22efc5df1a464d7444087b11b8a450c5e94089abbe0224ad7460184aa522c98494f91c69177e30086390bbe4d7443f923911021ec435e86f30d6a3ba4337867517820b748a185a90e4e21da394c4c11bed1c9e5dd84c1175d19d655d8d051a1e1f34aef91011c1632a2337cee926ba220437992b10d7a1ad45f68c5f17820b742d48e1b10ed180631c85df0c024d7443f92391102208c35e8da3159a36bcaef85330cba4b5419693f71b2a51f469e46398a360cd2300d35d11021bcc9588c068bbf148419a454ba6ba22043e2835d2ac21974a0343358b460cd226cc25529a219d41b044c380420552227c1ef19ca2f04bf14335889e184c19a8b94889f113c00881ef178200440f797e319c9128e4358bce889f335419ac335097e113c19a8657002211e60f786b32cfa25e437994ca889f539c19a43d185be58ea1d0d7c72e050cd632b801103de2f3a184c4172b5d00461d0805b005600441e883350db2340c18481cb09463e6a1e8c335002200ac02d83d1089e25e423c84c30dee3d3a261c6b310ea4acc31c44798f3a1b642a593cb2dc5113e02d8011104d0f4619a8c6a8743004402d8f2e871f363c6338da8866b016c008833510d636dca36976a86b3220444587b10f8a1f74768433791525cba19ac01100b62c7a177c019255500f601e96ae83630ea426c41918d661f5c3ec968510cd051ea4592e52cbd03ee08382f70b665ad2008c14701f60044309802b0f3a064436186db1102222c3d887dd22860bbc19a872d2cbe032415e874303620da219ac61317c2211474f42ef80b61acc4358faa8323321cbf196f8828f03ec008802b1a861b0c3098cad2a6e450a07dc6570022184c15d83a9179e3ba4b7c802b0f3a016c36c830701f61b0c44e86db1f52051c313819116720b8e9f08358828f195c309802b0f3a1e5c975925d19d503ee015879d00b62f74644925d19021be423a401180222e5207ad70716d50046015879d0c5e016c32b80110c0a133c5498b6317a2113c5ec88ef11da03d2008c0fb0cae0b8c67281f303fa3ba415d866f07520e941d085ab05de0cd400886c3113a1b6c37b86f910fe1eecaa38147066e146428f8bb4866f2e7428b8b9a802307f4015879d16ce2d6428c851f0c0200445af433595162a1c28c889d0dee2a32171c02b01f61e745ab802b1512195cb65889d169a2cc437c8b7924ba2da207dc02b0cae2d1415d83a90db22d045a3889d0a3e03ea0d8c32d27ed051e36186db11161f7444087b10ee60b8c57e948125ae1c9c3928337066a1ca43b58147266e51fa0c8c02b0db232d407dc1cb061226a47cd401183e65b2c015879d0d7e5db42618881110e222c37b86f90ee6214c3ee81b1071e06cc07d948125ae1e3c42785df009a11e439380110fa21fc40c88e6f07a10e3e5628519159106c637c86f7180235f492e8a8e81eb1acc379838f067249440d481b101ea224c14c847b2b950aee35982bb0d221a3caa74b4d8cae3f0259cc8830d662d4c6734afba762332a3cbc6b319565aa457d86da8437086c3cb4a8f9bf614646f54a298c0a342cb56979f18e9286e70c8c7e90d7396c68c4869aa2628a2422c6590cae2f82413d6532a6e18e23d2c7b110d66052337d2810d1e1a6cb1a463994ee2c7c68c95791b6d1876082948e843b1b3410e459f8b3e5e9a213c59f084d104620890048a8f04442a346198dee52ea0a6c48f0299179e37b943e88331b1c74340e180920382050c0a12b090f262059518863b1ae4a1043158d8e3e4a108c15b0bcd04860348ebc80eb0324686402b84220c74090802b07920b4403a867b0c7101d6108805b063a04841e4802b06e20b441a9955d0b6a01d2151c30b1ec100ae02d8211097e0c5418e8121069e18641e4852700560d4cade82a3200e106430e463986a6456c033979a854750acb7992828057084402d84bf062a0c74090834f0c320f24a8e837106a20d4c0ad86d90c4e3eccaae916f23464514941802b00eb401c25f86d90c4e3ea4c30402b88ce480c15182690dfe18bc31c8487279a122c32691f52a2e0a04060866f206a21a401580748c7318bc23392030546012c37f91ff2c82061492c847d2a2e47d44ca866f018255d220cc6c316b661c4b298bf128950f26108805b097e0c5418e828f0db205dca4c4171861632f2090c05b042212fc18a86d9083252cc28e81210f4a19ec185927306f504861e482110db2016c25f8315063a442416784190a3a04846ff9007281e1aecbf3412184221b6418e910905a21064c2d81210daa0c2c9a7412184221b6402d84bf062a0c7488482cf0792106428e94b30cba401c31395410d06514c244848f2ede5a2409c94f3047e0a0442293fd0a4e05bc0b88827024243440fc8fd28833016c1e49007042212fc18a87150d76147420c8dff0db91066108805b097e0c5428e87150d760f2429386db1102208c20c805b042212fc18a83c90a3a) (ReplayFast.packedGroup 6 0x51f432e8825105621b43e5857f293905ae95a816a8cdf4eec1bc463983f23a6230cd4df25b26042308c5370d8e1bccbb3947925a117ce1618bec8b6716cc98f8b3a8b6707dc0fd8b4e84e300148428271212116be3799766885310a44e081f9139d152eae88434899f1b1c29e9206897f1bcca9244798de63d6222fcf711ee63a4a214c1fb170d10960ae938087b71bdc66543d9adee348a1ead7850c9107ce0f983d50c261b642d1802b29d212fc79a847887ab07cc30986d90b4653a44e585250b4659f49188881101a1ec47cb8105242616c4b99436d87b60f621acc529007d07ce01f852903e50d56245848d0e310cd6639930283e700ac0f786e111021ec40f9833519c90cde01196ea866b168c95041fd9c5638d20f9cd1d0353149c01f413b8a4600fa07dc207005500fe01f85a307aa03ec3ce86d9027606a49f096e2835307cc0d4833507aa1e7401f813b0a36180c0fe82edae12583c7e541fd8c0a31d41768f52827700fc2d183d501f6184c302879d066a36d409d8639035207cc16e81fd00ea07bcbc787af0f76551c4bc826905ba0ce48da8b83186230cc3d981810cba0a6423d80bf29a226549a141fd83fa31fc7af82ed8dee5fea0fec5a319ea2cfa0f9c03f0db2168ca74413b807e168c1ea84ce81f703ec0d486c3007e180c19a83d50f3a04ec0f9970913f65e0c7e596fd047e10a4bf8820f079a07f417683372452552ca0943379c0237dcbef8e0485db41ac56d41fd9c82392c87f84c1295107ce30285a316f65b0c707832f244654c209dc0fb03521b0c01f83d50f3a0cd435a813b03e616640fe851b1c060bb4197833715c2458443c87cb0b5e1bf219bc6130d6a18645dd42ed8b4634ea0fec6b51bb2399c30c833d1c96582c106865d047e4dda0f9c03f066a146c2f941a9acda00fa09dd6d3007d03ee01f860307aa1e7419a8abb192e1b0c07d8dad196a32a409d8fcb0f8e083c99e40fb866a0f5401f8c9715761e7407d8cb5195234ac682832f027a27dc67b40fb885236b465a813b1a5651743e5865d066d00fe19a83d50f3a00fc0f981a901f62f040f781db0d861b6c3d2888083e703ec36186db11021f140f981a9250e2f0416e83d50d6a18e49bf81fd10ee16a436e41fd83fa27243948e0083fb392c2608e4083e706a407d86c307aa1e7431786db2d962f0444081f903e61f143618ae715b648a41978b0128021cba0d4c0fb0d860f5436d888b11020cd43ce86b503522aec28d81fd2a7634120fec7dd0b46196465a8bed04aa07f41b68d0e83fb341428f884519cd06a61ea80fb066a2aec36186db11021f1409dccb51952146cc1a916081f70f5464b96cb007e1e7419a813b159a03ec67281ef0c72076c5ff86f708be06a20edc2550e5a0214040842700ce61545718abf06aa16d4212864c83535b2c2928bfa81f70f54b658acd066a1e746a88c070a364f846d18dbf2eda22043d8880d01f6361428f8daf036651c46ca413b992e571c56683d1307258d2070c23f2e1100fe1ea879d066a038409d803f03522f040f78075104d06a61ea879d01c204ec01f86c307aa1b6c43f87bb05ba551cb65888b0fba48e444087b10f3a0cd45e0914303de01d40d48c1f11f65a646aa972f2302569a03ac2552cbe1cb42138067010a6154571935300e906a6b658aa6807f34ac36186db11161f7443f92390b4606a465a8d552e5e0af432e965f26064c1c01f41a98d861b6c44086f325622fb209dcdcd07aa038464b96cb159a35443ce935d1102222c3d887dd180e60e417982f705b607bc0a340e187aa1e742d982690c220bb436182dd17824a1c36d81f9110221fc44587c524721eec3ee835901c2272470a86c32a8e3554b9795a72d324a9405f829508f606a449c934281c31b0c36d888110fe1eec9438bc103e607f435a8dd91cce1f14b4a86f90f6255e416e86c30c5e0cf42a5956110e6622c17f857f03b604ec43b80e10f310d661ea86c30db6222c3ee88810f8a2f040fc879d0c5e27a4573836b06d202fca7e8ada85db0d6430840e781ce0bb21acd3ff0cde2b3469e83591b9919be1ea8d508c230f5419a96a90db622043e28c970c22146c6549161306a2aea308c51b0c2116ce1ea83350b661b6c440888b0f621f143ee86752d961a5c9438c1f0a362a9c4e4866f182d1a5e6058a9917ea3b445f9467587aa16cc36d88810f8a0cd464b851b0c2232a48b096fb0ce917e63968147010a61521b6c1b306da0dbc17485f88c232df465b45df8b0255c21b0c25506c116ce35e86c30d2e5aa21ead5c707aa0b243088603066a168c6b185210b6614942ef86710b32582c1ee45b3866a14942d945f38c0a1ad46d68f871b7e3d4c7078619164516ce19a83d50c260b242d9955d0a42177c2cc851b0be6095498494f91c6a0ca409c93fc8be7380c96697e7110216b42d7880d22be2acc42d91528bbf1814ac845b3866a0f542d985210b460cd430182c90c2227e436c85df2dc60f76338859907b9177e16485a3085227ec51445b38b66286c69545b387aa528463588810cb216bc3d88bed2f1e301a1ead69f0f2e1c9c42783d51b8a1b0c5e0962903f24b7a1eac5df113a0f542f983d5066a1ad436d88810a36219c37b86f911265e046f443d587aa1b0cb4943d5866a146c36d9837110245643d8935703f216cc55683d49127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61548454b9ba37e1ebc95f934528e6600ca444b959e123d0a090d48b04aa4fdc9f78fe5084e1aa419494f9091241fc92d8120972709549fb93ef1fca5afc24488a524b63d0a0b5c0ff2af206bc0b54b9185ea5ddc3db85bb1713204c9214b87847e5ff42834b83909a0b74bc3473da40230dc87746c593da0d644de4445a5f2026215fc6cd0d8a373a13ccacf020e361a120c5372e963ffa0dcc73d088a11cc03280b926b2027c0dc81f104820afc13c4b7b96f62e0c87c910297070fb41f790f496f743f487d83f121e12dae0d7856684e309c48414b59802e50ea576cdcb03e636da519c4fb0aa5062e27e818a89b35b9c26c8d1b2fda2fba34ec50b0aa513665e68d1b18e10ec636c83b100b508e611c8e9309b2358c16486032ce607bc6af86c3259a22043d8978f1985136634e8e9513f2136457682391d26239411c8cc31d2607bc5e08d5e8d3b08e47498d6309b22bb42918a331cd6330c11c8e9326ba22043d88b5903de4d5c6ed84d915da1a741818b9118491a767418a331cd6330c11c8e9326ba22043d88b5903de4d5c6ed84d915da3a3c34e851d1cfd1a76329935d1102217c4118533083a58bcad794ad065a1a7409c8ba906512d6611c8e9300b628ce26c944491cb14a402d44d989b2330a300c6fd2f861b7226cc2391d26056c26c801103de08e4afa8e9289b314946af8e75020e08e4b128e928727164cb6c82552922098cba08ae330aa500c30084d884732dac5768cc31abe0b7411c8a332af21ebc3dd92cb1cf108e61c98b5928b6330c9e88b6b15da08e4292851b1cea39fc25d88e484732bb45ac8c2504723a546af8cc3067a376c19683931d1239ac0398a3301fe5a34bdf8c2096ef130429e85e696b308e474a8d5f1712330c16e833d1bb61b241c98e890d6a4f448a187af16ee09545ac8e8f1cd6160c292851b0e5639d425d8e7e96ef357c5c483931d12330c8a187b90d6a4f445bb945f0df92dde11c8e951abe0cf46ed832d065204e419286ad17120e4c7448cc322861ebc95f87b90d6a4f4413184170a1a1bf473f865728e639ac2928e7496d714a47358b5987263a2432b8d5f1712330c8a187b90d6a4f4437e486f8b260c0c12a809930620834c1647978d920bf4724886e8bfb0cf495d43939cf2357c519811f07123a3411c8e950d92330c16e8393060208645c443939466357c66182dd0f7a1ec4a9c957916d639d21c4c5912c2a1b4c30f86e90b2258e4734838916b217f211cccc30726376c4fc8d5f05ba08e470e8b8914661e5cb158b7d184a60643d787bb16f62ddc7464b7b847238741c98ddb0da227e43cb962b16f660f25bec6d10c8260f45b98b7bac725a3c7344b73869e2d9c38a983d16f2588405282b306fa0a2c0bb85568f2f1b441c98ddb047238741a7871514662e243208d5f05ba27e4301861f1d1a1e5c6128b6716f22decb1082b32af20df4145817715d91e5e10c981903ea587211ccd5f13f22df461287970c06187c7468b89043208e23cbcb8916fa30945b98e751abe1ae44fc93d130321edc3dc8e7910261bf425c84d50f2e57725becb7d27ca48525bec3931bb627e45b98e751abe0b7435c86d10c06187c7468b8916f651dc57685290a3a0c0c7358e7f1d1e12ec9964b7b8d9a08644fc87b50f5e214c3dd82fd065a1c545b3865d24a63a3a5b9c36516e52de65b394b084736064161823896e7357c5198c2909d23a0c73c878916d52dc6082858f16bf1ec44068b5e8727357c4fc83930c3e3a345c48cc314661b3410c82df16e21ebc3dd8b7287272e2466182df06221b444fc8d5f14662dc43d787bb1cf21b3c965811f065a0c0440e820f04320e4caf98e8c96ef08643668b73a8860c025b8c58d1cea1f5407f8b6b8a4e2bb2383d4c10e0d2da60f7802a96cf0c0c76b4b5f85e61a84be74b5b866e4aaa5acd301016651aa43cc8791cb110a62148a7696af1f743dc87cb1da12d56101820100490c5619e8314818f031cbbf4b538baa08d45e84b4d80723ee25a2c23327892cee205902a9673393c0d78b3887930f24acd4b39ade2394a598cc3f2f6a338258ec1f30f392c067aa8da504322ef2556caad17d63cc257ec2c90d7a1b7219ac34f066a3b5a573d4b90d5a098a570c3b701310d8628d8593255e0954b6c842715c6615415c94b9157e0d8491a8e5687270e4c1ef4089910221fc411923901111d4e0889076893f0fac24f4477863e53ea006c7530fce138c23b800d2c7d2b56623927e955b2fac7a84a8f825604b400a80a300a127465128a8f13a12a960cb81992d792a3e16189de951b461c8e58231235d28961618a24943b287452a4a8996aa2dda543cbaf2dd23902514c0b32759073e0e780af26d90f1e00a83c69437574421749e9a6263e9402c49cf85564b124e4cfb32a824b124e0c219023e415a4d4c3e507c6029c83748ef986a125c63448ed89061a1a1ddc3bb0b9922a6292805a911f223c1bf489da33211dc8d04893a13a425c1f5909890f32f2c1618c6e86db1884ae2836d2f7652d2337c5970cdd213ebd99796908b3fa47f583eb163a444c58e8fef20d919be04c96ae877b19bc1bd4085802e080c1de8085013244522cbc5970402172a413d6171e851e962c997128f2f0e74a1947298de61bdc79147278ede4bec2e246978a3a33ba33ac2df0d8e1bcc09e84c11a8a) (ReplayFast.packedGroup 6 0x30e01a90dd0136464c1489255232e00348cd8125211a01ac06191a5054a46540d093cf2332467cb3590112cba110c8d1963d28c63ed2061c00d2336002c2398125211a006c06b819b0abe44640ae818a813701ec14b8293053246548c791a500d64fb201ac00d233649548cb800b021a4044ae68125211a036c006919b08e6003c1f483fd03724662005d19f234200d4005804181360102005d1a1006a01ec005409b824a42340b180c2811702e4020d5cd202100d62048035024a4234204919700620fa4006919b08da46641c38471001e157c2b784ed233a030421d849d100a104c3f587e52346092c0af83ac806b103c2368413232e00348cd919d087603041f49199234600d488c819f093e201440187eb0fea092cb3385d309f6357201ad55d001a466c8ce843b018204948468031070e11c40268065001e01ec7cf8fa101ba0574061901100820cec9d18035232646948a782ad283e0abc2d891950fc22f7c98c871d0c5e463c0e9828104c101060ae817f01ba10ec0188387009a019440288030fd61d443f287230ece5014125810b075a0b842c2814509821b2c2d69248806b00348cd843b00f60cec9d19193234a0ab4142400d801a404404d9137024a42340b1812301850036230809b226e003c0c1919d018200d4243800c806b467c1e18041233e15a4045826928aa056c01a8183233a11ac0268041013644dc0608125211a144c88c806101ba05fc28e8555086606948ca9319231e1914a9591a523260a941b34041813644dc0c1919d0182003c006d1a1030a158400681bb02b65152006d19f07861df40c7800f0082465c3c087eb2342026c89b919f024a3014250800d03a3079486e418f8082465c1f483eb24fa46620c1c4ad233d026e0c1919f024a423404d911902c20356a2380c28137017c0209197233e0494846800f28a2437406d809b2342063c0e880d505220fec8cc889d2c7e138c3ae93250fe202eca14919307da59748d143fb87f6467a0e8d19f28a2437404d91a1024a423406d8041232e003c8ce81d107874f7c8cc41d187d611ac0dcd63f09c61d743f894288083467c092908d008240440dc80c302c649bc89b41b98372467a020c04100f607448cf40c3a33e4c340614381892e08e2061d19d232e04948468029018611b48cc40c388d611241f580c28373115c256410d8302049484680db0092058c05c802900ca003c03d8f9f1f424b0423787550eae4a142af87390e9e1e04b1e810d021610e422184d3232e00ec20283c31d4e0e048d081b90e4912b623e807b081e15d425644a189c62e8a236d19f083f01ec1ff805887bf3e5c789421f94ee057e3028a7e801f003c8ce8123a88e467a007d313233e003c9869196818702f48ba8076801f01ecaf09011089200b410f8013002a00e48a783df234616c40af80c3232632f49b381230e76003ca6c40c3816e112401680c3226e0f341c190e5075a174c3f091630fce468460284e3271a43721efc07b00b2104c8cf43918ebe04da061c07b01864374097932b2119087e03d8050818753cc03d81250186467a0f2c07b018750d49869197223242340ae93912342057c1f4840f07fe467444e80c10ac2030c0c1d3132021057e03d8058824b01ec99540c38892316471440b7a33e0ffc8cc407ba33e01ec068919d016e030c8cc804d08d6031480880cd226e087c8cb8449005a060c8ca815f0826468c24f880510061fac3fa8739049604942e984fb25ed060e0669137019e464c02f81e501a2467405b829703061c7a10fc40902bf079411c4125816e028cb1e807715420f7a061c1e507fe08e203dc0d1233a468403d8561177101ee8d08125233203148088bb900be0134068919d03ca133406180d1233a11b40f280cf23260a5c1499195231e2ef440288030fd61fd439c807b23360e1c21f94050f1a107c271911909f64374190815880f703448ce80b7014a19141c89367229e077ca43821f04d20c840af807a872310e422492ff0716465a061d1a517a2017c02680d1233a11b40f280b70532030c400883f157a063c5d44125a342128442b919b0722033c8c98299052646948c792ff0c8a04920afc15f2231215e068919d08da2f2440187f50e72215c5e8c0cf2325215e068919d052e0a4c8ca918f018a40445e88857232d2f46b338e2909f613f40ad93c722312f260f280d1233a02dc24e843f2022032493b9192894312840629010977b0794068927723391286068919d234211b40f280b7014e017c54790dd0092063c41f84a09773033489b44a190021274224919728d6467a0f2c1e5233d0f7e8468bb923350796068919d014e2f240f291a307e212820f2cbc907d207945e480a7234a0f7c250d46b232d11be0b1931525810f7e1ef91a101a2467423780b7019e03140669193202244dc2248bbd0ac212821efc0d1233a11bc5e483e9016e029c051968f24fa465c8cd83df00ca10ec010801900a6033c0628129226e464c80890dd177a0a64024818126712f261f480d1233a46641f5902b232d2ef69b39297229d2ee60ad815f22320394b244ba9a2322e8ea7990dc973f4be477784d0968f165c7be862531252bae0f7980895171b4c27a4a2b8a5214942f849af935e28ac57580ff19750ef618583bc938f2a2c5a380ff138d2ce659c910e93370134032899a973b)) (q (ReplayFast.packedGroup 6 0x34654810d19ce05f41ec959b19862acc1d18cd50a52057c318873682db34ac0be8d05028a05b4a5a865d032634ac0868ce703170e74a9e416d882e34ac0c5852302bf34ac0068ca902fa34140868ce7157604f4a39882b0f9621cc64b400d82fa34140a2891102da348c2c9815f04c64c24a48865d001a34ac1c995d703275f146d392fc801b057c0a2816d1a4621bc5a782010b26098c36c93e11a3e129c64b8219001a0c1c0c7c34f16cd057e0be86b302be561c44185290755062e0a2859302fa34140868ce71a1e0494a50417fa48a016a0b6c10d0c5e0b24673817d1a0a1b84440880d2abe05b4086817f0c5e0b2437088811046062c6878ce702fa341425d8cd52aae51ec4a38d2a831718bc3ce417f8c5e1e74317817d0a42555c581810d19ce341425d86f70d66224495f894702fd05f60be8d230dea146cabd82c908e905fe57e8d2a82fb043428b8d0f0a3605f46958ce719aa31ac67b86bd2a4e14dc22392a682fb145c0a2851b00b607bc0868ce719aa1acc488817d03060fcc5f6818b283627ec11f8d1f0d7e147455d8073086e09ec34c87a11106203c36d817f09a9062e0a2851b00b600e42168911028a146c02d817d03062fb41f986d930aa33dc0c5825d24762d3c65a82d30586340c1878fa283170514488817d0a36016c10281838b26098c10082032f1a10b4012417d8a36147467b8abb02fa32a20bfc39d2f8905f6360810d19ce1be46878cd5259a4dbcbf38889088e20f45b589f282db14a42f84145828a057e67b810d19ce48dc440880d0be2537a0a2c10d19ce33dc68c92371102203416689ac824b12ec044410d8a4a149c00881ef024a04342518d18821b31742928b4f0a3e043411c93d71a3e498444086bf024a335468786b30dee33dc9549755087a219a086cc5d0a3e343c2928cd5024a1b84444883d021a5f92092c527007e3464be283b730c9048e6598d04821b14bc67b40df8432002a06ec5910b8a51ac73440d78b22565c81096f3248e5acca8f83f72525011e02383c509d65f8206ac0830515030e3ac89e8817758e4b0f8e69008e502205bd63901370fd47344093832e5bd2045c6b907a501f619c960080f72d240fb8be480ef081c03b8c6f1a320c3c03e4077811601ec2d9807717da3394ba88525188a5f044ef407780f6022c04985b3040e0b4c04d8cb50be601da04dc07b01165b2a04bc5210a460042049cf6d169d022e03d8207167e53a4183967d2f3e01f616988791a4a2f2a03dc2d316fe081c26c8077861e4572034c69b0efd0106bdd97a51d6d00d62468483082900a635f82be801f002ca8b92328017467c20f800b226e049c8cc800b226e01ec86e800f09c646848cf93e302b64c4c06a9010801f00d4092908d21ba036c006919b23320e1c238804d001644dc032808b280a01043aa87f50e722a8421084fb0c5e003c8d084fd223201a40ad816d202200a403b80bb00fa1c848c9826903a6090cc22918e80d3002c89b819307d2186c0aa400fa33200348cd838708e2437401a808b07ae01043aa87f5084218bc55084fb0eb61f4439c87670b9e002c89b807b0332024c689918f001e025c0349195013644640aa9291002a0084571409b853a0d942e7818706260d1437f867e80d3123c3888688801f002c89b819900f6344c8c78125211a036c0ad8069223250c40079195038659ba034c15b001644dc092908d00d205b48b19011232600a405d8076801f002c89b819900f6344c8c78125211a036c007939528620c448ca82b927e5024e8cc800d23360e1c23890dd006a022c1eb80410eaa1fd4210858715421d6c3e8940507d2049484680db009a019403d8f9f1f424694ad286610bb218c432f93d5229e00bc39081d901261d2488c4097801644dc0cc807b016d024e026800d23360194092908d01b60e1c017872103a6002c89b819908e21fd4210862f154213ec1f4807b012646540c68097013602de0e68571233d026e092908d005e1d3c39c800b226e003c0ad816d021640440f8807c812f0d941a283112be23daa049c3211dc10106006919b2332437401a808b280a0fa41c38471024a423406d804d001644dc032800f00f63b94b1f80df2e8605f48d09119232a4f548a7802f008210843fb872303a6075c8c794f12b664d5419094ef06ea15440ab8177051d010603d8069283e003431780408117049484680db001a466c1c38471001e01ec3f487ed0fea4a14210963f01be5d0c31791a122324654034941f008356943b4935506421c3c0f54035801a466c01a919d0082465c221808b2021010601a919d0872467c0059137080615ea01ac439001a466c0059137087e10ec8088539232d002e00580350081002e05b83e90016465c204919e801700348cd8387001600d48ce8561018211cc21d849d100a025c3f593a0806b467c2078034811759ac8cf4035a33e15d48cf8035001a466c092908d001611cc0c2806500f612ac259843908fe4664026808b0e8a1ce4b1e966b202100d603d80350126025c83c9198812f002c09284a109c607448cf4035806a024e207919e806b00d486e8125211a024c06c80dd2bca4462049c03521ba026c8c99263229e025c0499255232e002c0c2800d23360494846800f00f6030c8c782a1053e075c8ca91a52a2a4fb406b878300d2019c2af8dd70375) (q (ReplayFast.packedGroup 6 0x1924b25834c806b00d44e24751b0561cea3a7c37306e205ec9aa828a8e9358ac2e7931308e64cac05388a50a4617ec28e85272e720f9c29d91aa8e8f18943018cf71b2a3cbc10c852903f23aac32b823a869b36547978f390c1207e41a694e08e8b08648d7473ba6264fd414745b794ae10a44e986090b6d1c765a6828e8d4f12e4b9446758e3a19d43769269080a1a9c10c8dcd1b2a427c39d81110a4636bc29b91f90a3a49ea39dc51f0a325d82353d36b0d4d1ce61bc827f0649091e1f183e50046091a38ed36b0e723da493486f126d619d439c871d0c4a3e1c7998537213e47e42fd922c8e3b101438e873b03f245acb3c86752666427a39dd36b1eed1ce628f936b1e0e1c749b58f331b7e4e2c53d47379e6e370cb8b8f0a8e6b0ea474881b08e3b4dac68f4675a6d619d438e8d1e8e432c940838f0a8e3b1c7433a936b14f60414783471d8cea4dac68f867526d6149c59180ff14f51c6e005821908091c2608089f28ceb19d49b584050d7f0864353c00b0d133eccb3d83788ceb19d46c28689192d19d637686a701ee1464292851f09be149c64b86bf0d4a1aa49b58daf24d2154c35c8d95159a24b46b9853b1b4613049278dc5217219d405980a71a7a51a471397b9180d1afe9348dcc8d130414505466d83f229da330c3331a7918ce16483d71a45186e0fa8c4e8997132c2648b551151182e17b846c89ff14bc58a4461906e0a4427f8460843f087c53d4601855a273a2f9c1a7211e04bc86f94f32881179e55295fc8bb344f4870812f2125174e69e8e0f193a2b6a2dcca73136a3274502457b8af616e489a8237227516e61198231227d15ee896912b046a44ca2b7c2dd18660ce4b0182310f2d14e6add83108a6b164c32587a5114a2e52298c2dd273e55da289c051260a58ac18544d98da64bba212c425171d133636184b3a566220cbc78aeb0db512b62c0914303f21824abe44a783f20bdc2dc8b890f6d0d9e1c9818f06cd128e29987088943195c44c449f938e04040828a84874b27b41f483a5074e21a457780ff198d127632c8b16892f13b46de447f8d4a418a23bc5932ae510ee20e8290883f10742f344058876149c5a78405178a107c4e5443b93962d8c5d2843b169d0ceeb6b833a82833d1c0a0447580d62e721e4c3c924bd11ceb3b946088e32cec38d44478162111a237cc831b8111b60188d28833b067423b446993ca2ca2230c6f71119102e20589e288b71a94ba444578de61cd20a6c1c3029905e60bc8fca888f02cc99740a181460282221c1ef087f14a401544058a4610144e5443d874608e221dc2dd184e2eba21bc4172d061eba20fca9316c61e245d7440f81fe0592202cb6315262d3c5d795790f6e204cace950888074aec3508cd287f7187c5fb43f5ad6260ac02c43d78d6618021e9d67902a90f162c996d704c60c0c22d83612f190f0e6538db0875b19a470243ab8b0e4eca090c12117250e1e09e97c906310e16329955886cf14a41b0434da9ba211a06bc6710daa59fc06b4345875e566a19dc18310dd0cc68678bd8862f27444e54313a56e4d5a188d09d0dce4302187c3a50cae18540fc963122850b86a0b9142857f0fbc83d42af8be209c2150c9bd007e27b214fc83115550a763058238852f149c59442938b6a520a148ccc518910a16a5e805a84f314a4bb5427583de22a2125c3b72f8907961db81e48487122cb9241f1a4d20dccb5e41e58c4250ca0ecc61f2f99075e78493dc83a72ad45848ad72bee2be20e8c10713610736a6f9213074639e20ddcefb0b8d06e61d196c6836f09e464c419b864a0ca41758c108327196c43a418ba5f24e1cb3a416d827a2e6a0afc34d06f905165ee8b41165a07ec5ae41419c6a0c9209fc599280d048e39585a509a90436a2794d08217040407f8c888063243448786b3021a339c0be8d050dee12ec0068ca902da18bc0af8cb50316343cac388811112222c3b9880d1046219c3b1883d0fba2accc118193024605140d080310a62140423485628063050409f80310e8e1d343a887570ff2042c0cd81b5244e5b6caea8134834306dca5f8566828b05140be810d02be561c440880d15660e74be2800d196a32a4198964d05822d3a0cdc4fd070a158a091c17d0316048c6874193827a45540d9947f28e614c429a836b06de0cc413a9458831727ccae3810d19ce05f468296ed0a462aea0afc145001a057c0b6818b0326035e338867d27961b5406b4193831605b40be8d050dee0514c318197032614a453141978db245fc02d4193801a32a40be8d05157604f40a2816d0b26057c0868ce72f62105ca39882511061b820c5c15f028a05b42c9800d195205f468286d90326148c04b8abb192e08045a7813d032e0cb4336818a832f003465482e502da057c0868ce702fa341425d8ad1062e14b43e393cb0f7e3bac68f4193801a32a40be8d051a1e064c2948abb027a32ca0c9c10d028a05b42c9817d19ce1b6466a805b04022d3cac38881101a2acc1ce83a3286608e4310818b9a3e129c64b830b01bd05b61648d23001a32a40868ce702fa341425d86b302da2c0c2948abb027a61c436d8881104651cc3198895192d05b60be94151a09057e695810d19ce05b40c5815e82db34ac0b682c926ba21fc91c817d1a0a608467b415f9a5605b4164935d1102203469181450d7a) (ReplayFast.packedGroup 6 0x1aa40d587ed2626147c29181110a2e352401a840504c21294254857900a2004c00a8019247e30443cd8c1d200e08ec22c979b03a610a222cce35064d098637486a503561fb40768675151e4c4c28f85230a2e352401a84050afa0dcc1bb81c524e2557414782211b8e005c00a80192eba0f9c7dd8c110166400413084591e4204444ea853088b35d444f98429142a4d5c3da884908b2151c4ed4459a86e29da0d5c51f0a46044428b93d303564fd410380a3014e12a424b855c83a73fc40e981f91575091eba8823b08522f7412384590d011fc69fa8ff68f2719b44f94783845a02cca87423ba112042c3d689ed043208ea3bec20708e311c4844810b023e4362238c7930a6100d6290803488b3556c5f440358efa4c4c0768783034600d44f98459080a14a43f484710146067c9fa822100a201647f8801709b23fdc554822b156e046497844718f061fc4b158471090e146c2aa47f18a36154a3f4c1992de91e0e28d87828f2727540fb89ec8f0714a49e480ed006a27cc6879313151e07243c08cef0a5e1b44c1e8ab12f5a3fc23c0d0c5220a04bc8a541c98cea10141bb81c903e24f4c9388cef2bd22a3222cc78108b219d42948525022200d42908d0f262606ac14783770be25ae23c0c6750a42146c94585532626030c9fa873b051a0dc43c944598a521494290851b006a11643c0927b08e21ba23c0c49301da1e04165962a8f0304444f98d0f19de4314085878319bd00d6290803488ff04443c0424783f21a042148bdd2ab62cc201ac035048e1fa423f82068fd3091c26c80350a521df429287ed0fd219d4b3d837101da10143f393a5025a42248b9915121b20be408547e9848e136401a85290efa14943f447ed8c4a53323f4c40501da1f940fa89d5212608dc11890c7211e18943a38766848f00d4294877d0a4a101407687592d621fa43f5908902161eb44d783cf043245ec12391508fd707d44ea909304625a6c84747e983b21f943f3c68108522f743c48b368fcb17c484447e1823e042a01ac77d035600d23c0c5f1218906ae98993d30eb24a6438e8dbd0c4a1d6c37440358a3614a43be8525080a03b433a931301860a34147960f06e2033c1108ff70f2600d40d586230f0227b408589bf0f061eb43e8c6f306391e062a98781080906ae11086e90da606ac22c952c8357154c9898465035614ec8d587ad218900d67e484710dd21b4c01a4793ac564b1423886232ce11e36b07967b050d1e0e260821115e91e0684481f9155a43123bfc48b2846188c93c477d8a4a2f8a3b3c1f503f22cbca718c3e8eab1bdc4ee45f38f124e2c77c41458be644e208cc11f02320514898932b025e14c6103905f2112047c0a242e180e605aa076c40519ee1d540fc853105c21b4c374861f01da1df410390890ece296a3bec2e10ebb1b4c374862301851d5617086d30dd2187c797453185c2131e36986e90c4656ea170c4c70eaa3ccc3ae80f7098e0b8467b85311ace363c32b876983f218244c2453199ee1d7407b86cd04324dcc9b8837d065a14c23aec0ed098e296c3ae8b0b19e63cac07f81f921111d763ae8cf68477182411d475d81da4c4c2638a5b0eba1d9e07f8b0e8ebb42240a881f908e6363c10c908e898f131c31286e90d4a171c07684c70822044417093130eba296c67b8b0f1d5603fc002807318a51d769e984c70c4a1ba420880ed022236f43adc6a5151e550c94c806b06fa2ba49aa8fda85c3131c170847f8c4a11fc37442e185c21d5610380392d76550a170c7550eb60b84799475b991633cc5f2879319e11d5633a93130eaa03b428d8a5b051e0ddc9b885210a4a2c3c3ad8c8b19e6336c83a8d0e8eb703fc84481f91b1e3b7c7238f1a8eab08bcb3b967b08e63c84629475193e607e451c47498cae36da3a3c22f2d3a3ecc192410b93c2042c56281051551131e3a38a011e661b344f98219098e14c43a495bb211d1d261968a01139208bcb4e8a5d064a1d22263c74701da26c44f98e7901ee041c2638a428e930cf450a44c7a056573402c89a90bde137c05180cd098e21123a3ce791e6603b43a38749043240ac02c89a90bde029411691a68e93322c07f8ac68e8f5ac402c95bb0eb22a3c05280cd045a186e2ec908f046242222dec1f90cae0ea45c845b78b3217ac92c864882bf4e940af434d9b7e29ec7bb8f07300a07e40828b830b7903b6076834d0b6e188c79945b7869a1ba43698f3281db14a4076407b82a201ec678415183f2186a076c523069a3ccc06186750a3a57341fa80592b76015c1b98143014a029c9458015003205ec804842f02a203b43424513a05626a4902434d8a260d3406145138a460d342e785291cf233dc25585b717fa23bc10c85128b6f183c0fa8d9504325874c0c4513a35a3ecc1fa434d99ee0d34289862505c3314c6ca82e11e5d144e98986e90d4a173c28981c127a649c411080170b9208ac6ca8f2f043218248d845138dd21a94b15834d0b9e144c9959371014e0df4291930500e214a428e85272e7210bc4eb45138dd21a94b15834d19ee173c33a85230a52149c28e817b0b6e033c02788a506fa144c9aa935e8b6f1ca49fa82210b9216dc7718105218e1824797434d99ee173c33a93130e8e1ba4b1586a50a521d2479f874f0ea20ddc06792990a3a05ec11080510b8e5f4400c975d006a)))) (q (q (ReplayFast.packedGroup 6 0x1014020932b00a24fd400b822b009e03443f4823b0c3503460d5804f0a3a154a027c0ed080a06ac01d810f03920104028801704564fd4546932b0482013c28e853a809f2a3c989825e808319d407684050356043c01d81c9262600d405280a701a2013c06685fb114a08b4020831306c60fe431286e90eb617c49c390c92d72178c31a43f981da06ac01d810f151e00d420283372fc20f9c20a83a38476180cb5c811886c7029c05180a5305614747dc874f06c6062c03843138222044cb3c851d0c4a14ec91091af046a472a020c0a5045a06ac07685fb014e1014087803b03922a3c54680412e7204441f3851d0d2e068c0fc87ed15590106052822d01da06ac01d810f0bf6101454681c9151e0c4c1fc8b3b034601042544313814a08b407681ab0076043c2fd8405151a072454793131fee14ec28e825f8be21c7429841c9951e015cadd80590eb25ac4b50965b002e17ec2ec87810456068c11893932351043e189962b039206ac20280ed14162a04087834d048202942fd822d14de14dc3a28a7a821f0c4cb1580350356043c24981c913e600ec20280ed0746090412f43a3819a17ec8a68a6e848308843f8410f862658ac0e4803b13ce27cc07681ab021e090490e925501a21fc2120ca7b14de282c5268a8109721bcc29b82410ac6174441e8bbe821f1014087834d94f6182453b410f862627cc01d8035080a03b40878a73149228ec0fc83a92312482419b97e08627072401d89f301da00d420286030c4a097e1a6810f821e29da0e4c1ab006a0d9481580570eb217bcb2d8239002e144c11591a72e3e5a842f796b1262614e48289183239245240b19322821f5dac0878a4c8233343c77c8ebf097204647b18ebb14d607e4082873482333afc365810f14d236a4af782dd023e0864bf4410faee2212c42688130f7257bc8a18a0a808314ec28e85f08077149c01d93130eb200e494c84111f7100ee08c8519035600d420280410076043c53381c916b24cac9b880a5044e2a320e4c51914ce137c25b86ab0b96461c4f986b908521d440fc8a0514d226d45308a790f9a2854927925d14e9043e01d80410232146408784df0d5634442e581c90356101407686752626097c0fc87e7155a0a3c1bb878084bf422407f825f230d09c6200965a821f010408c85190356101407680e3021e2d640e4931326564dc4add80a5014e1364208822707ce0a3c3f381a2839306ac0768d0f19de441408f8aa9035e07248a5425f960e14dc27f403b880a4c4c547902b07f22cec01d822109b2104493880a5019e08b42bd828f023206ac20280ed034607b65a58429035e1a02020d62b167619d4b1581192d7a0dc407686d126921014bcb8807307a010498985192f5a07c40d5828f04be10440f68271169610a45ee81af21a509c633a962b2d7a0dc407686d126921014bcb8807307a01040d1425fa62656ec26f86ab0b963fc40f6c68103472a3486c84e322f5010612185eb008104660d585190aa656fc0d181191392089c26c9668834706ac28c928b27e9046607681ab0a324a2c2ab95bf0aa649ec0d1840504e257ec1be955d2f5a507c8ad848726264cac02c80510e761364208801703da097c08c89f3085228542dc8cfd093a269a08cc3130fce046486c43139a463fc43408d9884e306ac28c928b265606ac28c927b0dd2154c33a83710cca067caae881d057a180c9458557080a09c426f86ab0d5e172c22c931300b213641d183131fe22aea189c1f90626174a1d1cff1163d09c60d5927b16761ba20e9c77f283106ae28f8523035600d40e9812d024e068c05180b1095e15f20e9c1ab006a101407681d30da6076437483c10c06098413889af02160e9487b427181da101401a81ab03a6076436986e90c06098408881ab01da030c2984261878204444f982392ed609841d1827113fd0e8e85795131ce509c651a830f148d09864f989ed021607e46f0830f1469074e0d5965b022206ac01a840501da074c3d6826120be4c4c3ac96b1023e4224649828f0fd509863d689f3047228ec5038a4905ba0e8caaa41d3835617bc98981ab205606ac3ac85170222074c0d58035080a03b4b50805900ae5ac4061857d014a005c00c837d27b208b4416834f255a08ec4e0827121562fe20e9c1ab04725a8402c8057014600546088845137506ae01a840501da19d46a485230a3e145c0889313151e06ac3f681d32c56272430182cb1676082413089ed08fe157421487510e3a0a34855837130da519c32292c48abb1b444e08c911ada35fc855986d14360b6c613447f94e63bf46d9938b1a29098608881f913e608ec1308cd119c60ea485742618b02270464386a7191108ee08587ad04324e9a104c1110fc9074e0d587ed01da2a3c989851f0a46044428b8035080a074c296856b27b208840288019105a1f94088820913e61d440fc89ed21550826088823b03f2098485587e1041109865578cc72ab6321a11dc11113da42ac6b68af12ab63a720e9c1ab0fda03b433a8a8f2626147c29181110a2e352401a840503a60b2c2be8377051e5d4423f823b0efa09820e9c1ab0fda03b4547851f0a46044428b8d49006a101437486a503a602bc05181bf045a01442be801907fa23b43cd8649200e08ec2a3c5f109534184119908e84c327cc0fc8a790a7a29820e9c6e90d4a) (ReplayFast.packedGroup 6 0x18402f88d111622534963949683a7048c4cf802d09d2018402f89051166234cb4689208393018402f94970e1205a20d5d7cb28e5068e984825503f9048e4c18123133e00b403081c903a6243c0d188b309d622d411c84c10a5e4e04412881b25c626544568525115e13744589639061e22f20d1c1d3121e00b40ec81a309d606aa0d1c06503b2489c016805f09e2149c0d188d483b30184415877b081e00b403281e303b213ac4ac8291124107660ec8e7883c70fa40ec89590a4e23520ecc02d00ca0a4427885271195074e0e989f300ca241c14888fc83a701940309473104a203cab188c0839325a448488b70392256c49287890a4e235a0e4d5ef102a1ee42c68924835701840329473244e25620d1c16b1245048e091890e834317b474241238a3a237c28c806100be06840b481230ee9068608389628247203c959957705e61a8426b892081eb145c4a040c983e603240d481231a8e0d640d19853110206ac0d08c1901ea306a0d0c82306b22c7401f81f30d66072470f8d4309724dbc0d08dd1112a16ac2d38b171959068628e81a11c4507264118b1d007e07cc32b80f50392374c28e81a11c6507269b18cae835706a409180c906b207cc71280f51df106866b581ab244d048e0f980c9007e048c28e8e3a82471bdc06481f306b2388432b8d472fcd032601f85270191038636c807681930d64064861301c22e3401f8359034630d458e81a104aa147475092371102203495185ad0b623bdc1ed92371102203495185ad097221fc36086b302460b6cbb4832b199631b468741a1a46e220440683590c261acc0d088670b5a4a8c5c541a18df23792070c6130c0a1acc32b80e1034203d491b88812fde219a0d0cb9901c2195c1d494270df237da070cb1d007e068c07080f503422cd437b851d0e524f8478e41a18752195ca1340f58d8252ac16640e18cae2c7401f81a301c2340c77140e18dee311428e8ef527c23bb2064cb1d007e068c070865705762f3c0c883a903de618437b80f50192147461e40c98d1e14740648ef481eb195c15d83a901ea5be437c8b6c81eb61c46ac8ca081c32c74317835903461b84440887f1112222c3dd883d0fba07240e980f51a1e61c46438c9f034241ac0708cd081eb074c07a83590dc2220440685a31aca359ca2592a326c60b7c8e340f586b21b84440887f0f76222441e888b0fba074c0ec87c50f625e3c8a181ef01e907663d88b1d0c5e0d640d18c2f17f230345f086c320d60684a09914310f9074e0e483590dc2222c3ee88810f62068c0e98bf917c2450c59941d386b22c7401f85a30db214749f0846f028e21ac57d414786b22c7401f844f01930954b2f872d028e313415e80c901060bac3978293065a38c20e4c3590dc22204406803f0a3a07246bb8ea519b23abc75c82dd2546471c62b41c986b21b84440888b0fba068c43f92390392074c77481d91a1e321cbfb8cc883b300fc28e86e111161f74440835903b25c3c5e082db1ace32e46b441d98de636d41ac8b1d03e61acc0f785a92cbe051c15e82db0e5e355443b9779097235920e9cb1d007e36d43e287b10c5e0d640f981d31a5a58bc8db8369017e14746ee8cef1c7a5cac7e7939683a735dc66c8de714965e3a0e4cc39185e2fe4bfb8c2a835704e420b8ae683431f141979413221a48a40d0821b06d1068e625803080db0d2c607406b80d601b405580ad0d090666076820a8233004c08c4145843236ba08ecae309860ca208dd38f051d03b601180ec82330074b6b80d081db1684076410f8416078c076c253017903a6178846c81a3082c62640bd8c9646ec327409397022a540d98bc680f31bf496787b905be0bdc5ba81f51829013e2949146808310a44f689d503ee127a01dc37901260dfa01ac19924e900b601684d90eb201040d5803b005a136436986e9006a4c4c02b80592d42005400c80a3014e013c1fa851d02f6030c0ce84d1085e40242f2945c809f00b426c80ed151e010436986e90c0600ec0ec8035080a0984238875d00590106263802d807606ac01a840501da4c4c54780412c561b444e4860304e200b407b811102264cac9b895bb26e6390c074982b2bf636f42df851d051e046494596a5151a068c790852f0ece2f9a016c0ed008258ac13882cb1676272401d810f151e4c4c01a8405009e08ec002905f2182423c85790b50a86017c08e811f023602f4224802d08d60e0c6b78213042e4c5a027c675008206ac027807906e606f428e866480f31b44989851d02f64a2c0cf80510cca50e400a92d2809f19d407680412c5609c44e486d1021e2a3c9898405307a5af40f8837125a605142ec80150462015c0d18dbd2cf1010633a81ab021e2a3c020837726e2013c28e85530a761e02027c6750082033c028801901da10140d5810f00760724120822106e24dc4af59299151e4c4c01a804f00f20ff41658547041101e633a80ed080a00d40d5803b26262a3c087804106e24a64af59371019e08840e4824100a20064027802706ee0fa406895c507ce3a049da82690be2001486096b900f1034633a80ed080a00d40d5803b26262a3c087804106e24a64af59371019e08840e4824100a20064027837707465d92027c52d03a612c4a72824704764324134800520be430485790b5214e0a947e2404181da06ac01d810f151e)) (q (ReplayFast.packedGroup 6 0x194a4081b30eea1de495987db2f1e0dbc1b581ef057a0cb4b5e828f0a1614249ad911082d306940ce806100be074c3db877902e605a20e9c1732aed06ae0d2819d004206ac28b89888357017c0b588c4834b145c4938519033a048c48b89212902041c3ba880f29be248a0cec51902460004467802111c2145c46c899f0da2234c5b888aa82e7145c68780ff117103d6a40877b108249b4b5e40218246250c07a80210de60184031815929021dc43bd93450632146c4a9817312720cec4c741738d6a5df20acc00111bd03d609180f500421bcc0ac851b0676145c4a8897f0cae1ad4032805f10f61ff422983a90a323be20acc9390666243c00088df24462302010c0f30a36266401085171305008600086f302b2237c032806329021ddc3bd886300410566329895281e7048c4a14001933e048c291851d12ee14a4000806100ca1bdc29381730d720564479891f01e624820b9c6f700c201944788903120a196c0d54159800214a429386f702b223d44a5865b011623a20acc6b90a521bdc030806528e6209441492b3112e23ecc0c865b11cd03ce32d97268197041477c40218c7a1a2c37e400180ca017c03180010a3a074c0d28021203a3fb406596bd2f2e4904779819d003e03cc3218266819705cc00080211fda017c0328063203a074c065903b1d863eda065c0650042017c00080cb209e14740e981a503e2412a065c00100be019401081d31fda46e481d81730a3a05647ec81a5209609a406584e320824124a35903f03c60764b1c8aac83c7017c0328063138a40720ecc05f00ca018c80e8007012a173c2fa85eb2026413417c85b1044a402c9a595210f5240a411a82c7200600e4066943c82e714740e9800100423fb40d2806500be018c80e80b301621f0400f826727e2017c03280b31fda05647ec904b2e7640ec0b9848d042641020b9c06500be412c0f8904e804306940e9851d0002017c01080b3016261b4244848506be07f40fb815903b253ecb3186470d621b4c0ff8995045e08240f14021834a074c28e800102e63f1c0fe80210da214a4b5e819d143500867e3805f00c646e480c82292b5a4dd4010422980c6017c7e381591fa2408c92c901b0427138c06540218f82008471741fd80023f1c0d281d32f2e07f49be828a83fb017c0008063204a0694bcb902303a614740f8901883ef0694bcb81d30a3a0004030805f1fe63fd40f88fe682e7074c28e93990a520694bcb81d30a3a000492c842f004207dc0ac8ef303fe07f40b989408413032c02f81f1208a138c7ee41ff80be40f481c8fd509c625ac4b7853312d107de0d2979703a61474000806100be3fcc7fa81f106b63f9a0f8c70101962624297897c834b074c28e800100c2017c03181f1033e06947f68fe327324b142a941f18a3a074c000866324f63fb43e094fb0a22007c358855500be0194031901d0166123c245859d03fe26520e9c5290a3a00040e981f10da261b4c3c8a1b04aa082418f8fc683e3074c0f8851d0002017c03181f70426050c1149023047610cc6ab93028477000402f800500c611f4aed901f1ff615842938ef9117204146874229864209540bd95db0865084e000851d03a607dc92c805f03e2001410484330a4e1224aed821302f608a4191854b0da6265411781e314ce39b40828cee8453017c031902520461c0480c42098e5a0c0c9fb95c916b507de030805f00c62ecc54182551fc5074e000805f0a3a0194031901d1fda0c8412a8149207619940e995db2006149c10981f70d3a412a0fbc06100ca017c0318701209e120c823856112a225c40fb898083a7000402f80651fda018c80e83212076052412a851d03a507c628e800100ca017c03181f1203a3fb41908255029240ec104866503a7017c0328063203a4eac2ac904f03a6412a104c0a7265507fea2b8229202507c628e800103fe61b428e81f1134507fe219872d01da0c0ca3241739a6a2622065c93f12de0ccc49940018a3a000404380cb0a4e018403181ff02e6253c49a8249121105ce03080650dee05cca3941ff80c2018c4a58931049224120b9c6b5105205ccc00890282e720ac3e588290d6a5a54c00892e819700040308065019624dc4b9890b2d2a1f24293882928e62572065c001041205cc0438527168e07fc06582832315032e5a381ff0b260184031941b20d2032c92c85c5223a448c88f8625042f0fac11c41ff8da20184032806330f20ac48904001841205cc03f8083010e09a404880070002025402e806100ca018c10d851d30f244841418281042e445cb0f91250b4608bc88d823103fe1e147f0421780ba05cc104851d010601fc10d808700c201940319007042e25cc346898a842f0174041807f0436021c2938216843752e412a82eb06520d5c14942178d6a01840328063200e61e47cc88912d824afc4af947312e9084eb45806100ca25f44ab89670d6e51cc95f88910ca6195c4ce83031325082628e806100ca260c4a189a312ee52b42998829114e5a6449541fd80c201940318943134624e44bb928d063107de329868c83e3250c03089771256341c4b641e3a02a414c2ed904283b35c8cb9e87c083a71c044d141cda2c223f2091c1230a46048c4cf81d3121e00b4276852103b2145c0e688ab2eae22da0e6c06100be0414a5381cd11ae20543bd949683b3) (q (ReplayFast.packedGroup 6 0x62028021134600040b4805d110224ac0ec9261132a166400388a30fae5cbc1a3865d292223ea010c1d902d2000402e888124c2265400393e1001a23ec010892a800f24e4487806302d224ac91487c7256600043e1805d11021b0c36d87bd282608d40488007012a017cbb697910f0d017e031800102d224ac91487c7099a017444086c30db61f0c3de9413046a23aa02ec1d900ba07bc07a805f2cbe21bc0b3812300021b640308011033a1b6c03293e10a4e5cd2032c169057a05cc32e8527124201f44b3406183b205a41b281db00e9017e3e2816900c2017c0e688fe80bf01740f7816702461f1400096951262245436186db301206a40d2405d81e601940ec80f50f6207dc02e88fd03a6147c104405d8f6201940fb805d03b203d409180010d865e3c36d860300be00fc485859306763e34955405f904607c202ec05f01e603d43d881d902d20d94000805d06c200fc0d5405f81e6076407a825502d20d9400086d900be018c043830d202d03ce3e287b102d2018411491612d2a23f2032c0650a2e1dcc0b489830a3a3bfa032c06500c2208ca3984d30f6203ccbc7892482cf134c07a81d902d20d940e4851b03c601d40b341c980ca018441194730ff6000400881ff039208920f1c4d301ea07640ed81e281eb048c00080f5048208ec0fe821330121b82120c00103de0904c0481230dc109060fe80f581ea090447d890f03f6263a120c0f50f3e017c031823b04f619644c740f58f3e07640008593050a07bc07a423b8f6223c4bc788f2845323fcbc789148413000406481aa81eb05a402f806301ea23ea0f8c06100ca14744838e451211048e48787c52d2a24e409188230f621e7c0308065041208ec11481ef05e21a8428c824103e2141c4a7424180c2019428388f6845308ec0008229024508ee2928122841305a4091888b0fba1ec40ec805d04aa082421385f903b2146c0e9825503de0bc416d94b9157e14a41e94209824614640008123041207bc114c527002108260ec87b10246074c441882305e25e3c350820912a600043598657270a2492104c06100ca141c4b941d390de07bc17882db0a4a05ae19d878a82471f140ec805d02d6048c114894b03a624c4104836712b90826114816b0412252a114c16b10461dcc030806500be51cc114851b01e6525c29488d684530194030882328e61dcc02f894f1206525c28e88d0844b14744a7420986b200020f1c51b02cd048e0fe812303de08240f1821383de1e7c0b4805f00c603d607a827684131e7c0b4805f00c623d413b82c311d107f63cf816900be263c0fe88f52b5223a20fec98f0f3e05a402f806303c63ef4ad488e283c723c40328061104651cc47b877300be0822091c8230ee60184032805f02461e7c0b4805f00c6078c4828ecd11d1078e0328061104651cc000805b0a3625da0b5c0010872078c0fe816b0426016c4c7421380ca018441194730f3e1dcc02f81ef03e223dc4788209a92e1474463416b80ca018441181fd28e610e40ff81ef02d507fe000805b002214744b9416b88721f143d8877303b207fcbc7969502d624a4181891483ff208c3e281d902d20174031890b11fa03cc914818311fd07f621c87b10002257402d81ef03ef2414bc7892083e3017c03197d883c7220c3fd80010cae07240f180c882e707640b4836504aa4fdc28e817283c700043598517270a256a0ecc00102d20d943ce4169800205a4918892a833b000436186c1124505a64a181690339074eb4a89048393019402f8657298506ae494978f121506964859695126d059e41187c500c2019407981a52d2a059a0d2c8230f8a24c4b4a80f2833b00040f9898e82d322043d8877302d105ae030805f1196525c4904169921e24ac000806100be5e3c0f7805b0a52149446f949712c5059ea39893481e7018403280f282b309541b38534824723c447a949728e6231c28e88f681e72414a3989088003048c4a180f3000223ea079c0f3121e07d420240f3921e03cc07ac2c3080903ce0ac805f00c609dc3d092b305ee03fc460402185ba017c03182c303ea108a000c00100ca00840b480f501e6235c46c88c911aa1ae429792270982209441592b30f965a54466852511962344bc7924f03de497446d40f382d20084091805f02ce03cc4b8892502d622da079c123128603cc0b4899f13060184032948103661dc43bc92bf0fb627f4282416780c2019402f89091202343c48381b30982059a0b4c51f01eb018403280f50eea1dc495992bf034a008400088d71212256c0839577124903d600088df0392258a079c0f3000223840918945004225f4030806500be25bc2608167035a2312079c169130603cc0ce815901ea06ac0e9851f12b1074e07a806100ca017ca39882b0ef6525c48741ab80c20194260805f00c60e1c4fb8d4502ce0cb432e81ad27ee28520cec02112ee0674432882900c20194a39851f12c50696a398962833b1cc44cc899f0246019403196e5132a1b4c30f8e3e82e74d4cbd7416982b2048c010806100ca017c0b4897d128a06cc0b384c112dd05a6030806501e652043b892bf295a03d64bb8021804205a44898169133e0004091851711922404687948103661de43ed949301e905a6091806100be06740d281690a3224f4a4b81071ca105a60ce8169133e06ac0d2812300c2) (ReplayFast.packedGroup 6 0x57dc7258e01069e50e45be949f02bd01a668280691eae0734275962b0c0618e45dd41cd80d23d5c3288a091de2341442a8a6480d334140e68f530b020724275962b0c062eec0fc80690942149475a40698df601a20e6c62307b9072678f8da31de234149c58a64836f1ffc16641abae1657ea0d4c65505be09120c8d5f714fd05ce0b99266828f06440a341a38a3e3bc20c8c1f31e9e068c0c841a5af023bc20a3c1470346380468281a50a7e016c0f793570f72222c91b8f1e834b2c5c0f7805b1e9e5be42024147828e068e2948d0516265e042928ef0828f051c070805b03de317c75a865b1dee34120c8c05b03de3414b038da2828f068c0a380c91e9d051e0d195c70f3a0b8c7a98d051e9e392c29f86050322051a0d1c05b040207bc3ce83c52f8a34145e08da282431aa491d8d610daa0d3c34187191e5a562202ec34f00ba4f84090419da6ae2f04699417da716366a0b9c211021605a4582938b136505a65228d7b15ee17cc76d41679392037a0a2ce11085d030e0828b5e80df3cec037826f22b902e6ab79313051e0b440288037028a048c05c94470186427c8fd94e901fe04141ef85250a4e00ac59440c3824629fc01585290a4a441a05cd313051e0b440288037002e08840a280c3080a0fa409182690172059c53f8a2b005502e68519077210e425c002909d2dc608cc2d89449017211242e7800b21ca1d0484c88092a0e4e8c8524167a6260a3c1688221028a101409181670a4a14a43624167824600ac0b3916f2e32335c0fc8ec682cf048c01594e901fe041414b8f12828b0b4494c82210b99048e375959f0d4a048c0a2837f2cf60b440058a8f253201442e38037080a08cc1a6912f21aa04bc8434145a626048c016959f242a09a4066926f032a1a249e9937300b2511c1f484eb24d60ffc0b382cf02d2002c3f492890d0e003c0a287ad210e42645a2909682d30dd4005955d037a14749ed85530a76119cb7091d122da47748f382330445059e066873a828b1cf48f0903723ee3d9c8f54123800200b4091926f23be03340ca90ed0092567c134868927a64dcc9898059288e002c8b790a32a3640d41ff91f503aa036c8f4944907064ea2091c19521da09a41b2837f228a0b440c0931300a240d40138037214604bcb23410d86a60b4408c915b0b6a192c32686a52e8d03d62e389b90c55034e6db8c6f141a581a04ad8612fd62f041f940918da201f6185806480f30eb4687406580ca018436a868900160dec1bc86d10d761aa428d85190a3a01f403c8dcb005607bc39c92cd11021ec4236808d87a203a203cc6d11dba034c35d86a50d520b54bf5900d054e0c946848def193206dc03c407d8da2146c28b80d3034e1b5435286a900fa0b5480682a7055a603c19287190a5a101410c8f851c1a3c947b4407d8a3a146436886d50d4a1aa404686030b8e07bc39c809100fa581cc31409184323e14b48986307a23c1c8798f32811b146c36886d5080a08647c2802b03de2f0436a86d102fa3e1203ecb5117622a545d3810701e5019603286d50d120dec36886272dc6049c8e9406580c2147403086d100ca36e45b28c991b2e07e428c80f480cb1b540f98b5d1b663244565860d063614646bf406180c21b541bd81270d1215dc8b881c30aee147c088810b213d018636a868900c236bc38d8f6880c707bc0cb40618daa1a24030837b0daa1b44005806303e6069c09380650da21b54352807d0c564f4c03a407da7a6171a032d6e30c4e474c6ce94711b1d018e7c28b01078614bc03140618daa1a2400586d101222c0404a8b6516a201845d38e47139901863688091012a2d445b2837b06f21b543448061167a1aec0d3806500fa002c580810d2f222f3426080d30a4a149c5cb808d152a40cc410813d24e61c2c243813916ea52d44cb410d8da22d445b284c10dee1a943d795710b0e40345ea40958daa1b44344800b01220dec0d380610d76019403e8219193230240fa80f5012a081c8b692730e160d548b340f59932361c61180f3a9b60bda04ac6d101220dec1bc86d50d12018460486bb034e01940058b010982034c2928d750a4e2b3c046807320662084939870b090e04e409e94b5132e34fa048c37b034e1b5434480610d761b440328e6f06f6069c36a868900c21aec368806500fa10140a2800a80fb1b4436a8f850122025403e8bc328e22eda04acd0f28e23402048cdab28e2367a03ec6d50da23e147b494712bc6316a032c68900ca3e145d68c5119e6578c6c840658016018c03297db1755019610c97db1b19018e6cb80df1761018636a806503e601f403180611e55018e36a8f3300161b4436a86bb0d4a1aa403186030c561b6c03a888103de1ce43d88091191608645a44091a6ae34c406f8b6e80fb01940d386d500fa39bc6cd8bb501be3d1203ec06503e6069c36a947100fa01847b1407d834e0194a388d0f0da21b5435d86a50d5201f40318f6880fb180c315807503de1ce41d64075adbe016a032c6d10daa1a947c2806100c618ac9e98a4080c7002c36a86a50b8a01941aa800f0e16018a032d27327f6018e8ff85d723cd018636886d52dc6189c03091ff06aa49ca030c6d10daa5b8c31391ff0e16003a02fd83d1e5a50e202ec34f066a0954b4493f700fe0ca40cf85b4804309542cc810d034638c2003d7c530c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1c34294864902321e6c994847d2506006403f8fb92175004e0408529010200740218045069e111c18f86d901da004c151401d80860554040831f00f204840c3844706a2007405a81772175061e24095f8824301e4068c6d92c1101e60218155063e01e41a78481024101e60aa82c90d760344021849303e60c7c5b486db10fe205c44087b100f24a9c6a69357192233fc6788c4913e505de1a88447263638ac8ad40d18a520202021c1550086011416481f3063e1b64370887f102e3d945768a771e9e3124797408786ee0192022c081063e011400e837d0a524a0c33b859f0e2a116c38c40458db20c2c040837906ea10fa021c26902aa020436c8365069e010c0e0951d06e60114abf852722b616d4233812709e605dc0b791c521d244a48fe933b0092061c14c81f0808b02040aa804305920dcc1a781f3063e1b8444080d1008a1b6409384f30a52401c9b18c9119e2356c4f940438102010c0418087003a06ac18f82a1043e046a150c0810a4e07cc00e81ab0086021c041831f00560cdc105843506aa594c96682a111010d563868ad4854307bc80382c90102149c0f98155069e0c7cb298ad500f21c3c018849126c60f346fe8e071bc635348078df4823703b41af40459a6e32946fe8ded14221b0c36f4043810200740d5834f06a207cc18f85290a4e0a840bd835502360dc4015833703de010c022810f059210d48168d6d1782333a08dc28b051e046c98d804306bf167c0124355810214a410f42a181020c7c1a785291de6087eb3c802a83574a0c36c949882ab148c04040d18a4e02060d581f302aa034418f86ff01020fa4034851f0a421b64150836f0c064fe47808d0b13ea3f0a0d5c155063e17dc0f9831f01a21bfc04083e900d23ff40d5852506bd06ae0f98ffd0db206acb9a821f2d863f0c6588f64835707cc36c82a10db622043d8880d2ea6557c670415583e60b240aa94c90735055618f86ff01020fa4a0a806881a30344078c1f301a503461a78ed705920c7c06886d51f060d8ca1c81ab033e07cc1948919002214941cd40d1869e3b5c18f83a30a4a0d3c76b82c9063e1bfc04083e900d21b641c386bb03e61b6c440880d1e020a84aaf4081863e1b644fc96a301020344078834f1dae0e1c354929b07521494290812109de02c4240835502aa0f1c90243a981e20c7c04080d1069e3b5c1d1c3870d524a6c91d8011123206ac1e943878a8251d2078c3870a4a07cc04086d901e20e6e58f803106363c021bac37506ee5534032902e870f020436c80f1063e07cc1b7c01103de5d8c1ac986081a307cc4fc86d915da31bc01882dd1e5e4b9c202401d803a004e00980d086c71fbc33e834f1f06616c050982e85fb4a0c1688362810319f4b51831f03e60dbc196834f06a65d8c1c382ed05920bf4c30867b1322401c05a928329f20204b6642fdab7a07cc18f97630daa1b64164986115ca11b436182dd259a21fc3dd82fd041e166a1c3c31f03e60dbc1a797632d465e0c1c3436f8daa1c5433886d9006258241b743878592318cc30436f85921b8444087b1063e07cc4f886d92ea66184a6482a086c7153c83f435f802207bc35992cd06b2220477b953319490d6e0e0949886b321acb0383578e9235b2069c03101a62f2a1a4ca130db26184c47846d2f020d22046c08d00610d2664186db11021ec41ab834915b2195454d43579a46195454b434985be0d24c13865515210d263a18a9f153a27ac551434794261b640d481ef2c260e74c30988f08da48ac0fa97812c222a7a0d4ca1303510cd636c988f08da0cd4a178655164d0ceec3196912d8e563a19ac6d9311e607423641a983520c8e36c846d2c0e60320d4cdef0d661a4435d86c10d8661c43198d3103522ff218fc51d063d0c8636c94fe863f146428b86d909e6146408886d9063e0c2c84f431f8a3217c2189d7e72e9e0fca049c31301250c6620595cd0cdd0c4e7c283c30432354c0d98ace861f0b24c30430d8b265e3412a941b15d2533a112d72f2d3211ec19c82dd0fba1ee4399836906d65e3c95280bf030a089217cd81929da4de2163c7210e6d09de2c9827685771b3c08f87bb102e4b2c64784e6855b086436582dd2f1e1ed43d788530f761382153d2632faa173214bc4c907350a060dd938684f702f4c07427784aa4c2413183670a2a286a137d3572b61099e3ac902b0b95098610196d900b5097e103801084a70f5c347869b0f4d09262c986b12c86111426840018002502a123c001123909160008348813b000404e4241800257fa11dc0010f1d08a60009316844b0004b1642238002574a109c0010e3d0826000872483ff00043a6409f8002027a0fec0010e9507de000872283e300043d541b1875207e432b85bd0d3e1a842dd96970361078e9a292bf027a2e1ca4441dbacee1e320ecc1072aca0bd20e6c4390a55006e00d962282bf3d7c6828a651b460b740af81cd005a13a478f8ef1023e0414a9c920c839b368c5328d05185213a478f938b1de1057e6d18f5f14ca34143688f49039a392c5b8858f1de21ec4abc815e839b3d246d18a651a0a01a41f4802d1e3e13c43c4815e834713a4016415f8a4e2c4a0a3c02d185101a67af81471eba08e403481a300d2341424b8f4f177607e4532861d1e3d01a63688d051e9201a47a78dbd082229947788f1f16e2) (ReplayFast.packedGroup 6 0x1b5435d86a900b607bc043805b03de05acbba96072d2219a45604087ac0e5fac77b407980f2018e009879c80871b44789808700c6016c0f780130f3a024401986d10a2e1a9402180a080c7004c04386d10f3a1b5435280c700c60282068cd85188a3d346f840c78c06418c5c240a188da2f046c24091810e1b5435d80a100261e74037819703de563c04840a18da23c4a043c0330a2e1b4436a80871f0a3a6c6748d871e0601945d34087806604ec0198d7f19c2021c5e081ef012d021e36a86d12e6900ce03c808701923c0403c808701421aec96688810f6200cc02d81ef2d0d00ce03c80330f3a028404386bb259a21fc40b88810f623be436a851b1dc63c1c6c28ef10eaa5e3c297953503de05fcc0d40a18da211b2043c0a100f2032401880870972031c02d93c11b29031e25c8f2e810f021c03c86d1019202840688f4f0a3a436a043c0790192028406886bb259a220440684d5073a5e0435280c7010e147456640d180661e7436886bb0d4a1aa437b84bb01a2016c23681ef259a22043d89357018e5da469e816b2fd5034625d86bb259a2204406882309aa3d9401886f70d765da47978ec50882489a050c07901921b44050852921b5028603c80c9014212ec36886bb0d4a11b49668881101a135c08380c70a522b32050c51b0da21a94050846d1b4635c4ac580c78f62203426a97152f1d028628d8f4e810f01e4019879d28661b5436886ff2c6e01a201ac0352bf501be35286a900dd021601a985080f31b44030846c80df522c386949080c31b4478980610da21b547c28edd0d761aa42028dcb1e7a0b7425c806f00f23e2437a858710da21dc35188610f7a204c96484d7065a5b54192851d0a5208fc7ae83851da901e63688dcb080a1b547c281dd01be01e4183406f8da23cf40c88e1280c301843688f7e80c301843688bd70da21b547c280651d361a6430481f90b023b74352806f097212b451782ad0cae3c3c32e960b1d4501be3688f3c80cb0c7437d84ac80c31b446e54035869e616c030851703860714032983d0e2a150401a406580be0d3c032406180be0d3c03080653079018602f834f00c2053438a8065810e4422030c34f2e160ef202fc02d00be15c4552806106e619940168571154a1474b7a4061a42a5984016405f805a5af41b996612429007679d806f04d6409a009c01d002600cc04b82030a460c7c02f806100ca0d3c1b1837d29460b44075811c80cb017c1648033012e07bc06b406180661b6418585230a3e04442bb910680bf00740098033012e080c28f85230a420c7c36c96d7031e01842bc8577037e0714063805f02ae0c2c088819500ca3f6c08d915a80c31b64185801d0066025c1bd837f05a203ac086405f80265b5c019801d031e164c290831f01a20bf40a2828b296a0acc02f871706fa028401a405fa37a1c442be403380660214009801d0a4a016c100806100be557407382b12a85039e1db85932866104c0734085802600cc292875900b500ce02f8013003a05d40f7803306325734153828e8067017c009801d03de016c042843901f6313403085a307d20f2403a87e3076a1aaca4d841308024bcc0f580d9149e0a1c16794b106e2002c8f291db00960e0c019824682eb004c36c8187301205d4236418780c2004c00e831f0db2581401881750c065574be282c91f960e742e0808106760344151417580be1b8444087b126ae581c69e40e789960edc35880e709bd03ee009831f2e06065a068c6770b3e4c74bce406180261b5435280612f8a03440f786bb00be0242030c013003a1a9436a80d100c20b44075831f0dfe0e7407d83e9075e0ed41db80692b6e1bdc16486e111022034b288e9681f7004c35286d501a2170c36c952f09f20c82030c6d900c2442206bc08d0dc1018600986a500c21c3432582c90dc21b5444087b101a207bc02f807c80c30c7c36c8013003a017c35286d501a2358498d955d04c2035c294910900c2046c1ad915a81af1b64185803a80c31b640ba949880bf0c7c36c834f00be0c2c03040d18db252bc02d405f802600741a7985b00ba0c7cc1e949f2872017cadf928b06fa067c3568b790652098423a80eb068a0ec200ec013003a14a406b80fb0a4a0b2406881872dbe0d1a0c3c0130b22007429480d70a4a0344164834882ef5e0469740fb803a14940f780d101ae0b2400e85290351035e068801301f6035c0cb41558636594458940fb8026164c06b801d010207bc6418090803b0074009831f00b6034407d85932f62143c708927f04ca56da07dc1550a3e004c068805b003a0c7c07d8591024103eec078c8301f5055618f80d10026016cbdb92f92b6e37fcc07830e82433bbc56a8b9f2b29034600e80d081f737fc6f7401d802603ec02d92f9003a004c07d805b0d761a9418f86d906160dfcc2895212b6e37fc090401d803a004c07d805b038a4fd2090d5b704f637ba07dc5210039024636d808d91021ec403ec6d90119007603c8013003a1b5418f81972f6e01f42f140818c06418ca97407d8e1a1b6403e4079869e0242022c3e900d21bdc04a40438c065f140dd938720d1007616486bb0db60074bf38881101a1a940098323301e07bc29485250b960e7419a401d863e2822009c081002606f41a9938306f5004e040852901f6020418f8043003a01141a880130d4a)) (q (ReplayFast.packedGroup 6 0x366d18405009a2c4c7ae804b001a0304bc097c50c2e3bc41db8238827f03fc0828af6826b09c459d82cb11250476019889a818f197409f404d809a031c7ae803f807e3d3a063c04d1eba34146d18b1301824f04c0440c1818e0692026c02d009a13a40608ab1191a27cc66e8ced0422567406ec11f102a1d9409940c19e3e2994060938b1b450306016804d09d22bdc6bd8a4504220302026c0dd009a057a06ecced1b163c645828a532af206bc07f87b7017f1d8c09b404d81ba01345588c8d13e606bcc08811f10761d8409a404d81ba00b402684f1017e299407f8b12817f013411c80bf140614dcabb87b7107a5f942928a36817f0474564811f017e55da08ec5370d8e06bc3c49811143220e419687730f62059417987d502720b6c1938d3281bb343c5888d9b14be03fc060d579023e02fe3db87630265013601683e909d613b40348173017e05a408e804d01ba2c42026c4b909ae203441c880b102e48e4363853729ae3ffc27284e70aca158c152958d009a060406081cd0425047601684eb09da02fc0b481731b162c1452995790f6e204c6b884d681bb037452f40bf87d201a405f8ab081bb04340be40bf805a13ac27689f319ba343c0868cec813700b4b1c809b071102760168b7d255e03cc339861f01b9012e025803f1cb1012e02580bf12f2027205fc09d0c061e741768c02813b00c45e081ef002202742928060813b00fc7c0804b829a1e7401f809d0096052419c81452b4e02fc31786c30db25b8c43c94d1080a263469d823505820b9408e414d867219746c141499aaa05163ec88832461048601f8b1e8097027419c879d0d861b6c438962f10fe222c3dd87dd06d20a6423d83390c5e569c0c280bf0cd61f4c41981ff0446012c17d409d828a00fc19c85cf0f3a1b0c36c96e3080a21e44c68b1f0db621c4b1795490432221c43f86671c1246dc42992390f7609540c281ad013a38dc17d885d0eae04820a2c5cf0d861b64b718f5a82430b9cb1f85e0823b1c14450879708f619ac0c2883303f9046e989828e821f3dec32f8f80821b040430c40fb8b9e1afa079c06b06060562075c06b02b103867318d0e818f09d45e040a18d865f9a04ac11122ca0e9484340879e1a348c55c8087012a5c5c5864095a8ee1edc40984d7012a12e452c40958be63ce2043cb611b2607e4079407989e200b2030c06300c2038203acbc106ae094a030c6d9002603ac0228061060e065c0ee800b03de01d439f960702ee2b0203ac0eb032e07bc018960705be593cb87406180c2097402280132dae00cc17482770db2164c07582c5041a00440f78307021a01d4043986280eb3ea404a40618db2164c01996d701d60184a0d80752ce606ec2e2839903de0e74c2a8c830d6209b425b95b7259a220440684d5018e028203ac6032dae164c02280790026043c03a80fb06c2060c29540fb83de03ac64186db11021ec40198eef01f600c2087c6d908a90186075825501da03ac64182552dae164c01986ff07d2043c0dd85c520c60e541ce82eb0d6209b425b806100d1043e2c98075021b07bc01986031dde1b8444080310f6203ee04382f10a360b6c12440ed8b261b640cb862b050103ae01980e100c619c4acb94b501d649f4b8240eb8c420bb2070c0450101034617493508107021c01840618d664b344408883101a1354c039384808b14a428e801300c2020c36c807700b607bc031803301a25c8430186ff02f2011431540d18b2650ccb3981bb03c23b0477793872dfe145433b85292bad020e031807f8606147412a807f051a0cdc01c8529021d01fe033807f0106086c0a581490525018628e806301c20184068852900b603b411381ef02f2039c04686e1259a5f14c318693073a39c2073c6d91be23604ad0846c81a301e406480632ec6039c30180d12fce03ac7fe40d180f203240098e5900f203240688881246236da068c0e70c06018403c806301a21f6444192312d5a03ae29493f881a3032406840e780c201e4064976300266184370888111161f7472c80d181a21d242948d6c81a31f14294835903de5c1c70440618db2004c03b80630b26038401980610c066024be2978303de547c72695b720c60a7468f96071b7d0186370888b0fba22043e280130db2018471c80d101410186370888b0fba22043e287b10026039c01880610339039e440880d2ca2018c1ce80990066164c09040e180c600cc33c80e701c2178c12c826481c3004c031867901c2039e059824f0a525eba03cc52300f102466228c53296e2a9a03cc521006201e4073801080f301e4040c03f2a0101e6040807900610206040801300c60b8c0cb81ef178200c2040c0630066164c30380130db20c1c17181972dae145c30180812f8a5a4418690692f5a0a0c6ea856d0f4501e6009806305c6065c0f780790f72222c6df9261080901e6b6b935705ee0bc456182db00870d9c0b540338da211b401985210085018662f8e011b463d3472540438122018403c80330d76010c0378523007e00440f795811ff1010e0488061008600cc28b86d11dba1aecba88ef7259a220440688832ea21bfc07588750dee3ac44bd806881d74b34440880d01d616c4b2b40eb83f63ec47d78c2b185a2fe42d584b90dee28b2073c1ef010d024601985230121035e5e097eb04a5024603080790086) (q (ReplayFast.packedGroup 6 0x22043d882f701fe277a029c0b3028100ae63a82c31cb9008602980c701a6014c063802f2856027c03494d104aa197401585250a3602f429094f9155a008473e8d38817b027c015851b00a6031c290852902a900ae01780690b32095401580c700a60cdc955851d027e50ac2cc83372556095413193090112544428680d081130b440a79282805700bc015818480d3027c0348517018e014c0ce8089017a382419e8db6817b031c6338f2e8113014c0c8406980a6027c0638f81018e014cb29800d005e166405e8069011214f40908d3b0db64bf4440865d1046060a090c053067a1f3c0904089818e3cba034c053018e3cbc291800d017a031c0299653013e00bc2cc84c100d234ec70280890db501a619e8068817b031c0298db680d3031c006816b155a02f406084c100d105ae063838f1b75027e017806105da1494b9693650a3216da041c6b12612098c1cb826304aa1452034c87f2472220441180c7001a2ab4280841728ba1974b068f8080c74be41d84053814200bc02981ef0b325c749eb8621068a01846da8069005e06ec0f796d730aa05ac041402f805e067c031852500b607bc04f8030805f1b64236819f005e014c0f782c904a62f0425a8d850a521fca029d25f00a500be031987d033e0b24017852900b607bc0e384b5178255ea017c2c900c6067c5a188810f6206f4c3e802f00b607bc0d581c6805f06f421c82c9005d071e16486dd04a65a9a0decd850592018c5a1888710a648442028f0d24a63c1a0dccadd2f0237ca0d6d1572e35061e0188adb030e2bfa0d5c6d90c1627bc23641a58dae38420cfc19f034a06ac28f8080835706440d280c7163e018c164935d111220f414d92ed14ed06a62218e3c834b148c0638f7b028a031c7b280c7033e14a4762947b2a05067e031819d818e3e020c8c0c71ec9062ebe283b51af1061e13a9356830b0a1c0eb828c83075234bfc417d9b66345472a82251ef105e6292825e82ef13b4016416589823ffc6a288a30272208c1848ae682030404bcc959c828f1bcc29994f511221a4c5d041358d72224204ac4bb0f2101060a38569028e4c340a384ed008201643ac80a707f602644274041828e13b411c84e902ca081c0bb86e72b7604d429180410a4202520bbc147268e1b4438b817709da13a40b28517242a38fcc1e852306e60dc4bd6805702f2005c13241798222081c11c95cd2cb621141578b7b134e2a7c08f8a9882ef15d40a3417597da041c622416582ca051a0b9c49f134905960b284ed0eb105a629083c082cb059406781650c0205a401682d682d313b402c4165851e1484291945482bf145c00641598d9e270a0a0c25b028105560258aad159636a46c78d4b036639ba0a4c83930222ca2050c75900a5027e16486e111021ec4b0381491b9212d436e4053812e239404b9809013e164c14286d908da02840308db50db622044068593050a02641ce805b3012014c57f851b02a9014ec0482dd0f62164c14280612dae016c18d8f15032e014c5d28df1304e0e4c62240a19b0a0c6c566409f812e016c04f8c6514460eea017c06330fa1b6c44388531102217c36c846d2ad60c6c5938acd16462cac46e82dd17824a1c2c3821d0cbe283c759802f01fa17741ae81d5097a12ec0fb986113361e6432a937b0c7d027e04b809f0db2584c1ce98090dc2220440692a30db211b418d8b0e813f361404b98090472018c36c805b02b21bd436186db111220f443f92391102208c3d8846d1e2a258416e82f30a423be4050809f029905666918f0d30120c6c593414d8a3600320a4c6950d7a1b0c1788c9a828b1474006413b8a320032064cea91476047c6b74097812e031e09d80c8812f025c063813f809636da063c527012e00c403080c110fe1eec44087b1018e05141348149027e35fcae78e388293030444587dd10fe1eec91c88810f62281445d963314425a64bc7988b1aaa0a541188244828b018406386bd0de6030444087b111161f740a28a052c662764510978f06d209ccbb4414580c2030444587dd10fe1eec44087b1027e38e46bf8ed32b4e04bcabb413f80c203040618880818f01846dd8a792b063c1204fc53329d614cc88095df2a16531cbf28341067e563424d8241013e1fe43b593eb295a140c31884c508410306a5097fe817f04f42f440bd9e6253ac6fa4097812e1b64998862d09ee0c8204bc523017a07cc00982390a3e145c2908097001a07bc05f86bd01822be47a58af08183025c0f7851f017a07cc36c97751afe4cc45e040bf96423c140dc8ec8817b07cc68c408d846a1012034c08d25990036006852703910116293804480a74d7444087c506ba031cab0404d8b26506c05e838b085600640c58098807f0e9c11c400d94ca2c4c682800d00d20134725970d1b4500360068f5d1626341407f95c7007e06b496680bf111100fe0268e4a801b2c4c006851f022200fc00683e92b9a015c02c96a11fe200540518c10807f013401f8b13035a392a01fc04d001a13a40888d05027e00fc37383e92d4217bcb2d9081057e41f201fc3e920ee071c9f3926f00a65964449400d809a00347a48e4b1a0a2c4c70081b301823d74bc08ef1028a07bc454803e828b0b7c3d9832f1b450306700804d1c962c4c0d9815f0e0e3c7a006c00d02be368c02686ff1c963414202853b0add) (ReplayFast.packedGroup 6 0x161c00484a5014e07cc29080ff0cfe06942ca815f032612441e680290442173430185dd10a2217c1d580bc834b12942e583f7075e12440c9815e822f002425280a703e6148429181dd0a3e164c0d2818f0b96101c1dc94690afa0a3c1bb8117213d06962a6848707a9063e05393f4801305bc31581ad001103d65aa80f482eb07cc2918521016203cca5a81a5273503ce33f89c50a6902c60ee815f0a3e00cc389871706a6055c185811120ce428427e909b091206f2004c1f30a42148c0ee80b102be147c019800901e61c5cc1e871306a6055c0fe848907324e6a079c0b103e6147c019846d02be148c0ee856d0a9e018c0c781eb28e9018e29681f0801307cc28f80331efa1484291860723221ab42c980630ad215ac00495b902ea4a6c2e0803c80c707cc291851f0066181c2c9857f02be1bdc2368edd1efa14840ee983d00c600f40f782f50f5e03dc237872a816307cc290852303ba07dc28f80f30a6a057c0fd89c50c8a02c42478157022207f685e90cb09fa41c20fdc15f28661484a5a838b2736029c11041f78a42148c0ee80ff0cfe147c0af90cd014246440c9921b083a02f20f9c521000e052c202816f03ba1da423641e383c61eba0f8c0b300d22b4c06b41eb869625240cd41dd8a4617c429181a3021d04be873812f2281075e8f984fd224d075629380b2839b4afc0e4c097244e035a0e3c5370672100a0d6c1ad080903ae27a8a8b0dd501f623e939a80eb03ac03a852f00f906f6708939a83730fbc11c41ad8c1e08e20d5c615047106a61f88238833f0fb411c419d879e08e20ccc4fb0a55065e27d8432832713ec21a415789f6055a006c42d001906462a4800c8317154400641878d8e2dda0c2c59306d9010eb6b804283071b34964417f8082179a029c0a500a501261d9829680030124000417d8d6e133a0bcc6ff2771022612a965f261228f404482ef2ef505d620a92050471018e16f82dd00c5059632e8164800f001c7bf4149800e0522049c007012505c60038a7e82df001c7c2416b800e117a0aac0072eb1053e00397a88297001c7c84141800e385a09fc00716fd049600384688243001c4de410f800e151207fc00715bd03de0038d1681e3001c4c340ed800e60ca075c0071e51039e00389a081af001c79e40d5800e33e2069c0071cc903460038ea2818f001c6ba40c1800e3ab205ec0071da902ce0038b288143001c7c4409f800e2f6a04bc0071ee102460038db0810b001c7c74081800e3b6203ec0071e8101d60038f7480d3001c7094063800e34fa030c00718a9016e0038f12809f1484026c007228d012e0829544808b0c2c0424031800e013a010c0071b95004e0038c7c8023043c7bb400780960044294805b03de004c003802100620204009802100960044294805b168622043d880448097012c00980070022008406386d92dc63e0470481a908d9012e18f800d0096018402680070042031c36c96e31c12396419996ee80c3148c008404d800e008420280c71ec63814aa48da88097031c0098f80808b07bc003807c805f08646e64013808a0042003c011008a0c7c0068021002200bc0258303000e61f437b801302fe07bc2948312800f001c0108011005e012c181974d11022034009817f00c6105c1a1941a800f03dc0268011005e034437b804b06065b5c009817f1dde14a429395ab300e001a026c04d02de0042026c01100c214a4008814b0dee13ec017801300960c0c02683950c06149cc03986080c300bc009804b02fe004418180d100c1018e02580212ca20e74be28b431102208ca398139002200bc068804b0606004c0bf803904090186990817a8097012c03080f105a5018601087470db2189c0258405040e05c2025c02f04aa004401084050db25b8c28e8b43110e1e540258a3d00c256b406a819880c307bc15e823c80971b6401096e3018e2d0c43f92391116189c0ed8405060e05f4ad18db68027025c0088021005e1b642c9830300c603b431587a50bc606ec15c8ae280230284008851f00c100460098031005e01a40108061049601d444087b103a600c4025801103de008403a88810f624d5c444883d1046018426980130a32003417b81871bee1094702407599061b6a030c04b002207bc0098031005e01a4010806101d601d40488b4311021ec49ab81ac812300bc034802100260184075804b002207bc0188081873e216c9474075805e01a4010801300c203ac025801103de039a025c02f0026164cb6b803100d20084025817f20c614940f7860306ce018428d800d0a422d0c44087b126ae38140dc81251be1012e01086d90c5600bc009847700c259cc0f784050472185c018806900422d0c44087b101d609ba009c0810026012c03080310042101406385251b66004430680748103020406380c111021ec4292801103de00c4bc78db680eb07bc03a4069806210140348207013e02440fa80c70db204444f6830b210d0246048809f82f201a6202806903ea027c03085250142092c06b409f804261f4059818b013e0e7a059c02130fa101403481f517822d0c5668dcd1102027c3d8852505ee041c6c2409f8de6101403481f500421acc04f8bc10966064cb32409f8042593cbf58ee880d300bc010840500d2065c63a8aa70a4a07bc93081750bfd01a600881ef0042101463a8aa724c2)))) (q (q (ReplayFast.packedGroup 6 0x180c2ee80af10a102060308083006a01cc004807d076e023c07f867f0a4a05bc0148081027502bebeb846c811f0614a194049809200d40398061010619fc004807d15c2229429285270a6a09fc185888e809301cc0418061001201f40478035076e165c02485932dae0efc0578413245d02be03080730106002403e803500922b842f1827f011e149c9b986e306fd0126039808300c2002401a852502de03fc024813a80eb04ec01a4049809a028401a802900ea02040248417016102060268080811f00d41db816f0b9a50cc9fa867f2c0a17ec8d58075027501f60b7862b035a1c9c04980c080c300d40398061010601f432e80ff15c20d0c2f1407d80c201cc01a808300fa19fc57092f90a4a023c9c393c3016a04ea047c03500c2020c039867f00722b8203ec061006a05bc041802900e601f428f808f15c24e242f1408f806a14940a780af006a149400c8527011d01f601a80610a4a053c03983b7010601f46ef851f182600d406a816e80fb00d4030808300e601f428f816f01064be401a8525029e035601480af82760206050819300ea28cc90c8fad240e1074040407da5f200d41db8525296a147c09d8075146601f490f920b20a6112408b803480c3020c039816f0c5606b405796730cfe03fc8c680610ede4bec2e4406182de06b43158405242e067406a81f500c102be0b781ad0c564be41f1809301d202bc0ee95bb216d03a60b781ad0c560306255816b241e02be0ce80d68127149401a408380fe00d2039c03500e601fe292803080e7021437996e308da001c01a84050942045a037c527006901b605792e080c75dcc07b405b989a4a0c53640458a5202ca01ac03508d9010ea07962100d900d606b805b02e24e2c01040338afe1712018c0310066018a018c03108da00cc0879544806300c403480bd008a024401a82d3002611b420280b30d7207d413e80732f263e7201ac2bd006a04fa018c04300d20284018846d0dea00cc07940318062043a021c04300d211b49f0816f0d7201bc37b803300fe1bf400387b90105017621e96508087057c0218069028a4f8412a81db2dc6189c02e83070016024c8a28885104d017608c805c808701a4b6b8593008500ce073814b009a053c2c98033018201a4021c04304c64f84bc682e9001a03d2060c03308da051409d80b30292016a019c0330f6e204c074805b08da558c0b8403381d2016c019814f009a052c23680c10a4602cc041816d00d1030606080e903310306236809100d20b7c06080e9809a052c0a7846d01d20554034813d03a905562c9826303a6105c28f81cd0f5d03a606b84c1009a052c2c9814f08da149c0748263086e074a074c06901ae1304026814b08da02cc0f1846d00d20b7c06b804d029603a40f78ae10a3e025c0b594108293041ca7180d6828f1e4c2024139acba0dfa090c66d22d1045e29280bc822b093414340f782be11b404a803101ee1ab40a6808901e2013409d80210242246a07bc46d0d72021437980f70142025c08a8007029a01341e597d710c6228ca94816f24be035c0b58478822b035c01886f308da028432897d7029205c207bc0310e5a0534a2a409588da00c404a40f392360082068c1ef03b1031e818912702c24272039c07305a604fc7ca827c8183016cab48170812b034c04280b300425c340b840838b26020c16c886e80c7149c02d85230a4e05140318edd0182025c37b80948183148c0a280970a5e035a04fd40d013d024629484050062053c0a286f701220084045846c804b009412e96ff0c9e02d6244939a812300c4009407f8b021ae437b889100421d5406b40318a52148c03f80310122051400386f50d6a194444b881302aa594402d40918062001c03f85830ca211b435a813b01ae1bd426080b5083a21d49268c7b0a5e024205ac0c70d9e4cd203fc0b500fe028205ac523028a02143798031000e1ad405a852901820954a5c83290d5a0cb4a4880970296197425140c1814214a405a8085012e008405e841d0062001c2c186b501821a8416d95af064e20a419688a7220102d604b80850062001c35a846d016a02842c185290142008416e80c1817a10740c380d6816b11b404281390de600c4294814b01824fdc32e80b4818300c4294814b010a04e400386b5065a051a05ac703026902c69878084809f075c8f64031828a0c0c050806308da00c4291804e80c714a405e404f883a1bd492581c8807b4afc91c8599012e035c0e484170c9227ec32e8fff0109007e04b93e129a20594042400983e6057c06080090a42148c058851f016a00f4143823f00c603cc00f8099296a0ebc9cd401f83e6057c290852303ba013c0b780a10b0e1bdc07980ff003e18ec068886329a900f605a80b1189a147c0af80c10a4614840ee9283007a5884a51801f017900f60f980b1016a057c0608593013205d42a7845d13ad007e050819701fe107485f803d002e007c08a40b58162148429180b505a2515414740b58162313406080b51c6a5fca05ac1c5037e38d405a824d033502c60ee846d03de0bdc3db88130a3e057caaf805a80c707cc28f803302be11b406085230a4207745b9806301610306060818f034903060b781170142161c027851f0a4214b42a6819101ee03fc228808101a205f406041a58a42148c0d28045016106960b781170142) (q (ReplayFast.packedGroup 6 0x538c029805d163e1014b688b2301f62b3202ec00700762bfc25c804100e600fc7df92a3010e202c1d08acd0bbe2c8a029c007008a00ec72f89ab0f5a059c0b9404b808a2c3a024c007008a01240208b1a8093001c0398041007604747028ef9020e46fc3db881309ae12e47934045800e01a402f8007007601a40e181a700e600b40228ef9149a3c546c282dd00c2397c0938ee31e0e14dc08f856521d620ec7e6806d29a61efc87190ef0bb60562022c00700d2070c01d802d09e2001c0248e5f008a001c37586a900d207043a384050246570c02982d52ade32f2022c0071cbe14a40398625080a012c25c805d020a01146b981b11b6d01765408a0b14f61f4453b404b800e101472f8d9501f63cca024c04b0cba0244294803b00e6012451f8de51d4235cc06186c9067a349a024c07307a2012c32e80910a5200ec03481c30d72023c024805d00ea3be202ec00700d2012c32e8091034e017437586bb0eda0512024ca1514160124bde9072811f001c03983d1007601a40e1812300ba3be45378075984e3c9a02ec0070c06012c32e80910de600ec03481c3034e01cc02e862500ea1014250808f1e01017601d83810ace20e40a2880d0eda01743648d84812300ec78a8a8100d2069c039810501861d7c0988073012257dc79f4091a73a3502047c073018620e47b285650a660512041c5371ed1012e003804b00d200b40e095ec80eb01cc3018279080a1bcc44c8a768097001c37586a52b3e01cc0918083045e01d4042804b0c9614a4c07404b811e28040258d30811f0b740478a5d1bf20414bfa408f8de630ec52d408580763b8a03ac0072b3e020c117820f02461bac352803b00d2070c0d380730d72021477c84bf00ea023c2d788671b121ef416e8158811f192cc47407580d2070c0478074810b020c03980852bee001c03486eb0d4a048cacf822f011e01cc50581c30d722a0420c8a6e811f192cab6408580e628540228d3c8107002c0a280072b3e01a40e180731466020c00480851c0a14cc9d7408580e600ec16f8085011614ccab48ee6811701cc01d806313ea3be2042c03b00e614bcafb8ef8810747fc90085d51f0e29ec1e88f691b7e383c2fe8f3280c3001c03481c300c102060038fdf0dd5000e00392150d0e4e6c007902d0192000a034c06926820dec1bf82ab274a4ed49ed4069800e01a4091407f8826048a03bc02d0826485203ac03b00e61ae477c861114a101ce0398cd5000e00b4a23800700ea00b403c89f300be1b449a48cf7192e047c03f81771a1e4c4c2048fd70522051203ac03b19ce001c03a807902ee020467b89f31a1e01dc3129433073a0514951880b102e312464b4077800e33dc25c807913e605dc6878d2b1a32325c29b92b9059901d603b800719ee01e40bb89f31a1e01d455d4081800e020403b8d2319ee01e44f981771a1e34ac0868abb192e353c0a24081800e348c67b807913e605dc68786d100be4d2464b811f00fe10ec0a2407f800e01e44f981771a1e00ec08885f120aa2aea03cd02b000e00b403e86e7007601e408884f103ba01fc858965b288e42a40dc90ac80ff001c016807d007601e408884f103ba001c373965b288e01fc85b81a9216501fe0cf8217218501f6003803b00f2044401684f103ba40ac84b965b288e426410b909c80f3001c01d802d0a4613c2039c52900e501de01d8ce680eb06bc0868101193501ce003803b00e605dc68789f319ee339c55d81af0202325a039c007007600b429084f080df06bc09b406b8076136cb2881450be1013e9cd804e80d3001c09c802c80c7032c6874061807601e2024ca0b067a2a0201dc007005a1374003802d009259743738527034600ea026ccbf14dd0126003802d09d6015c00b8059014a089c29380a32b7604ec00a96ab0eb2596cb5096b1288e57340d1828f0b9a10142bd81ed19fa01240d58b1e809345e48c2821722f90116367811f05ba0414a9c875f0f7a04c4a3c82fe806b072c59c87528063041406183908043001c90a8f871cba3ccc0e38dbe803f5b4400340098012398453840098a7a0022009cf331b5614dc6e1400d8cc23542004c53314a9001e0378009001a00d409d80070126053a003c46d0126035c01880070a7a0212003c4c10dee1ae409a92bf247200c492680072d020212003c417000e1974a5a80a1221602f2006c083012a0492003c06f0012020c00680950126052c009846d016601a400386b50106050437e887525662d5c04f40138012034a006c077001300d403f80350a3e0214009800900ea003404b80210f9a011400f4013801a01a2004c0350a4a002400981e5029601d4006933f02820122009c0350a4a01d400680090142013423693d7000e160c35c8141002500f60368572803f05ac04b8069010a035c18a8020801b00d4292800c802721d404280d700421304226400d807a004c004806b08da1ae4a68865d0b32098c01a809124ba021406b8097003e115c006814b2f1a2d5201ec04d01e20284009846d0d721bf444887b9257e021406b802105ba00f447c80bc807b039c031846c8027002401a8085080a11b400980210de6022cc0c80ed0f5e00f409d4049807a2242014ca3323e50026024803500e6020c030800900fa0edc0b7808f01fe02047c68035076e023c05085870a4a013407883cd0052) (ReplayFast.packedGroup 6 0x3be40d98c850c061894780840505f2287c0fc80870f660cb419796bd1be23f9462240258002001c00d8ef91e2a1b4471c81b319ce361420282f9188a00c47808025065a0cbcb5e8715103a37c42968fe522aa00b441c81ef20c900c600080071c72339c17c8c4505ba07e40d587b3145e0cb419780872d7a3f946f8401b800e010478a80011c72006c673402d800e587cb108115281d009600080071c720b741b587b30fb207bc3df961f03063c1a00dca4d2e1a3612002c0010be200d2000c07300360b74002803b000217c4012962709b62c3c06e89ba8037001c002807902ee0004202801b005a1b943738073006207bc0fc8049008e00940198db72c4e0114b39961f07a20d3c32080432cfd01260008acc8063000401d810b000a01ccb628024800b0004039803b004a011c00280450be200c425c94df101620543b287b9009251dc0378a0a809300044dd8049159900c60008073161e00c452d4005804a0014019c0010065001600386f3005a511c0128a8f262600ec000811100e60b742f88005009601342258449257a41744dd811f161d0136003807902ee0004039803b15e628fc2f98eaa8097001c01d80010be200b4a239313073a119420b94a50299011e003807902ee0004039803b16363c9c53785f31b5d0116003807902ee0004039803b15022cac6e685f31e7d00ce56680451415009601d80010be201cc57f8a4d1b0a55e43db87630266047c77140018a4614a402f840500e600ec0128a4d1416230c0008a7703f2296c25c81b7059a019453e881514f616643dc981926ae277c50a808904c652440a283370169000601280010f5e1edc40980070036282c01d8a4d005a1b9c039814500ba01ac37b84bb14f60e7401995708003001c039801b004a282c16e88bf14de00ec526805f02b600b437386b9028a017425d8a7b0d9a0004405806b073a50cc2e2804d14fa15fc20f4001800e1b34202821909761bdc03982dd005a006c37392bf0f76012cab88183060203f4084857f0b12162c0c682090b8e00043b581ef27024d5ca824025800e017c01d840500e6011c408880b102a218c95f87b900c2361408281b10faa36dc69e8025013a026c25a8dc51b7e051420e84bb2f16251c6e64061808e20543dc803b00d2018477c4069808e20543dc880b102e00ec0309553028901862c68072808f017c01d806900c201c44b08f011df23b8c03a8047092a12640a2811f0d9e01cc20281f905ba1ae4624829108c220dc40c881f083616143d887332e660c04965810301f208540c4822880eb001ca23802c808f001c01d805f00d201840388f011dc6047c039840503f200b403e8337008e01dc03a407d951e435a03bc0070076017c034806100e23c0477c8ee3023e01cc16e801b005a1b9c35c96790256440c2d28461028901d68bb90f52cf204aa038c07300d20b74202810529be16f4797406980e600ec6c2810529be3652030c05f00d205140308075060600ec0388ef91e4e018ca6f407180e600ecab18f0d08763b8a030c05d00e60b74202803b2fa63c1c10c80611dc6207c399815880d300ec039802500ea01a4622810529be314a012c007005a006c37386e500e25b5ca1985932ce605140f0838d03763bbc012407580e600ec6f8810529be37da034c40500e607d402f865b162d0186039803b2fa6554c045405f807601cc7508a3f020a017ca6f8eaa80bf01cc6b98a3f00763a8408296dc80bb001c01d80bb000e02dc016404b800e00b400d86e700e65cccbd095708093001c03982dd057501160868d948037011401d85f100be001c022803b0222017484c802d0092016c0bb804b0036138c85085fb198241dc209840927ea02e404081ed210d017e022803b0222065482c405d800e00b40248045007604441ff805a809702140228073009604140e8404b94b6001c025807d02ee01cc02e86250dd6048c35290631b2a3c9c62982e11d550176003807d005a01fc202804500760444039820702a2421a02dd02b288e016402b9097213a029c00c821707c24262024c0071cbe011401d802d022217c481594472cb6425c0248217213100c60d7803080a700fc2534049800e567c022803b00c1006e003805b0036011401d802d022217c4a23909c8037006c029804900760474039838100ba017c6228df105be1014c1387af257e053401d947d1dc5017e039803b023a0f440398053020e0bcc3db88132abe053202ec07300a600ec7508107023a3794a718eaa8037012400d805b0702017202dc077000d006e029803b023a01cc00d80a9015602b44b289551276053402d82df01a1006e003801b0da21f7c1a98069029a017c6b9837f080a4a0c07d986d0486062c6208eca80d3001c36887df065a01d4039803b023a0f44034956680eb01a4029803b023a01cc6f88ea1017e0532034c00700e6014c024803b023a1b440229159020e25947718ea10fbe05346c2832d027a14bca7b405d80d2017400386d1007601cc029810712ca1f7c1a98d8500360474022837f080a4a0c07d986d048645047838c4102ba062c0ab912680d3001c00d803b242a0114030c1110621006e0039215008200b4206883508c6318400386d10fbe0d4c01d811d0082006c223971106fd017602f800680a7001c90a80450c06012c01d811d15b61be40398aff2bee))) (q (ReplayFast.packedGroup 6 0xa41168687001e0002001c00d288e0024989930d000a001cadd803726e6019420983ff00a2044c12b97390052029405385fb01b203940a2822b0a52000a002c007000a003402e80652b9a56ec02c8057288e04ec051801500125aac6ea8525004100160028007801a01bc01985230222002c00f8011000e27cc2028a0b0eb2421c0fc8a572e2e291a003c00d0066148c088800b0022416403780eb0c06007c003801d0026006c0119097007e36da011c00d006601bc0b44013823e004c19c84051e6233ec0298ee6803b0044006800b006601bc07585230222001c84a80752bd9004600680330061002e00680330a46004408587ad00de0074005821902e50076ae6822f2c0a227c00e828913a9004600680330a460444037805a801b00d4017800d00220124016806b0c06011c10384050076025c01185b322ba00ac01285212ea10096a708843247200f402584ad004900f61619699180d00ee0068207009201ec049915c804702346db960300c1003601a802300ee00ec0428089019e023c9de800d064a1aa4021400d8016004403b800d239d00ee08d806b007200ec028400d80fa021c10c800c807700ec01c8047018a3ee201dc035005f01ac02186290d4a099a011c0350076019c008807704563eccb3b9541002e4c1c011806b005e47f48b591cf07b257340fc804700fd00be008807702f200ba01dc03508e500be04391d4802300f4008807700761014b3d800b005e3e1a01ec077002200b402180692cf6022403c83e50a464edc690851f058d004601a80771f0e01ac01e91c5009e0ad411581e7056e08bc03b840501224c1c1928055008e47f40088d2b1c2a2c6494a4055802e029402a404f845a00f6202800b043201dc6e6403b809a01c2016c02d006b01a4021402d80ee00b48fc85fb00da025402f91fd080a013c8e0803b006a00f48f7864d0c6e3e2a01dc077005a47e42fd806d00be02548fe8405009e470401d803d23de018c1ec856f0c6e3712027d1c5045e002c027925716a600e40ef91fb008e082a031d4b50c9a08bc92b80392d7500f603b85fb090e00f4154403b80ee00b48fc8081080a00245198fa70076009404d91fb029a018c039804709420182040c07714660534258402d80ee00b479980831f0d013e9ea9256805b026c8fd802d080a01dc02788a500f24fd492b404f80ee08bc0d082b703d203ba016c52d010247949db802d1f663b3a016c09b23f601dc0168077080a08bc8fe80430d521a947d9864b2cee473c192801122d607e4027402d808e00b2040c52d013647ec03b8783013a0204767840501be373204ec40107c9026e301806a812f14f40af400180023da204ac06d29a500060008a7a809f3c440274041997a1012010cb1b07022bca000c00100410036000800c800f0104003402b800200aa049c001150d02460008330811f00046ab408d800221e2045c001039d02260008a28810f0004544408580024dd2040c00126a501fe0008a2680fb000450b40798002566203bd269000d01d60008da080e7000464a40718dde001a037c4ed000d01ae378800680d31b4c003406589d6001a031c0011c5901860008e5880bf000416b405d8002072a027c001196d01363118006809700046a8404980020b4a023c625000d0116375800680871bb4003403b8002394a01ac0011ccd00ce2748006805300046428006804f0004182401b80362b12009c0011c81002600380270012004c8b480290c4a051a014d1f5080a00040099169046e08cc8e193690015004e0228007001200cc00991f523e2104c0044013800e0004004860324d600a4a799677001602348e1959926ea28a48fb8d570ab61754b9f801323e500a60038009004e27cc2028029006a00ec312804303f245a494f80390415010e0138a768077010c022803b23ea00a420294b9065608bc00582350466470c7459168807747d4aae8027080a0024356803b15d20d32022c0071cbe0022021c00100520bac00a8043064e368402840298052010e003800900674854209926880530004013815325b500268f880290012009c0194035804e00ea014c4f10013000400395bb213a009c2748029006a478c09d80092b9a05fc818914102c6149c0008a1d033a26da014c00709d2009c4f9813b00124854b688405252e0482004c027001200a201ac00709d2009ca0e9523146247ca013d1f1000e00d4021802709d6104c90a8045025e427401b81132e72044402880e5014e14a42fd804f028901160038001006a13ac0219313004e450407194f3213a05ec0638063036a0a7a01ac0270069010e003802723e213b401ad5bb00ae016484e8015014604a40974027800e0004066931326e6049cb5093d300a2088484e90e722d2005c01391d901b647c4276841307fe072c7b795fd23ea478c11381430706002c8e6973f046608ea019c007080a27cc912909d00661bb437886d30086470c01a862514ee07e48b493131699010e003800100824dd4b3d812d1aae5cfc505403b80020c5c9614033800e13b40194035800210142af8a252b9a5a8402b80592062450400a80270146058ca2681290302439a019c4f10063148c2f84023804661541288324805b067479f4025800232d200dcee3003600940008e391df231dc6c240259b0a339c000800705ba006c78a80251c72) (q (ReplayFast.packedGroup 2 0x1c42c800c80030004034804d0089000600280072626000c00092990116033c0448085009205ec9de97d08003000c006944700124c4c9868005000e000400c80390016104caf6805b0c5214a4053809901c25c7c2188105205a20ba005c001002e08ac01c804080030034003805700a2104c1ff80a5014e) (ReplayFast.packedGroup 0 0x9c5478001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36392 : (runProg 6 (evenMask 217) (s36392,get4 s36392 0) p36392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s36392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z6939,(R u1 Z4 1)⟩,⟨Z897,(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z7767 u28 28),Z897⟩,⟨(R u68 Z1854 68),(R Z5215 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R (R Z5563 u56 56) u120 120),Z2665,Z2665⟩⟩,⟨⟨Z289,Z3859,Z7080,Z289⟩,⟨Z1105,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z5313 u90 90) u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2873 u120 120),Z5685,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z453,(R Z4263 u90 90),(R Z7279 u44 44),Z453⟩,⟨(R Z1365 u28 28),Z5019,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u46 46),(R Z5392 u90 90),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3231,(R (R Z5776 u56 56) u120 120),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),Z4659,Z7555,(R u7 Z710 7)⟩,⟨Z1659,(R Z5125 u84 84),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z5468 u91 91),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3471,(R (R Z5861 u56 56) u120 120),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z6978 u44 44),(R u65 Z32 65)⟩,⟨Z940,(R Z4832 u76 76),(R Z7849 u44 44),Z940⟩,⟨Z1894,Z5247,Z1894,Z1894⟩,⟨Z2695,(R Z5599 u107 107),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R Z7134 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z4931,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u56 56),(R Z5330 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z5714 u56 56) u120 120),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4331 u91 91),Z7337,Z514⟩,⟨Z1487,Z5046,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5411 u90 90),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3319,(R Z5794 u107 107),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4724 u56 56) u120 120),(R Z7594 u28 28),(R u71 Z748 71)⟩,⟨Z1718,(R Z5152 u84 84),Z1718,Z1718⟩,⟨(R u121 Z2551 121),(R Z5484 u91 91),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,(R Z6411 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7016,(R u65 Z68 65)⟩,⟨Z1024,(R Z4858 u76 76),Z1024,Z1024⟩,⟨Z1930,Z5272,Z1930,Z1930⟩,⟨Z2757,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7163 u44 44),(R u7 Z343 7)⟩,⟨Z1187,(R Z4952 u91 91),Z1187,Z1187⟩,⟨(R u57 Z2095 57),(R Z5357 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z5736,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z618,Z4443,(R Z7448 u28 28),Z618⟩,⟨Z1572,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1572,Z1572⟩,⟨Z2423,(R Z5430 u91 91),Z2423,Z2423⟩,⟨Z3380,(R Z5816 u107 107),Z3380,Z3380⟩⟩,⟨⟨Z798,(R (R Z4751 u76 76) u84 84),(R (R Z7648 u28 28) u44 44),Z798⟩,⟨Z1759,(R Z5172 u84 84),Z1759,Z1759⟩,⟨Z2596,(R Z5501 u91 91),Z2596,Z2596⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,Z7051,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R Z4877 u76 76),Z1072,Z1072⟩,⟨(R u110 Z1959 110),Z5290,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2838,(R (R Z5647 u56 56) u120 120),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),Z4119,(R Z7244 u44 44),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R Z4982 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R Z5376 u90 90),Z2204,Z2204⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z5757 u107 107),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4577 u56 56) u120 120),Z7517,Z657⟩,⟨(R Z1604 u91 91),(R (R Z5098 u84 84) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2463,(R Z5452 u91 91),Z2463,Z2463⟩,⟨Z3434,Z5837,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4784 u76 76) u90 90) u91 91),(R Z7747 u28 28),(R u65 Z845 65)⟩,⟨(R Z1814 u67 67),(R Z5197 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2637,Z5535,Z2637,Z2637⟩,⟨Z3632,Z6919,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z6949 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z4809 u76 76) u91 91),(R Z7813 u44 44),(R Z913 u84 84)⟩,⟨(R u68 Z1859 68),(R Z5220 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2670,(R (R Z5574 u56 56) u120 120),Z2670,Z2670⟩⟩,⟨⟨Z295,Z3863,(R Z7091 u44 44),Z295⟩,⟨(R Z1125 u118 118),(R Z4908 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5317 u90 90) u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,(R (R Z5695 u56 56) u120 120),Z2877,Z2877⟩⟩,⟨⟨Z460,(R Z4283 u90 90),Z7294,Z460⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5023 u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u110 Z2323 110),(R Z5396 u90 90),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R Z3235 u64 64),Z5781,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4671,(R Z7562 u44 44),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),(R Z5472 u91 91),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,(R (R Z5869 u56 56) u120 120),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z6986,(R u1 Z40 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4838 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1905,Z5258,Z1905,Z1905⟩,⟨(R (R Z2715 u84 84) u120 120),Z5603,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3886,Z7145,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z4937 u90 90) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2074,(R (R (R Z5337 u56 56) u90 90) u120 120),Z2074,Z2074⟩,⟨(R u121 Z2957 121),(R Z5720 u107 107),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4347 u91 91),(R (R Z7358 u28 28) u44 44),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5054 u56 56) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3326,(R Z5800 u107 107),Z3326,Z3326⟩⟩,⟨⟨Z761,(R (R Z4735 u76 76) u90 90),(R Z7614 u44 44),Z761⟩,⟨Z1729,(R (R Z5157 u84 84) u107 107),Z1729,Z1729⟩,⟨Z2567,(R Z5488 u91 91),Z2567,Z2567⟩,⟨Z3547,(R Z6563 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R Z7023 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z4863 u76 76),Z1046,Z1046⟩,⟨Z1937,Z5276,Z1937,Z1937⟩,⟨(R (R Z2766 u118 118) u125 125),Z5628,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4059 u90 90),(R Z7169 u44 44),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R Z4958 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),(R (R Z5364 u90 90) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z5742,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z628,Z4507,(R Z7479 u44 44),Z628⟩,⟨Z1579,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1579,Z1579⟩,⟨Z2429,(R Z5435 u91 91),Z2429,Z2429⟩,⟨Z3386,(R (R Z5820 u56 56) u120 120),Z3386,Z3386⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4764 u76 76) u84 84),(R Z7723 u44 44),(R Z806 u76 76)⟩,⟨Z1763,(R Z5179 u84 84),Z1763,Z1763⟩,⟨(R Z2610 u122 122),(R Z5505 u91 91),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,(R Z6897 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3820,Z7060,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4883 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2847 u56 56),Z5657,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4151 u84 84),(R (R Z7253 u28 28) u44 44),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z4990,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R Z5380 u90 90),Z2280,Z2280⟩,⟨(R (R Z3118 u122 122) u128 128),Z5761,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4591 u107 107),(R Z7526 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5102 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2481 110),(R Z5456 u91 91),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3445,(R (R Z5844 u56 56) u120 120),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4791 u76 76) u90 90),(R Z7752 u28 28),(R u65 Z853 65)⟩,⟨Z1818,(R Z5201 u90 90),Z1818,Z1818⟩,⟨Z2644,Z5543,Z2644,Z2644⟩,⟨Z3644,Z6924,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z6961 u28 28),(R u1 Z18 1)⟩,⟨Z919,(R Z4820 u76 76),(R Z7828 u44 44),Z919⟩,⟨(R u68 Z1863 68),Z5229,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2680,Z5580,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z302 7),Z3873,Z7107,(R u7 Z302 7)⟩,⟨Z1129,(R Z4917 u84 84),Z1129,Z1129⟩,⟨Z2024,(R (R Z5321 u90 90) u91 91),Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z5703,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7301,(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,Z5029,Z1447,Z1447⟩,⟨Z2334,(R Z5401 u90 90),Z2334,Z2334⟩,⟨Z3257,Z5785,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4684 u56 56) u120 120),(R Z7574 u44 44),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5142 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R (R Z5476 u91 91) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,Z6029,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R Z6996 u28 28),(R u1 Z44 1)⟩,⟨Z971,(R Z4843 u76 76),Z971,Z971⟩,⟨Z1920,Z5262,Z1920,Z1920⟩,⟨Z2722,(R Z5608 u107 107),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z331 71),(R Z4007 u76 76),Z7150,(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z4944 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R Z5344 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5726,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4383,(R Z7407 u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1555,(R Z5060 u84 84),Z1555,Z1555⟩,⟨Z2403,(R (R Z5422 u91 91) u107 107),Z2403,Z2403⟩,⟨Z3337,(R Z5806 u107 107),Z3337,Z3337⟩⟩,⟨⟨Z772,(R (R Z4742 u76 76) u107 107),(R Z7628 u44 44),Z772⟩,⟨Z1744,(R (R Z5163 u84 84) u107 107),Z1744,Z1744⟩,⟨Z2576,(R Z5492 u91 91),Z2576,Z2576⟩,⟨Z3564,Z6885,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3786,(R Z7027 u44 44),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1054,(R Z4867 u76 76),Z1054,Z1054⟩,⟨(R Z1948 u46 46),(R Z5280 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2777 62),Z5634,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4079,(R Z7192 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1222,(R Z4965 u91 91),Z1222,Z1222⟩,⟨(R Z2131 u107 107),(R Z5368 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3045 121),Z5748,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z644,Z4527,(R Z7497 u44 44),Z644⟩,⟨Z1588,(R (R Z5086 u84 84) u90 90),Z1588,Z1588⟩,⟨Z2441,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2441,Z2441⟩,⟨Z3415,Z5827,Z3415,Z3415⟩⟩,⟨⟨(R Z810 u76 76),(R Z4771 u76 76),(R Z7738 u28 28),(R Z810 u76 76)⟩,⟨Z1787,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1787,Z1787⟩,⟨Z2614,Z5510,Z2614,Z2614⟩,⟨Z3611,Z6905,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z263,Z3825,Z7066,Z263⟩,⟨Z1088,(R Z4888 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5301,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,Z5667,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z430 65),(R Z4191 u90 90),Z7265,(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5006,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5384 u90 90) u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3123 u122 122) u128 128),(R (R Z5765 u56 56) u120 120),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z685 110),Z4623,(R Z7530 u28 28),(R u110 Z685 110)⟩,⟨Z1637,(R Z5109 u84 84),Z1637,Z1637⟩,⟨Z2487,(R Z5460 u91 91),Z2487,Z2487⟩,⟨Z3451,(R (R Z5850 u56 56) u120 120),Z3451,Z3451⟩⟩,⟨⟨Z869,(R (R Z4795 u76 76) u90 90),(R (R Z7759 u28 28) u44 44),Z869⟩,⟨Z1830,(R Z5207 u90 90),Z1830,Z1830⟩,⟨Z2652,(R (R Z5548 u56 56) u120 120),Z2652,Z2652⟩,⟨Z3651,(R Z6928 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z6973,(R u65 Z23 65)⟩,⟨Z926,(R Z4827 u76 76),Z7841,Z926⟩,⟨Z1874,Z5236,Z1874,Z1874⟩,⟨(R Z2687 u56 56),Z5588,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3877,(R Z7130 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4922 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2045,(R (R Z5325 u90 90) u91 91),Z2045,Z2045⟩,⟨(R u57 Z2943 57),(R Z5708 u107 107),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z493,(R Z4321 u91 91),(R Z7322 u28 28),Z493⟩,⟨(R Z1471 u30 30),Z5038,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z5789 u107 107),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4711 u56 56) u120 120),(R Z7590 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R (R Z5148 u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R (R Z5480 u91 91) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,Z6271,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,Z7002,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z992 u28 28),(R Z4853 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1924,Z5267,Z1924,Z1924⟩,⟨Z2740,(R (R Z5614 u56 56) u120 120),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),(R Z4023 u76 76),Z7158,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z4948 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5352 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5731,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4411 u56 56) u120 120),(R Z7419 u44 44),Z599⟩,⟨Z1560,(R Z5067 u84 84),Z1560,Z1560⟩,⟨Z2408,(R Z5426 u91 91),Z2408,Z2408⟩,⟨Z3373,(R (R (R Z5811 u56 56) u107 107) u120 120),Z3373,Z3373⟩⟩,⟨⟨Z779,(R Z4747 u76 76),Z7635,Z779⟩,⟨Z1754,(R Z5168 u84 84),Z1754,Z1754⟩,⟨Z2584,(R Z5497 u91 91),Z2584,Z2584⟩,⟨Z3570,Z6889,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3799,(R Z7043 u28 28),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1062,(R (R Z4872 u76 76) u107 107),Z1062,Z1062⟩,⟨(R u110 Z1952 110),Z5286,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u62 Z2790 62),(R (R Z5640 u56 56) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z387,Z4095,(R Z7211 u44 44),Z387⟩,⟨(R (R Z1234 u84 84) u120 120),Z4975,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),(R Z5372 u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3071,Z5752,Z3071,Z3071⟩⟩,⟨⟨Z651,(R Z4555 u107 107),Z7507,Z651⟩,⟨(R Z1600 u91 91),(R (R Z5092 u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2451,(R Z5447 u91 91),Z2451,Z2451⟩,⟨Z3427,Z5833,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z819 1),(R Z4778 u76 76),(R Z7743 u28 28),(R u1 Z819 1)⟩,⟨Z1792,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1792,Z1792⟩,⟨Z2630,(R (R Z5518 u56 56) u120 120),Z2630,Z2630⟩,⟨Z3616,Z6911,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z270,Z3837,Z7074,Z270⟩,⟨(R Z1098 u30 30),(R Z4893 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z5308,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2866,Z2866⟩⟩,⟨⟨Z443,(R (R Z4241 u56 56) u120 120),Z7270,Z443⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨(R Z2294 u76 76),(R (R Z5388 u90 90) u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z5771 u56 56) u120 120),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u110 Z696 110),Z4641,Z7544,(R u110 Z696 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5117 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2495 110),(R (R Z5464 u91 91) u107 107),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3456,Z5856,Z3456,Z3456⟩⟩,⟨⟨Z879,(R (R Z4799 u76 76) u91 91),(R (R Z7763 u28 28) u44 44),Z879⟩,⟨(R u68 Z1848 68),(R Z5211 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R Z5558 u107 107),Z2661,Z2661⟩,⟨Z3670,Z6933,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z6940,(R u1 Z7 1)⟩,⟨Z909,(R (R Z4805 u76 76) u91 91),(R Z7768 u28 28),Z909⟩,⟨Z1855,(R Z5216 u91 91),Z1855,Z1855⟩,⟨Z2666,Z5565,Z2666,Z2666⟩⟩,⟨⟨Z290,Z3860,Z7083,Z290⟩,⟨Z1108,(R Z4904 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R (R Z5314 u90 90) u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),(R (R Z5690 u56 56) u120 120),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z454,(R Z4271 u90 90),Z7285,Z454⟩,⟨(R Z1366 u28 28),Z5020,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2318 u46 46),(R Z5393 u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),Z5777,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4663 u56 56) u120 120),(R Z7557 u44 44),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5126 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5469 u91 91),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,(R (R Z5863 u56 56) u120 120),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z6979,(R u65 Z33 65)⟩,⟨Z942,(R Z4834 u76 76),Z7852,Z942⟩,⟨Z1897,Z5252,Z1897,Z1897⟩,⟨Z2700,Z5600,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R Z7135 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z4932,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),(R Z5332 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2948 57),Z5715,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z515,(R (R Z4335 u91 91) u107 107),Z7338,Z515⟩,⟨Z1490,(R (R Z5048 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3321,(R Z5795 u107 107),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4727 u56 56) u120 120),(R Z7595 u28 28),(R u71 Z749 71)⟩,⟨Z1723,(R Z5153 u84 84),Z1723,Z1723⟩,⟨Z2560,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2560,Z2560⟩,⟨Z3531,(R Z6495 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,Z7019,(R u65 Z69 65)⟩,⟨Z1030,(R (R Z4859 u76 76) u107 107),Z1030,Z1030⟩,⟨Z1931,Z5273,Z1931,Z1931⟩,⟨Z2758,(R Z5624 u107 107),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4040 u56 56) u76 76) u120 120),Z7165,(R u7 Z344 7)⟩,⟨Z1193,(R Z4953 u91 91),Z1193,Z1193⟩,⟨(R u57 Z2097 57),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3022 57),Z5739,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R (R Z4459 u56 56) u120 120),(R (R Z7449 u28 28) u44 44),Z620⟩,⟨Z1574,(R (R Z5074 u84 84) u90 90),Z1574,Z1574⟩,⟨Z2425,(R Z5432 u91 91),Z2425,Z2425⟩,⟨Z3382,Z5817,Z3382,Z3382⟩⟩,⟨⟨Z800,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7692 u28 28),Z800⟩,⟨Z1760,(R Z5173 u84 84),Z1760,Z1760⟩,⟨Z2602,(R Z5502 u91 91),Z2602,Z2602⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,Z7054,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R Z4879 u76 76),Z1073,Z1073⟩,⟨(R u110 Z1961 110),Z5291,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2839,Z5649,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4127 u84 84) u90 90),(R Z7250 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z4985,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z5377 u90 90),Z2207,Z2207⟩,⟨Z3106,(R (R (R Z5758 u56 56) u107 107) u120 120),Z3106,Z3106⟩⟩,⟨⟨Z663,(R (R Z4579 u56 56) u120 120),(R Z7518 u44 44),Z663⟩,⟨(R Z1605 u91 91),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5453 u91 91),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3437,Z5838,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4787 u76 76) u90 90),(R Z7749 u28 28),(R u65 Z847 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5198 u90 90),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2639,Z5536,Z2639,Z2639⟩,⟨Z3633,Z6920,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z6953,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z7816,(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1860 68),(R Z5221 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,Z5576,Z2674,Z2674⟩⟩,⟨⟨Z296,Z3864,Z7093,Z296⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4911 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2935 57),Z5696,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z461,(R Z4291 u90 90),(R Z7297 u28 28),Z461⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5024 u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u110 Z2325 110),(R Z5397 u90 90),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3254,Z5782,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z720 7),Z4679,(R Z7563 u44 44),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5138 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R (R Z5473 u91 91) u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3501,(R (R Z5870 u56 56) u120 120),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R Z6988 u44 44),(R u1 Z41 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z4839 u76 76),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1909,(R Z5259 u107 107),Z1909,Z1909⟩,⟨(R (R Z2717 u84 84) u120 120),Z5604,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3975 u76 76),Z7146,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z4939 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u120 120),(R Z5339 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7398,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5055 u56 56) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2396 110),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3327,(R Z5802 u107 107),Z3327,Z3327⟩⟩,⟨⟨Z768,(R (R Z4736 u76 76) u91 91),Z7615,Z768⟩,⟨Z1730,(R (R Z5158 u84 84) u107 107),Z1730,Z1730⟩,⟨Z2570,(R Z5489 u91 91),Z2570,Z2570⟩,⟨Z3550,Z6683,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,Z7024,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4864 u76 76),Z1049,Z1049⟩,⟨Z1943,(R Z5277 u107 107),Z1943,Z1943⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5629 u56 56) u120 120),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4063 u91 91),Z7170,(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R Z4960 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),(R Z5365 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),(R (R Z5744 u56 56) u120 120),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,Z4515,(R Z7483 u44 44),Z631⟩,⟨Z1581,(R (R Z5081 u84 84) u90 90),Z1581,Z1581⟩,⟨Z2430,(R Z5437 u91 91),Z2430,Z2430⟩,⟨Z3388,Z5821,Z3388,Z3388⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7727 u44 44),(R Z807 u76 76)⟩,⟨Z1764,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1764,Z1764⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3596,Z6898,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,Z7061,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4884 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5296,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),(R (R Z5660 u56 56) u120 120),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u84 84),(R Z7254 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z4992,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,(R Z5381 u90 90),Z2282,Z2282⟩,⟨(R (R Z3119 u122 122) u128 128),Z5762,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4595 u107 107),(R (R Z7527 u28 28) u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5104 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2482 110),(R Z5457 u91 91),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3446,Z5845,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4792 u76 76) u90 90),(R Z7753 u28 28),(R u65 Z854 65)⟩,⟨Z1819,(R Z5204 u90 90),Z1819,Z1819⟩,⟨Z2645,Z5544,Z2645,Z2645⟩,⟨Z3645,Z6925,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6965,(R u65 Z20 65)⟩,⟨Z921,(R Z4822 u76 76),Z7830,Z921⟩,⟨(R u68 Z1864 68),Z5231,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2681,(R (R Z5584 u56 56) u120 120),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z305 7),Z3874,(R Z7124 u44 44),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5322 u90 90) u91 91),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4311 u90 90),Z7302,(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5033 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2336,(R Z5402 u90 90),Z2336,Z2336⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z5786 u56 56) u120 120),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4691,(R Z7578 u28 28),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z5144 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R (R Z5477 u91 91) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3509,Z6031,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z6998 u28 28),(R u1 Z45 1)⟩,⟨Z974,(R (R (R Z4846 u56 56) u76 76) u120 120),Z974,Z974⟩,⟨Z1921,Z5264,Z1921,Z1921⟩,⟨Z2725,Z5609,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z332 71),(R Z4011 u76 76),Z7153,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z4945 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),(R Z5348 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5728,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4387 u107 107),Z7409,(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1557,(R Z5062 u84 84),Z1557,Z1557⟩,⟨Z2404,(R Z5423 u91 91),Z2404,Z2404⟩,⟨Z3339,(R (R (R Z5808 u56 56) u107 107) u120 120),Z3339,Z3339⟩⟩,⟨⟨Z774,(R Z4743 u76 76),Z7630,Z774⟩,⟨Z1746,(R (R Z5164 u84 84) u107 107),Z1746,Z1746⟩,⟨Z2579,(R Z5494 u91 91),Z2579,Z2579⟩,⟨Z3566,Z6886,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3789,Z7035,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1056,(R (R Z4868 u76 76) u107 107),Z1056,Z1056⟩,⟨(R Z1949 u46 46),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2780 62),(R (R Z5635 u56 56) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4083,(R Z7198 u44 44),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4966,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,(R Z5369 u90 90),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z5749,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,(R (R Z4543 u56 56) u120 120),Z7499,Z646⟩,⟨Z1589,(R (R Z5087 u84 84) u90 90),Z1589,Z1589⟩,⟨(R Z2448 u107 107),(R Z5441 u91 91),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3422,(R (R Z5829 u56 56) u120 120),Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z4773 u76 76),(R Z7739 u28 28),Z811⟩,⟨Z1788,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1788,Z1788⟩,⟨Z2619,Z5511,Z2619,Z2619⟩,⟨Z3613,(R Z6907 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z267,Z3830,Z7068,Z267⟩,⟨Z1089,(R Z4889 u76 76),Z1089,Z1089⟩,⟨(R u7 Z1992 7),Z5302,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z5668,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4195 u91 91),Z7266,(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5009 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5385 u90 90) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5766,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u110 Z687 110),Z4627,(R Z7535 u44 44),(R u110 Z687 110)⟩,⟨Z1638,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1638,Z1638⟩,⟨Z2489,(R (R (R Z5461 u56 56) u91 91) u120 120),Z2489,Z2489⟩,⟨Z3452,(R (R Z5851 u56 56) u120 120),Z3452,Z3452⟩⟩,⟨⟨Z873,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R Z7760 u28 28),Z873⟩,⟨(R Z1839 u44 44),(R Z5208 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2657,Z5550,Z2657,Z2657⟩,⟨Z3656,Z6929,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z6975,(R u65 Z28 65)⟩,⟨Z932,(R Z4828 u76 76),Z7842,Z932⟩,⟨Z1876,Z5237,Z1876,Z1876⟩,⟨(R Z2689 u56 56),Z5592,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3878,(R Z7131 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z4923,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,(R (R Z5326 u90 90) u91 91),Z2048,Z2048⟩,⟨(R u57 Z2944 57),Z5710,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z497,(R Z4323 u91 91),Z7326,Z497⟩,⟨(R Z1472 u30 30),(R (R Z5039 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5406 u90 90),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨(R Z3263 u125 125),(R Z5790 u107 107),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4712 u56 56) u120 120),(R Z7591 u28 28),(R u71 Z742 71)⟩,⟨Z1706,(R Z5149 u84 84),Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z5481 u91 91),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z6311 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,Z7003,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4854 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1925,(R Z5268 u107 107),Z1925,Z1925⟩,⟨Z2741,(R Z5617 u107 107),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),(R Z4025 u76 76),(R Z7159 u44 44),(R u7 Z337 7)⟩,⟨Z1177,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5353 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z5733,Z3018,Z3018⟩⟩,⟨⟨Z602,(R (R Z4412 u56 56) u120 120),Z7421,Z602⟩,⟨Z1563,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1563,Z1563⟩,⟨Z2411,(R Z5427 u91 91),Z2411,Z2411⟩,⟨Z3375,(R Z5813 u107 107),Z3375,Z3375⟩⟩,⟨⟨Z780,(R (R (R Z4748 u56 56) u76 76) u120 120),Z7638,Z780⟩,⟨Z1755,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1755,Z1755⟩,⟨Z2585,(R Z5498 u91 91),Z2585,Z2585⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3800,Z7046,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1064,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1064,Z1064⟩,⟨Z1954,Z5287,Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z5642,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4107,Z7213,(R u1 Z389 1)⟩,⟨Z1235,(R (R Z4976 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5373 u90 90) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z5753 u107 107),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z652,Z4559,(R Z7508 u44 44),Z652⟩,⟨(R Z1601 u91 91),(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2452 u107 107),(R Z5448 u91 91),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3428,Z5834,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),(R Z4779 u76 76),(R (R Z7744 u28 28) u44 44),(R u1 Z823 1)⟩,⟨Z1794,(R Z5192 u84 84),Z1794,Z1794⟩,⟨Z2632,(R (R Z5529 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3618,Z6912,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z271,Z3840,Z7075,Z271⟩,⟨(R Z1101 u30 30),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z5309,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,Z5681,Z2868,Z2868⟩⟩,⟨⟨Z446,(R (R Z4243 u56 56) u120 120),Z7273,Z446⟩,⟨(R Z1362 u28 28),Z5016,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R (R Z5389 u90 90) u107 107),Z2295,Z2295⟩,⟨(R u62 Z3181 62),Z5772,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4643,(R Z7548 u44 44),(R Z699 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5121 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2498,(R Z5465 u91 91),Z2498,Z2498⟩,⟨Z3458,(R (R Z5857 u56 56) u120 120),Z3458,Z3458⟩⟩,⟨⟨Z882,(R (R Z4800 u76 76) u91 91),(R (R Z7764 u28 28) u44 44),Z882⟩,⟨Z1849,(R Z5212 u91 91),Z1849,Z1849⟩,⟨Z2662,Z5559,Z2662,Z2662⟩,⟨Z3672,Z6934,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z6941,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4807 u76 76) u91 91),(R Z7799 u44 44),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1857 68),(R Z5218 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,(R (R Z5569 u56 56) u120 120),Z2668,Z2668⟩⟩,⟨⟨Z292,Z3861,Z7084,Z292⟩,⟨Z1114,(R (R Z4905 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R Z5315 u90 90) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2875 u120 120),Z5691,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z456,(R Z4275 u90 90),(R Z7287 u44 44),Z456⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5021 u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2319 u46 46),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3233 u64 64),Z5778,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4665,Z7559,(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5128 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3491,(R (R Z5866 u56 56) u120 120),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3737,Z6981,(R (R u65 Z34 65) u67 67)⟩,⟨Z943,(R (R (R Z4835 u56 56) u76 76) u120 120),Z943,Z943⟩,⟨Z1900,(R (R Z5255 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2706,Z5601,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R Z7136 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z4933,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R Z5334 u90 90),Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z5716,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R Z4339 u91 91),Z7347,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),Z5050,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5413 u90 90),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3323,(R Z5796 u107 107),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4733 u76 76) u84 84),(R Z7596 u28 28),(R u71 Z751 71)⟩,⟨Z1724,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1724,Z1724⟩,⟨Z2563,(R Z5486 u91 91),Z2563,Z2563⟩,⟨Z3545,(R Z6551 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,Z7021,(R u65 Z70 65)⟩,⟨Z1032,(R Z4860 u76 76),Z1032,Z1032⟩,⟨Z1934,(R (R Z5274 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2761,Z5626,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4047 u76 76),(R Z7167 u44 44),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1196,(R Z4956 u91 91),Z1196,Z1196⟩,⟨(R u57 Z2100 57),(R Z5361 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3029 57),(R (R Z5740 u56 56) u120 120),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,Z4467,(R Z7451 u28 28),Z621⟩,⟨Z1577,(R (R Z5075 u84 84) u90 90),Z1577,Z1577⟩,⟨Z2426,(R Z5433 u91 91),Z2426,Z2426⟩,⟨Z3384,Z5818,Z3384,Z3384⟩⟩,⟨⟨Z804,(R (R Z4756 u76 76) u84 84),(R (R Z7693 u28 28) u44 44),Z804⟩,⟨Z1761,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1761,Z1761⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R (R Z5503 u56 56) u91 91) u120 120),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,Z7055,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1074,Z1074⟩,⟨(R Z1973 u118 118),Z5292,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2840,(R (R Z5650 u56 56) u120 120),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z418 65),(R Z4143 u84 84),(R Z7251 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z4987,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),(R Z5378 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3107,(R Z5759 u107 107),Z3107,Z3107⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4580 u56 56) u120 120),(R Z7523 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5100 u84 84) u91 91),Z1606,Z1606⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5454 u91 91),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R (R Z5840 u56 56) u120 120),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4788 u76 76) u90 90),(R (R Z7750 u28 28) u44 44),(R u65 Z849 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5199 u90 90) u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2640,(R (R Z5539 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3635,(R Z6922 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z6955 u44 44),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4812 u76 76) u91 91),(R Z7823 u44 44),(R (R Z916 u84 84) u90 90)⟩,⟨Z1861,Z5224,Z1861,Z1861⟩,⟨Z2675,Z5577,Z2675,Z2675⟩⟩,⟨⟨Z297,Z3866,(R Z7097 u28 28),Z297⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4913 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),(R (R Z5319 u90 90) u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2936 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z462,(R (R (R Z4301 u56 56) u90 90) u120 120),Z7299,Z462⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5025 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u110 Z2330 110),(R Z5399 u90 90),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3255,(R (R Z5783 u56 56) u120 120),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4681 u56 56) u120 120),Z7566,(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5139 u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2524 57),(R (R Z5474 u91 91) u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3503,Z5871,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z6993 u28 28),(R u1 Z42 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z4840 u76 76) u107 107),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1914,Z5260,Z1914,Z1914⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z5605 u56 56) u120 120),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3979 u76 76) u84 84),Z7147,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z4940 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,(R Z5341 u90 90),Z2078,Z2078⟩,⟨(R u121 Z2962 121),(R Z5723 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R Z4360 u56 56) u91 91) u120 120),Z7400,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1553,(R (R Z5058 u84 84) u91 91),Z1553,Z1553⟩,⟨Z2401,(R Z5420 u91 91),Z2401,Z2401⟩,⟨Z3328,(R Z5803 u107 107),Z3328,Z3328⟩⟩,⟨⟨Z770,(R Z4738 u76 76),(R Z7623 u44 44),Z770⟩,⟨Z1735,(R (R Z5160 u84 84) u107 107),Z1735,Z1735⟩,⟨Z2572,(R Z5490 u91 91),Z2572,Z2572⟩,⟨Z3551,Z6705,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,Z7025,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1051,Z1051⟩,⟨(R Z1945 u46 46),(R Z5278 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5631,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4067,Z7172,(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),(R Z5366 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z5745,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z635,(R Z4519 u107 107),(R Z7484 u44 44),Z635⟩,⟨Z1582,(R (R Z5082 u84 84) u90 90),Z1582,Z1582⟩,⟨Z2435,(R Z5438 u91 91),Z2435,Z2435⟩,⟨Z3390,Z5824,Z3390,Z3390⟩⟩,⟨⟨Z808,(R (R Z4766 u76 76) u84 84),(R Z7736 u28 28),Z808⟩,⟨Z1765,(R Z5181 u84 84),Z1765,Z1765⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R (R Z5507 u56 56) u91 91) u120 120),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3609,Z6899,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,Z7063,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4885 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5299,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),Z5664,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7255 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4999 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2285,(R (R Z5382 u90 90) u107 107),Z2285,Z2285⟩,⟨(R (R Z3120 u122 122) u128 128),Z5763,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z680,(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7528 u28 28),Z680⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5105 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u110 Z2484 110),(R Z5458 u91 91),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3447,(R (R Z5847 u56 56) u120 120),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4793 u76 76) u90 90),(R Z7754 u28 28),(R u65 Z856 65)⟩,⟨Z1821,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1821,Z1821⟩,⟨Z2646,Z5545,Z2646,Z2646⟩,⟨Z3647,Z6926,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z6968,(R u65 Z21 65)⟩,⟨Z922,(R (R (R Z4823 u56 56) u76 76) u120 120),Z7831,Z922⟩,⟨Z1865,Z5233,Z1865,Z1865⟩,⟨Z2682,(R (R Z5585 u56 56) u120 120),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z309 7),Z3875,(R Z7128 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z4919 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,(R (R Z5323 u90 90) u91 91),Z2032,Z2032⟩,⟨(R u57 Z2941 57),(R (R Z5706 u56 56) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4315 u91 91),(R Z7303 u44 44),(R Z491 u90 90)⟩,⟨(R Z1469 u30 30),Z5035,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,(R Z5403 u90 90),Z2339,Z2339⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z5787 u56 56) u120 120),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4699 u56 56) u120 120),(R Z7588 u28 28),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,Z6059,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3757,(R Z6999 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z977,(R Z4849 u76 76),Z977,Z977⟩,⟨Z1922,(R (R Z5265 u56 56) u120 120),Z1922,Z1922⟩,⟨Z2731,Z5611,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4015 u76 76) u107 107),(R Z7154 u44 44),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1172 71),(R Z4946 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u120 120),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5729 u56 56) u120 120),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z4391,Z7412,(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1558,(R (R Z5064 u84 84) u107 107),Z1558,Z1558⟩,⟨Z2405,(R Z5424 u91 91),Z2405,Z2405⟩,⟨Z3341,(R Z5809 u107 107),Z3341,Z3341⟩⟩,⟨⟨Z777,(R Z4745 u76 76),Z7631,Z777⟩,⟨Z1750,(R Z5165 u84 84),Z1750,Z1750⟩,⟨Z2581,(R Z5495 u91 91),Z2581,Z2581⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3793,Z7038,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1058,(R (R Z4869 u76 76) u107 107),Z1058,Z1058⟩,⟨(R Z1950 u46 46),(R Z5283 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2781 62),Z5638,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4087 u107 107),(R Z7205 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4971,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u121 Z3055 121),(R (R Z5750 u56 56) u120 120),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,(R (R Z4544 u56 56) u120 120),(R Z7502 u28 28),Z647⟩,⟨Z1594,(R (R Z5088 u84 84) u91 91),Z1594,Z1594⟩,⟨(R Z2449 u107 107),(R Z5443 u91 91),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,Z5830,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R Z4774 u76 76),(R Z7740 u28 28),(R u1 Z814 1)⟩,⟨Z1790,(R Z5188 u84 84),Z1790,Z1790⟩,⟨Z2620,Z5515,Z2620,Z2620⟩,⟨Z3614,Z6908,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z268,Z3833,Z7069,Z268⟩,⟨Z1092,(R Z4890 u76 76),Z1092,Z1092⟩,⟨(R u7 Z1993 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R (R Z5669 u56 56) u120 120),Z2864,Z2864⟩⟩,⟨⟨Z436,Z4215,Z7267,Z436⟩,⟨(R Z1312 u28 28),(R Z5012 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5386 u90 90) u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5767,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u110 Z691 110),Z4635,Z7537,(R u110 Z691 110)⟩,⟨Z1640,(R Z5113 u84 84),Z1640,Z1640⟩,⟨(R u110 Z2491 110),(R Z5462 u91 91),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3454,Z5852,Z3454,Z3454⟩⟩,⟨⟨Z875,(R (R Z4797 u76 76) u90 90),(R Z7761 u28 28),Z875⟩,⟨Z1846,(R Z5209 u91 91),Z1846,Z1846⟩,⟨Z2658,(R Z5553 u107 107),Z2658,Z2658⟩,⟨Z3663,Z6931,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,Z6976,(R u65 Z29 65)⟩,⟨Z935,(R (R Z4829 u76 76) u107 107),(R Z7844 u44 44),Z935⟩,⟨Z1879,Z5243,Z1879,Z1879⟩,⟨(R Z2691 u56 56),(R (R Z5595 u56 56) u120 120),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R Z7132 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z4927,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z5327 u90 90),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z5711,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z500,(R Z4325 u91 91),Z7335,Z500⟩,⟨Z1484,Z5041,Z1484,Z1484⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5407 u90 90),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3317,(R Z5791 u107 107),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4719,(R Z7592 u28 28),(R u71 Z745 71)⟩,⟨Z1712,(R Z5150 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z5482 u91 91),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z6359,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7006,(R u65 Z66 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4855 u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1927,Z5269,Z1927,Z1927⟩,⟨Z2744,(R Z5619 u107 107),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z338 7),(R Z4027 u76 76),Z7161,(R u7 Z338 7)⟩,⟨Z1182,(R Z4950 u90 90),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z5355 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),Z5734,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,Z4431,(R Z7440 u44 44),Z609⟩,⟨Z1566,(R Z5071 u84 84),Z1566,Z1566⟩,⟨Z2413,(R (R (R Z5428 u56 56) u91 91) u120 120),Z2413,Z2413⟩,⟨Z3376,(R (R (R Z5814 u56 56) u107 107) u120 120),Z3376,Z3376⟩⟩,⟨⟨Z787,(R Z4749 u76 76),(R Z7639 u44 44),Z787⟩,⟨Z1757,(R Z5170 u84 84),Z1757,Z1757⟩,⟨Z2586,(R Z5499 u91 91),Z2586,Z2586⟩,⟨Z3574,(R Z6891 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3801,Z7048,Z194⟩,⟨Z1067,(R (R Z4875 u76 76) u107 107),Z1067,Z1067⟩,⟨(R u110 Z1955 110),Z5288,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2825,(R (R Z5644 u56 56) u120 120),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4109 u56 56) u120 120),(R Z7217 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z4978,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 Z2173 110),(R Z5374 u90 90),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z5754 u107 107),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z653,Z4567,(R Z7512 u28 28),Z653⟩,⟨(R Z1602 u91 91),(R (R Z5096 u84 84) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2453 u107 107),(R Z5450 u91 91),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3430,(R (R Z5835 u56 56) u120 120),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R Z4780 u76 76),(R Z7745 u28 28),(R u65 Z840 65)⟩,⟨Z1797,(R (R Z5193 u90 90) u91 91),Z1797,Z1797⟩,⟨Z2634,(R Z5533 u107 107),Z2634,Z2634⟩,⟨Z3619,Z6916,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z272,Z3854,Z7077,Z272⟩,⟨(R Z1102 u30 30),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),(R (R Z5310 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,Z5683,Z2869,Z2869⟩⟩,⟨⟨Z450,(R (R Z4255 u90 90) u91 91),Z7276,Z450⟩,⟨(R Z1363 u28 28),Z5017,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z5390 u90 90),Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z5774,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z705,Z4647,Z7550,Z705⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5122 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2505 u128 128),(R Z5466 u91 91),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3469,Z5859,Z3469,Z3469⟩⟩,⟨⟨Z884,(R (R Z4802 u76 76) u91 91),(R (R Z7765 u28 28) u44 44),Z884⟩,⟨(R u68 Z1851 68),(R (R Z5213 u91 91) u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,Z5560,Z2663,Z2663⟩,⟨Z3675,(R Z6936 u28 28),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R Z6942 u44 44),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4808 u76 76) u91 91),(R Z7808 u44 44),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1858,Z1858⟩,⟨Z2669,Z5573,Z2669,Z2669⟩⟩,⟨⟨Z293,Z3862,(R Z7085 u28 28),Z293⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4906 u84 84) u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z5316 u90 90) u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u120 120),Z5693,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4279 u90 90) u107 107),Z7293,Z459⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5022 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2320 u46 46),(R Z5395 u90 90),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3234 u64 64),(R (R Z5780 u56 56) u120 120),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R Z7561 u44 44),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5132 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5471 u91 91),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,(R (R Z5867 u56 56) u120 120),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z6982 u28 28),Z35⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z4837 u76 76),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1903,Z5256,Z1903,Z1903⟩,⟨(R (R Z2714 u84 84) u120 120),Z5602,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3885,(R Z7141 u44 44),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,(R Z5335 u90 90),Z2067,Z2067⟩,⟨(R u121 Z2956 121),(R Z5719 u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z4343 u91 91),(R Z7357 u28 28),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5051 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5414 u90 90),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3325,(R (R (R Z5799 u56 56) u107 107) u120 120),Z3325,Z3325⟩⟩,⟨⟨Z758,(R Z4734 u76 76),(R Z7608 u44 44),Z758⟩,⟨Z1726,(R Z5155 u84 84),Z1726,Z1726⟩,⟨Z2566,(R Z5487 u91 91),Z2566,Z2566⟩,⟨Z3546,(R (R Z6555 u28 28) u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7022,(R u65 Z71 65)⟩,⟨Z1044,(R Z4862 u76 76),Z1044,Z1044⟩,⟨Z1936,Z5275,Z1936,Z1936⟩,⟨Z2764,Z5627,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),Z4055,(R Z7168 u44 44),(R u71 Z362 71)⟩,⟨Z1203,(R (R Z4957 u91 91) u107 107),Z1203,Z1203⟩,⟨(R u121 Z2115 121),(R Z5363 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z5741,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,Z4505,(R Z7475 u44 44),Z625⟩,⟨Z1578,(R (R Z5078 u84 84) u90 90),Z1578,Z1578⟩,⟨Z2427,(R (R Z5434 u91 91) u107 107),Z2427,Z2427⟩,⟨Z3385,Z5819,Z3385,Z3385⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4758 u76 76) u84 84),(R Z7695 u28 28),(R Z805 u76 76)⟩,⟨Z1762,(R Z5176 u84 84),Z1762,Z1762⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5504 u91 91),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3593,Z6896,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R Z7058 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R Z4882 u76 76),Z1075,Z1075⟩,⟨Z1977,Z5294,Z1977,Z1977⟩,⟨Z2842,(R (R Z5651 u56 56) u120 120),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),(R Z4147 u84 84),(R Z7252 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),(R (R Z4988 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u44 44),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3117,(R Z5760 u107 107),Z3117,Z3117⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4587,(R Z7524 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,(R (R Z5101 u84 84) u91 91),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5455 u91 91) u107 107),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3443,Z5842,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4789 u76 76) u90 90),(R Z7751 u28 28),(R u65 Z851 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5200 u90 90),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2643,Z5541,Z2643,Z2643⟩,⟨Z3642,Z6923,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z6957,(R u1 Z17 1)⟩,⟨Z917,(R Z4813 u76 76),Z7825,Z917⟩,⟨(R u68 Z1862 68),Z5227,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2676,(R (R Z5578 u56 56) u120 120),Z2676,Z2676⟩⟩,⟨⟨Z298,Z3868,(R Z7103 u44 44),Z298⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4915 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z5320 u90 90) u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),(R (R Z5702 u56 56) u120 120),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7300,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2332,Z2332⟩,⟨Z3256,Z5784,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4683 u56 56) u120 120),(R Z7568 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5140 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2525 57),(R (R Z5475 u91 91) u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3505,(R (R Z5872 u56 56) u120 120),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R Z6995 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z4841 u76 76),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1919,Z5261,Z1919,Z1919⟩,⟨Z2719,Z5607,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3991 u76 76) u91 91),(R Z7148 u44 44),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z4941 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u120 120),(R Z5342 u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),(R Z5724 u107 107),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,Z4379,(R Z7401 u28 28),Z547⟩,⟨Z1554,(R Z5059 u84 84),Z1554,Z1554⟩,⟨Z2402,(R Z5421 u91 91),Z2402,Z2402⟩,⟨Z3333,(R (R (R Z5804 u56 56) u107 107) u120 120),Z3333,Z3333⟩⟩,⟨⟨Z771,(R Z4739 u76 76),(R Z7627 u44 44),Z771⟩,⟨Z1741,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1741,Z1741⟩,⟨Z2573,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2573,Z2573⟩,⟨Z3563,Z6884,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3784,Z7026,(R u68 Z180 68)⟩,⟨Z1053,(R Z4866 u76 76),Z1053,Z1053⟩,⟨(R Z1946 u46 46),(R Z5279 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5632,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4071,(R Z7178 u28 28),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1210,(R Z4964 u91 91),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z5367 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R (R Z5747 u56 56) u120 120),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z641,Z4523,(R Z7491 u28 28),Z641⟩,⟨Z1583,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1583,Z1583⟩,⟨Z2437,(R Z5439 u91 91),Z2437,Z2437⟩,⟨Z3413,(R (R Z5825 u56 56) u120 120),Z3413,Z3413⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4768 u76 76) u90 90),(R (R Z7737 u28 28) u44 44),(R Z809 u76 76)⟩,⟨Z1773,(R Z5182 u84 84),Z1773,Z1773⟩,⟨Z2613,(R Z5508 u91 91),Z2613,Z2613⟩,⟨Z3610,Z6900,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z247,Z3824,(R Z7064 u44 44),Z247⟩,⟨Z1082,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,Z5666,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7256 u28 28),(R u65 Z428 65)⟩,⟨Z1296,Z5002,Z1296,Z1296⟩,⟨(R Z2289 u107 107),(R (R Z5383 u90 90) u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3121 u122 122),Z5764,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u110 Z682 110),(R Z4619 u107 107),(R Z7529 u28 28),(R u110 Z682 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5106 u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z5459 u91 91),Z2485,Z2485⟩,⟨Z3449,Z5848,Z3449,Z3449⟩⟩,⟨⟨Z864,(R (R Z4794 u76 76) u90 90),(R (R Z7755 u28 28) u44 44),Z864⟩,⟨Z1824,(R Z5206 u90 90),Z1824,Z1824⟩,⟨Z2649,Z5547,Z2649,Z2649⟩,⟨Z3649,Z6927,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z6972 u28 28),(R u65 Z22 65)⟩,⟨Z924,(R Z4825 u76 76),Z7832,Z924⟩,⟨Z1871,Z5234,Z1871,Z1871⟩,⟨Z2686,Z5586,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z312 7),Z3876,(R Z7129 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R Z4921 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2942 57),Z5707,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4319 u91 91),Z7314,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),Z5036,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5404 u90 90),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨(R (R Z3260 u125 125) u128 128),Z5788,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4701,(R Z7589 u28 28),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R Z5146 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R Z5479 u91 91) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z6131 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R Z7000 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨Z983,(R Z4851 u76 76),Z983,Z983⟩,⟨Z1923,Z5266,Z1923,Z1923⟩,⟨Z2735,Z5613,Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4019 u76 76),Z7156,Z334⟩,⟨(R u71 Z1174 71),(R Z4947 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5351 u90 90),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5730,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4399,(R Z7413 u28 28),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1559,(R Z5066 u84 84),Z1559,Z1559⟩,⟨Z2407,(R Z5425 u91 91),Z2407,Z2407⟩,⟨Z3372,(R Z5810 u107 107),Z3372,Z3372⟩⟩,⟨⟨Z778,(R Z4746 u76 76),(R Z7633 u28 28),Z778⟩,⟨Z1752,(R Z5167 u84 84),Z1752,Z1752⟩,⟨Z2582,(R (R (R Z5496 u56 56) u91 91) u120 120),Z2582,Z2582⟩,⟨Z3569,Z6888,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3795,Z7040,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1060,(R (R Z4870 u76 76) u107 107),Z1060,Z1060⟩,⟨Z1951,(R Z5284 u107 107),Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z5639,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4091,Z7210,(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4973,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5371 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z5751 u56 56) u120 120),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z649,Z4551,Z7504,Z649⟩,⟨Z1595,(R (R Z5089 u84 84) u91 91),Z1595,Z1595⟩,⟨(R Z2450 u107 107),(R Z5446 u91 91),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3425,(R (R Z5832 u56 56) u120 120),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),(R Z4776 u76 76),(R Z7742 u28 28),(R u1 Z817 1)⟩,⟨Z1791,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1791,Z1791⟩,⟨Z2623,Z5516,Z2623,Z2623⟩,⟨Z3615,Z6909,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z269,Z3835,(R Z7072 u28 28),Z269⟩,⟨(R Z1097 u30 30),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5307 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z5670,Z2865,Z2865⟩⟩,⟨⟨Z440,Z4223,(R Z7268 u44 44),Z440⟩,⟨(R (R Z1314 u28 28) u30 30),Z5013,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5770,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4639 u56 56) u120 120),Z7541,(R u110 Z693 110)⟩,⟨Z1649,(R Z5114 u84 84),Z1649,Z1649⟩,⟨(R u110 Z2493 110),(R Z5463 u91 91),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3455,(R (R Z5854 u56 56) u120 120),Z3455,Z3455⟩⟩,⟨⟨Z877,(R (R Z4798 u76 76) u90 90),(R Z7762 u28 28),Z877⟩,⟨Z1847,(R Z5210 u91 91),Z1847,Z1847⟩,⟨Z2660,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2660,Z2660⟩,⟨Z3665,Z6932,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,Z6977,(R u65 Z31 65)⟩,⟨Z938,(R Z4830 u76 76),Z7847,Z938⟩,⟨Z1893,(R (R Z5244 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2694,Z5598,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R (R Z7133 u28 28) u44 44),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z4928 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),(R Z5329 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2946 57),Z5713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4327 u91 91),Z7336,Z503⟩,⟨Z1485,(R (R Z5044 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3318,(R (R (R Z5793 u56 56) u107 107) u120 120),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4723 u56 56) u120 120),(R (R Z7593 u28 28) u44 44),(R u71 Z746 71)⟩,⟨Z1717,(R Z5151 u84 84),Z1717,Z1717⟩,⟨(R u121 Z2550 121),(R Z5483 u91 91),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,(R Z6409 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7010,(R u65 Z67 65)⟩,⟨Z1023,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨Z1928,Z5271,Z1928,Z1928⟩,⟨Z2745,(R Z5621 u107 107),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4037 u56 56) u76 76) u120 120),Z7162,(R u7 Z342 7)⟩,⟨Z1184,(R Z4951 u90 90),Z1184,Z1184⟩,⟨(R u57 Z2093 57),(R Z5356 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),(R (R Z5735 u56 56) u120 120),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4435 u107 107),Z7442,Z615⟩,⟨Z1571,(R Z5072 u84 84),Z1571,Z1571⟩,⟨Z2420,(R Z5429 u91 91),Z2420,Z2420⟩,⟨Z3378,(R (R (R Z5815 u56 56) u107 107) u120 120),Z3378,Z3378⟩⟩,⟨⟨Z794,(R Z4750 u76 76),(R Z7647 u28 28),Z794⟩,⟨Z1758,(R Z5171 u84 84),Z1758,Z1758⟩,⟨Z2590,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2590,Z2590⟩,⟨Z3575,Z6892,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R Z7049 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z4876 u76 76),Z1070,Z1070⟩,⟨Z1957,(R (R Z5289 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2836,Z5646,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4111 u56 56) u120 120),(R Z7223 u44 44),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z4981,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u122 122),(R Z5375 u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5755 u107 107),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z654,Z4575,Z7514,Z654⟩,⟨Z1603,(R (R Z5097 u84 84) u91 91),Z1603,Z1603⟩,⟨Z2454,(R (R (R Z5451 u56 56) u91 91) u120 120),Z2454,Z2454⟩,⟨Z3433,(R (R Z5836 u56 56) u120 120),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7746 u28 28),(R u65 Z843 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5194 u90 90),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2635,Z5534,Z2635,Z2635⟩,⟨Z3620,Z6918,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z287,Z3858,(R Z7078 u44 44),Z287⟩,⟨Z1103,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R (R Z5311 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2872 u120 120),(R (R Z5684 u56 56) u120 120),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z452,(R Z4259 u90 90),Z7278,Z452⟩,⟨(R Z1364 u28 28),(R (R Z5018 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,(R Z5391 u90 90),Z2313,Z2313⟩,⟨Z3211,Z5775,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z707 7),Z4651,(R Z7553 u44 44),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2507,(R Z5467 u91 91),Z2507,Z2507⟩,⟨Z3470,(R (R Z5860 u56 56) u120 120),Z3470,Z3470⟩⟩,⟨⟨Z887,(R (R Z4803 u76 76) u91 91),(R Z7766 u28 28),Z887⟩,⟨(R u68 Z1853 68),(R Z5214 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2664,Z5562,Z2664,Z2664⟩,⟨Z3677,Z6938,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36392 ok36392)
