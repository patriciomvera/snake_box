import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21002 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126458870415456) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 7305703371390492999706) (lf 95119232770189) (lf 95119232770189)) (lf 1728707) (lf 9187586568371679461560)) (node (node (lf 10805715085) (lf 9371972926716181774420) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675349635222) (lf 828759099868315690) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 14832803997) (lf 3162391)) (node (node (lf 12550627475) (lf 828750301761896460) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 1071984267011932264) (lf 5033746499) (lf 5033746499)) (lf 56631493189671) (lf 3408215)) (node (node (lf 3422855203) (lf 7969687076654419230742) (lf 3422855203) (lf 3422855203)) (lf 59928820162635) (lf 15906726093) (lf 112160655638556))) (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 7305703374689027883040) (lf 7449485359) (lf 7449485359)) (lf 5973270551) (lf 1153055660864929980)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221098) (lf 999900284157935664) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690018385) (lf 3293473)) (node (node (lf 8117288054694580748428) (lf 936849886958714892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115943860034904068) (lf 8191291226307494019142) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 9076870068535266394278) (lf 3441003)) (node (node (lf 6778298373) (lf 8781415873493153955862) (lf 6778298373) (lf 6778298373)) (lf 1695823) (lf 1144045712696983726) (lf 109962706092076))) (node (node (node (lf 9887797121271134814221) (lf 8412634141893413404744) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 16040583343) (lf 972865486348386336) (lf 16040583343) (lf 16040583343)) (lf 123709622493385) (lf 1153061708313116862)) (node (node (lf 954848892909928580) (lf 972874284790382640) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575611) (lf 936853188446388286) (lf 12953575611) (lf 12953575611)) (lf 9445746397716005126304) (lf 3211583)) (node (node (lf 10805829787) (lf 7969687075554907602964) (lf 10805829787) (lf 10805829787)) (lf 48933166964805) (lf 136904835915977) (lf 3219847)) (node (node (lf 7046832167) (lf 1071957876451164182) (lf 7046832167) (lf 7046832167)) (lf 14966972619) (lf 2023635) (lf 8634103141776224976940))) (node (node (node (lf 1216014783430770704) (lf 9150539935839179931724) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1466531) (lf 936849888569327652) (lf 1466531) (lf 1466531)) (lf 120960373571738) (lf 3514795)) (node (node (lf 1515669) (lf 7305577262904345001996) (lf 1515669) (lf 1515669)) (node (lf 175926222913568) (lf 1044943977549987910) (lf 175926222913568) (lf 175926222913568)) (lf 1876069) (lf 3293511)) (node (node (lf 10625756967207516225552) (lf 936849887495585812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1486230763086635074) (lf 131407411962027) (lf 105563585773596)) (node (node (lf 837765199746654370) (lf 7674737329858134196246) (lf 837765199746654370) (lf 837765199746654370)) (lf 123709085556937) (lf 1040503) (lf 112163608428616)))) (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 999900282681540634) (lf 103915460010125) (lf 103915460010125)) (lf 102762974726248130400632900) (lf 1007675)) (node (node (lf 1450129) (lf 9371999948313946046548) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 936849888971980842) (lf 16711688377) (lf 16711688377)) (lf 8523620447) (lf 3293463)) (node (node (lf 18143888236557) (lf 828753600296828940) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 7969885257028256448574) (lf 14161633475) (lf 14161633475)) (lf 128108608643271) (lf 3342687)) (node (node (lf 11476967587) (lf 720658408315027478) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 15906480301) (lf 8634031075386093895708))) (node (node (node (lf 10000375941) (lf 8412634137495366893632) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 891813892027105312) (lf 4228243495) (lf 4228243495)) (lf 12618104419557378146326) (lf 14093884496544902529086)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 7969849220534656024624) (lf 12953559227) (lf 12953559227)) (lf 12986944728738600517712) (lf 3260711)) (node (node (lf 8117414157133615890572) (lf 972854491232108556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6912811079) (lf 8191327260602071187536) (lf 6912811079) (lf 6912811079)) (lf 9076870067985174806694) (lf 3482023)) (node (node (lf 125355869642914) (lf 7305703369191469744150) (lf 125355869642914) (lf 125355869642914)) (lf 7449747535) (lf 1007735) (lf 1409068))) (node (node (node (lf 112710479093893) (lf 116561655005256) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477585) (lf 8781541979780278698016) (lf 4362477585) (lf 4362477585)) (lf 136904298930377) (lf 17249067201)) (node (node (lf 1302679) (lf 130854232694894) (lf 1302679) (lf 1302679)) (node (lf 12819325103) (lf 1071961177267748926) (lf 12819325103) (lf 12819325103)) (lf 6913040483) (lf 3440961)) (node (node (lf 10671579287) (lf 8781370836397368541204) (lf 10671579287) (lf 10671579287)) (lf 48933703852101) (lf 136355080093896) (lf 3441021)) (node (node (lf 58827831877675) (lf 7674701301061115166742) (lf 58827831877675) (lf 58827831877675)) (lf 16040845519) (lf 1728691) (lf 128654404042796))) (node (node (node (lf 1433759) (lf 8634103159368411021388) (lf 1433759) (lf 1433759)) (node (lf 12416606375) (lf 1071957877390688292) (lf 12416606375) (lf 12416606375)) (lf 6510321693) (lf 3244301)) (node (node (lf 1777849) (lf 8191020978444014092300) (lf 1777849) (lf 1777849)) (node (lf 141300197744817) (lf 999910180299456586) (lf 141300197744817) (lf 141300197744817)) (lf 107598678076773038304034852) (lf 3244363)) (node (node (lf 10805813393) (lf 972858889278619668) (lf 10805813393) (lf 10805813393)) (lf 13893214411) (lf 1071986469458690218) (lf 125354795368476)) (node (node (lf 1053944579064422562) (lf 8781559988681230073878) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1008921229322191048) (lf 2040055) (lf 123158993305676)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 8781541976481743814682) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9003002018649834406036) (lf 2105589)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 7969849217236121141290) (lf 34638576050203) (lf 34638576050203)) (lf 15101321423) (lf 3244315)) (node (node (lf 10478164982626875817996) (lf 828759097855049740) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 46734412161093) (lf 8191291221909447508030) (lf 46734412161093) (lf 46734412161093)) (lf 135805324288167) (lf 3514795)) (node (node (lf 12013854883) (lf 8191075027137100775446) (lf 12013854883) (lf 12013854883)) (lf 121510062301325) (lf 13503516619794991923246) (lf 8634085118581622439964))) (node (node (node (lf 1646725) (lf 123158187999296) (lf 1646725) (lf 1646725)) (node (lf 11879702695) (lf 999900283084193824) (lf 11879702695) (lf 11879702695)) (lf 8120901717) (lf 141304358887647)) (node (node (lf 10182981046450943836164) (lf 9372063010803357253738) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559197) (lf 7674737344151785357360) (lf 12953559197) (lf 12953559197)) (lf 123710025212065) (lf 3162411)) (node (node (lf 4228128799) (lf 8781541968785162420236) (lf 4228128799) (lf 4228128799)) (lf 127007486173379) (lf 66527500755017) (lf 3375481)) (node (node (lf 1368103) (lf 8781442895090918227990) (lf 1368103) (lf 1368103)) (lf 6375989319) (lf 1007699) (lf 8265006130714777223212))) (node (node (node (lf 918820095555379332) (lf 126457259802696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105564995961004) (lf 8781623044573571514400) (lf 105564995961004) (lf 105564995961004)) (lf 1117015867454554312) (lf 1157564758855778496)) (node (node (lf 1319063) (lf 5903624713299868942348) (lf 1319063) (lf 1319063)) (node (lf 140200551866527) (lf 118759604551748) (lf 140200551866527) (lf 140200551866527)) (lf 15772459235) (lf 3195205)) (node (node (lf 14966579351) (lf 8781415872393642328084) (lf 14966579351) (lf 14966579351)) (lf 14027399367) (lf 61030076604459) (lf 3359103)) (node (node (lf 10994736881380318601250) (lf 8781505945485701529622) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 101553310987325458780586000) (lf 958549) (lf 116560715481146))) (node (node (node (lf 1187857) (lf 9150639015030982262860) (lf 1187857) (lf 1187857)) (node (lf 12819259543) (lf 101166210383910) (lf 12819259543) (lf 12819259543)) (lf 1843421) (lf 3211535)) (node (node (lf 1270046982769180699) (lf 6493929530858903093260) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 7121298999747529801888) (lf 999913478834339920) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9003074085041039229092) (lf 3244369)) (node (node (lf 123708011454621) (lf 8781541973183208931348) (lf 123708011454621) (lf 123708011454621)) (lf 15772262603) (lf 1941613) (lf 8633913981795782049820)) (node (node (lf 24741897609229) (lf 8191327228716233981974) (lf 24741897609229) (lf 24741897609229)) (lf 1008921229322158224) (lf 2039929) (lf 123159530176596)))) (node (node (node (node (lf 1409392645) (lf 2080894) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 8781415878990712094752) (lf 1433647) (lf 1433647)) (lf 5973368903) (lf 2007229)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 891813893100847152) (lf 105015911276715) (lf 105015911276715)) (lf 140202833862815) (lf 3178785)) (node (node (lf 121506572230797) (lf 8781442889593360089100) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 1071975465952673860) (lf 55531042021381) (lf 55531042021381)) (lf 135805726941383) (lf 3506533)) (node (node (lf 8338730055520019054755) (lf 828753600967917590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1062963875027697804) (lf 140203773485231) (lf 126454307012636))) (node (node (node (lf 42334217805837) (lf 136352327729216) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 7674701306558673305632) (lf 12819226795) (lf 12819226795)) (lf 66526963769429) (lf 140203773386943)) (node (node (lf 10537312389) (lf 972854493581082636) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956063) (lf 8191327243009885143088) (lf 69823350956063) (lf 69823350956063)) (lf 141302345490593) (lf 3391789)) (node (node (lf 6375596059) (lf 6493929535256949604372) (lf 6375596059) (lf 6375596059)) (lf 126457663258823) (lf 7047258185) (lf 3473785)) (node (node (lf 15503581351) (lf 936849887629803542) (lf 15503581351) (lf 15503581351)) (lf 14027448519) (lf 2007267) (lf 8412670155297269645356))) (node (node (node (lf 253969) (lf 8265096220299510841420) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 7969786163542802956324) (lf 1466419) (lf 1466419)) (lf 14161633435) (lf 3227907)) (node (node (lf 14564139159) (lf 6493920523659648335884) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 909835988728627270) (lf 1581121) (lf 1581121)) (lf 15504007363) (lf 3162439)) (node (node (lf 53328528777233) (lf 7305703368091958116372) (lf 53328528777233) (lf 53328528777233)) (lf 14564335817) (lf 109412288167125515646877738) (lf 3473791)) (node (node (lf 129204227498147) (lf 972859988790247446) (lf 129204227498147) (lf 129204227498147)) (lf 12396644407632368042000) (lf 8523817079) (lf 139650460008506))) (node (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 972878685722574886) (lf 16577257623) (lf 16577257623)) (lf 15101305045) (lf 3178773)) (node (node (lf 102814874558611) (lf 7674521151578461880332) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602263833815416992) (lf 1044953873154637912) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1892455) (lf 3424597)) (node (node (lf 8265006124671624773776) (lf 8781623037976501747732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1053955576194228418) (lf 7315693645) (lf 7822338307344378200092)) (node (node (lf 11068532857727317475340) (lf 828750302701420570) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 679955) (lf 1693419988130267224) (lf 1736788))))) (node (node (node (node (node (lf 286739) (lf 128657893703776) (lf 286739) (lf 286739)) (node (lf 130303739125925) (lf 7969786158045244817434) (lf 130303739125925) (lf 130303739125925)) (lf 1728659) (lf 9445854496202495295672)) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287171734) (lf 7010555475006696325162) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 14832738461) (lf 3211543)) (node (node (lf 837756402579759250) (lf 7305631306099873546252) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13624729795) (lf 891817184522174526) (lf 13624729795) (lf 13624729795)) (lf 61029808136231) (lf 3424599)) (node (node (lf 2886000675) (lf 6493974572352735019030) (lf 2886000675) (lf 2886000675)) (lf 44535388921869) (lf 15906726061) (lf 9371864809538799108124))) (node (node (node (lf 1155205) (lf 126456320278586) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 7969786161343779700768) (lf 3154468903) (lf 3154468903)) (lf 6375923735) (lf 2089087)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 1044936280431722544) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332690018337) (lf 3326241)) (node (node (lf 8117414157133615939732) (lf 972878683977744396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 8781587036667273412678) (lf 1630279) (lf 1630279)) (lf 8781695141208057757862) (lf 3457387)) (node (node (lf 125905692565667) (lf 828759098526138390) (lf 125905692565667) (lf 125905692565667)) (lf 5436465227) (lf 1076488969238724782) (lf 112161729380396))) (node (node (node (lf 95118293082253) (lf 112163608428616) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1071944679626932256) (lf 1450033) (lf 1450033)) (lf 15101272277) (lf 1148553160883421374)) (node (node (lf 1237015) (lf 108864000188486) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 972881985465417790) (lf 140200686117051) (lf 140200686117051)) (lf 9445746397715736690848) (lf 3309887)) (node (node (lf 10805829783) (lf 720657308803399700) (lf 10805829783) (lf 10805829783)) (lf 57729259987013) (lf 136904835899593) (lf 3375485)) (node (node (lf 7046832165) (lf 855766397136388118) (lf 7046832165) (lf 7046832165)) (lf 16040714443) (lf 2023603) (lf 125355869110316))) (node (node (node (lf 1302673) (lf 9371900864724097204300) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 972878685588357156) (lf 1466515) (lf 1466515)) (lf 1810525) (lf 3383707)) (node (node (lf 1777813) (lf 7453151215494289850380) (lf 1777813) (lf 1777813)) (node (lf 106115691421873) (lf 1071965575314260038) (lf 106115691421873) (lf 106115691421873)) (lf 57731139018789) (lf 3342663)) (node (node (lf 106113677910173) (lf 1044936278552674324) (lf 106113677910173) (lf 106113677910173)) (lf 12175328513094859710530) (lf 131407411765419) (lf 109961632350236)) (node (node (lf 1053937981860438178) (lf 7969885235038023893014) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912724066449) (lf 974951) (lf 123158724870216)))) (node (node (node (node (lf 1335429) (lf 1867876) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1044936278955327514) (lf 130303739076749) (lf 130303739076749)) (lf 102762974726248130400632852) (lf 1007725)) (node (node (lf 1712273) (lf 136353669906516) (lf 1712273) (lf 1712273)) (node (lf 2039993) (lf 972878685991010346) (lf 2039993) (lf 2039993)) (lf 6510338079) (lf 3326231)) (node (node (lf 15944730714125) (lf 6494019602851450667020) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8781541996272953114686) (lf 15235375299) (lf 15235375299)) (lf 128108608643239) (lf 3375457)) (node (node (lf 12013838499) (lf 7305631311597431685142) (lf 12013838499) (lf 12013838499)) (lf 114912724082829) (lf 1067481769849749676) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 112163071557696) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 909828290536620064) (lf 7449468967) (lf 7449468967)) (lf 1777753) (lf 14093884496544902398014)) (node (node (lf 1220629) (lf 9372063008604333998182) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 891809487940780080) (lf 12685107373) (lf 12685107373)) (lf 12986944728738600517664) (lf 3309863)) (node (node (lf 1302559) (lf 1071933684510654476) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347394) (lf 8781623070961850581072) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1908841) (lf 3359091)) (node (node (lf 1026915284114751620) (lf 7674638250666331865110) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5302214727) (lf 974947) (lf 139649520484396))) (node (node (node (lf 112711552835717) (lf 9150539933640156676168) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 7969930276531855818784) (lf 106114751783085) (lf 106114751783085)) (lf 15101272265) (lf 17249018081)) (node (node (lf 10805764245) (lf 1044953869060997208) (lf 10805764245) (lf 10805764245)) (node (lf 12819325087) (lf 108863999754308) (lf 12819325087) (lf 12819325087)) (lf 7181475939) (lf 3522881)) (node (node (lf 12819095707) (lf 828752501322055700) (lf 12819095707) (lf 12819095707)) (lf 57729796874309) (lf 136355080077512) (lf 3473789)) (node (node (lf 10994520702001000833058) (lf 7969849206241004863510) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8781650092566125297862) (lf 1108019663920054450) (lf 9150638997438796218412))) (node (node (node (lf 1695903) (lf 125358016593996) (lf 1695903) (lf 1695903)) (node (lf 12819308711) (lf 828755801064947750) (lf 12819308711) (lf 12819308711)) (lf 6241820749) (lf 3260685)) (node (node (lf 972878685320429716) (lf 8559955859918876213260) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557171377) (lf 1044946176573243466) (lf 106115557171377) (lf 106115557171377)) (lf 128108474425509) (lf 3342667)) (node (node (lf 12953329821) (lf 1071938082557165588) (lf 12953329821) (lf 12953329821)) (lf 129206509478091) (lf 1071986469458493610) (lf 126454307012636)) (node (node (lf 1417261) (lf 7969930271034297679894) (lf 1417261) (lf 1417261)) (lf 8265082710607389065360) (lf 17114783975) (lf 125358016593996)))) (node (node (node (node (lf 1597603) (lf 1917034) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 828752502127362080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1098997070630109332) (lf 2105581)) (node (node (lf 1204243) (lf 128657893703776) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 8781541985277836836906) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17114603743) (lf 3277083)) (node (node (lf 88521223397517) (lf 7010555458514021908492) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 8191327250706466537534) (lf 55530505183301) (lf 55530505183301)) (lf 128108608413863) (lf 3391845)) (node (node (lf 15235080355) (lf 8560009908611962896406) (lf 15235080355) (lf 15235080355)) (lf 130306155323533) (lf 13503584176538181550126) (lf 123155772080156))) (node (node (node (lf 1646737) (lf 125357211287616) (lf 1646737) (lf 1646737)) (node (lf 12819243183) (lf 1044936279357980704) (lf 12819243183) (lf 12819243183)) (lf 6510288969) (lf 141304358887615)) (node (node (lf 10537312403) (lf 139654620758136) (lf 10537312403) (lf 10537312403)) (node (lf 12684992669) (lf 7969885249331675054128) (lf 12684992669) (lf 12684992669)) (lf 123710025179345) (lf 3195179)) (node (node (lf 6375612447) (lf 7969930265536739541004) (lf 6375612447) (lf 6375612447)) (lf 113263121064130) (lf 8121032807) (lf 3408249)) (node (node (lf 1324114368627269666) (lf 855785094336987158) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 7449731143) (lf 811091) (lf 8412634126500250615852))) (node (node (node (lf 918828891648401540) (lf 128656283091016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318457409680) (lf 828753601907441700) (lf 97318457409680) (lf 97318457409680)) (lf 14967005387) (lf 3162371)) (node (node (lf 14563942551) (lf 6051198665889813790732) (lf 14563942551) (lf 14563942551)) (node (lf 17114325167) (lf 122058139484228) (lf 17114325167) (lf 17114325167)) (lf 15369789635) (lf 3227973)) (node (node (lf 14966841503) (lf 828759098391920660) (lf 14966841503) (lf 14966841503)) (lf 128107668906183) (lf 109412288176133265261609034) (lf 3383707)) (node (node (lf 102816082665643) (lf 891795194289618966) (lf 102816082665643) (lf 102816082665643)) (lf 12396576851988690042896) (lf 2040053) (lf 123157785346106))) (node (node (node (lf 2214731789) (lf 9371999943915899535436) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 891813892429758502) (lf 12013854871) (lf 12013854871)) (lf 1810645) (lf 3244303)) (node (node (lf 1270046982769172498) (lf 675616914483101708) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9445602264933595545776) (lf 1044949475108126800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1099005867797004452) (lf 3260753)) (node (node (lf 12953329809) (lf 7674755343157132083220) (lf 12953329809) (lf 12953329809)) (lf 13893198019) (lf 7315742821) (lf 7822320292945868685340)) (node (node (lf 26941055082509) (lf 8560262110191096102934) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229187940496) (lf 13872496543863466164312) (lf 125358553464916)))) (node (node (node (node (lf 2483134469) (lf 8633995063081749282874) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 828759099197227040) (lf 3288719403) (lf 3288719403)) (lf 6376071239) (lf 1941725)) (node (node (lf 10403094675) (lf 128658162139236) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 909828291610361904) (lf 105015911276699) (lf 105015911276699)) (lf 17114587343) (lf 3211553)) (node (node (lf 103914654638221) (lf 101164465553420) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 7674755370644922777670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805726941351) (lf 3359079)) (node (node (lf 1351717) (lf 6494019608349008805910) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 140203773452495) (lf 128653330300956))) (node (node (node (lf 9887652997286160605188) (lf 139650862661696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452267) (lf 7969849211738563002400) (lf 16040452267) (lf 16040452267)) (lf 66526426865737) (lf 1153061708850118878)) (node (node (lf 14295474325) (lf 1044912087619141644) (lf 14295474325) (lf 14295474325)) (node (lf 69823216705583) (lf 8781623053369664536624) (lf 69823216705583) (lf 69823216705583)) (lf 9445746397716005191888) (lf 3440941)) (node (node (lf 4228112407) (lf 828744804740546580) (lf 4228112407) (lf 4228112407)) (lf 126457663250626) (lf 8121032777) (lf 3506553)) (node (node (lf 126455515504802) (lf 972878684648833046) (lf 126455515504802) (lf 126455515504802)) (lf 14966989007) (lf 2007251) (lf 116559775957036))) (node (node (node (lf 385041) (lf 8486457149184428113996) (lf 385041) (lf 385041)) (node (lf 3959840803) (lf 101166076166180) (lf 3959840803) (lf 3959840803)) (lf 122060556353738) (lf 3285391)) (node (node (lf 1319061) (lf 828743704692031500) (lf 1319061) (lf 1319061)) (node (lf 35738356162593) (lf 936857586492899398) (lf 35738356162593) (lf 35738356162593)) (lf 15504007331) (lf 3211591)) (node (node (lf 53330676293661) (lf 8781442893991406600212) (lf 53330676293661) (lf 53330676293661)) (lf 15638077641) (lf 131407546245323) (lf 3506559)) (node (node (lf 129205167038635) (lf 1044917583901917206) (lf 129205167038635) (lf 129205167038635)) (lf 114912858317001) (lf 8121147495) (lf 125357211287616))) (node (node (node (lf 5436088337) (lf 9150593983432754987092) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 999900283486847014) (lf 855785096216887446) (lf 855785096216887446)) (lf 15101305037) (lf 3195157)) (node (node (lf 10537361555) (lf 8781325796003048243212) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1071975470918910040) (lf 1597507) (lf 1597507)) (lf 61029942616135) (lf 3473749)) (node (node (lf 1335331) (lf 5903651740395191353366) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 7315693613) (lf 8265060165114212745244)) (node (node (lf 97318390292645) (lf 7010483408616565243930) (lf 97318390292645) (lf 97318390292645)) (lf 1745107) (lf 141303956300009) (lf 136353669906516))))) (node (node (node (node (node (lf 548883) (lf 1835104) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 936849887898239002) (lf 97318390243469) (lf 97318390243469)) (lf 48933972254741) (lf 1040507)) (node (node (lf 14026940557) (lf 128657088397396) (lf 14026940557) (lf 14026940557)) (node (lf 1107989973884518550) (lf 7305703380186586021930) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1826911) (lf 3227927)) (node (node (lf 1286173) (lf 8781370831999322030092) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 972881979022803006) (lf 14161600707) (lf 14161600707)) (lf 108203214782563847118798918) (lf 3211609)) (node (node (lf 6644097059) (lf 828750302432985110) (lf 6644097059) (lf 6644097059)) (lf 42336231399437) (lf 15906676941) (lf 8265096193911231774748))) (node (node (node (lf 1220741) (lf 9371999934020294885434) (lf 1220741) (lf 1220741)) (node (lf 4228243499) (lf 8781442900588476366880) (lf 4228243499) (lf 4228243499)) (lf 12618104422856315781190) (lf 69826438225983)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 1071957878195994672) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332689952801) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 1044936278015803404) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4899528771) (lf 8781623065464292442182) (lf 4899528771) (lf 4899528771)) (lf 9076843046387410583718) (lf 3285391)) (node (node (lf 125905692565637) (lf 7010555464011580047382) (lf 125905692565637) (lf 125905692565637)) (lf 5436465223) (lf 1144045712696787118) (lf 116559775957036))) (node (node (node (lf 112710479126669) (lf 8265096218100487585864) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 7674737335355692335136) (lf 4362477615) (lf 4362477615)) (lf 14564368585) (lf 17249067257)) (node (node (lf 152834129715218) (lf 122058139672670) (lf 152834129715218) (lf 152834129715218)) (node (lf 12953575583) (lf 999903583229689918) (lf 12953575583) (lf 12953575583)) (lf 9445746396616225063072) (lf 3350935)) (node (node (lf 12819112095) (lf 7305631310497920057364) (lf 12819112095) (lf 12819112095)) (lf 48933703852103) (lf 136355080093924) (lf 3391869)) (node (node (lf 162734700544036) (lf 7305766419586253045782) (lf 162734700544036) (lf 162734700544036)) (lf 14966972615) (lf 1859795) (lf 9371972904725949218860))) (node (node (node (lf 1433745) (lf 8634085144969901506636) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 999900283352629284) (lf 12550824099) (lf 12550824099)) (lf 6510321749) (lf 3178765)) (node (node (lf 1515681) (lf 7674512144379207122956) (lf 1515681) (lf 1515681)) (node (lf 106115691389105) (lf 936859785516154954) (lf 106115691389105) (lf 106115691389105)) (lf 107598678076773038304280644) (lf 3162443)) (node (node (lf 123705863954589) (lf 7969849205141493235732) (lf 123705863954589) (lf 123705863954589)) (lf 1486246156383649867) (lf 129207851638955) (lf 112160655638556)) (node (node (lf 1053944579064430763) (lf 8781541974282720559126) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709085556881) (lf 17114800375) (lf 1638472)))) (node (node (node (node (lf 1597573) (lf 139653278580836) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 7969849208440028119066) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 102762974708232082422267924) (lf 893021)) (node (node (lf 11879587985) (lf 139652204838996) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 999900283755282474) (lf 16711688377) (lf 16711688377)) (lf 8523603999) (lf 3162395)) (node (node (lf 18143888187405) (lf 828755799320117260) (lf 18143888187405) (lf 18143888187405)) (node (lf 1017928978064261315) (lf 7969903271426765963326) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 131407277777095) (lf 3440993)) (node (node (lf 15235063971) (lf 7674566193072293806102) (lf 15235063971) (lf 15235063971)) (lf 121509793849485) (lf 1957999) (lf 9150539909450900865052))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 936849888300892192) (lf 7449600047) (lf 7449600047)) (lf 6510288981) (lf 14093884496544365527102)) (node (node (lf 46731190509587) (lf 136355146301546) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685107357) (lf 972874282441408560) (lf 12685107357) (lf 12685107357)) (lf 12986944727638820388896) (lf 3457321)) (node (node (lf 2214846491) (lf 7674737324360576057356) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 8781650096957661364312) (lf 127007083520195) (lf 127007083520195)) (lf 66527500755045) (lf 3424627)) (node (node (lf 125355399856260) (lf 7969786155846221561878) (lf 125355399856260) (lf 125355399856260)) (lf 6375989323) (lf 974931) (lf 8633913990591875072044))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 8781587015776552484896) (lf 106114751766673) (lf 106114751766673)) (lf 16711950553) (lf 17249018049)) (node (node (lf 1237141) (lf 5534689831825006821388) (lf 1237141) (lf 1237141)) (node (lf 17114325179) (lf 111063023042628) (lf 17114325179) (lf 17114325179)) (lf 7181492323) (lf 3547567)) (node (node (lf 14966579355) (lf 828753600833699860) (lf 14966579355) (lf 14966579355)) (lf 57730333745221) (lf 1925227) (lf 3506557)) (node (node (lf 10994736874783114616866) (lf 8191210135125922136086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1712209) (lf 991349) (lf 139649520484396))) (node (node (node (lf 1695919) (lf 126457528238156) (lf 1695919) (lf 1695919)) (node (lf 16577405095) (lf 828759099599880230) (lf 16577405095) (lf 16577405095)) (lf 6241820701) (lf 3326221)) (node (node (lf 1269787) (lf 8781316788803793485836) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1071967774337515594) (lf 106115288670369) (lf 106115288670369)) (lf 130307766132901) (lf 3178833)) (node (node (lf 15100813469) (lf 7674737328758622568468) (lf 15100813469) (lf 15100813469)) (lf 13758980291) (lf 1062978719843958954) (lf 1277980)) (node (node (lf 26941055131685) (lf 8191291199919214952470) (lf 26941055131685) (lf 26941055131685)) (lf 941365585509941392) (lf 2089207) (lf 126457528238156)))) (node (node (node (node (lf 106663500726404) (lf 139653681234026) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709974640019669132) (lf 828753601639006240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1098999269653364884) (lf 2105565)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 8781623050071129653290) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15101321375) (lf 3326235)) (node (node (lf 86322065875085) (lf 792710504794947596) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 8781623061066245931070) (lf 55531042054213) (lf 55531042054213)) (lf 131407143526567) (lf 3424613)) (node (node (lf 12013887651) (lf 8781370837496880168982) (lf 12013887651) (lf 12013887651)) (lf 1062970472298815690) (lf 140203773485287) (lf 9150593952646429409308))) (node (node (node (lf 13422952580) (lf 126456722931776) (lf 13422952580) (lf 13422952580)) (node (lf 16040468655) (lf 855771894694527008) (lf 16040468655) (lf 16040468655)) (lf 8120967257) (lf 141304358756543)) (node (node (lf 14295408787) (lf 1103463281961631756) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8781541988576371720240) (lf 1564735) (lf 1564735)) (lf 141302345490641) (lf 3244331)) (node (node (lf 2080595991) (lf 8781587004781436207116) (lf 2080595991) (lf 2080595991)) (lf 1035941177416278210) (lf 66527500738633) (lf 3424633)) (node (node (lf 11745419427) (lf 101165136642070) (lf 11745419427) (lf 11745419427)) (lf 7449862223) (lf 811059) (lf 8633995055385167888428))) (node (node (node (lf 918828892453732493) (lf 136352864600136) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105564995960976) (lf 828755800930730020) (lf 105564995960976) (lf 105564995960976)) (lf 14967005339) (lf 3187075)) (node (node (lf 1515671) (lf 6124985642184786214924) (lf 1515671) (lf 1515671)) (node (lf 17114325151) (lf 127555697705028) (lf 17114325151) (lf 17114325151)) (lf 15369789603) (lf 3260741)) (node (node (lf 1318945) (lf 7010555462912068419604) (lf 1318945) (lf 1318945)) (lf 14564270279) (lf 109412288176133265261609002) (lf 3408255)) (node (node (lf 129204361732267) (lf 909809593067536406) (lf 129204361732267) (lf 129204361732267)) (lf 12396644407632502292496) (lf 2007269) (lf 128655343566906))) (node (node (node (lf 3288473613) (lf 136353133035596) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 909828290939273254) (lf 12819161239) (lf 12819161239)) (lf 1810637) (lf 3260687)) (node (node (lf 87421711769747) (lf 7305586270103599759372) (lf 87421711769747) (lf 87421711769747)) (node (lf 9445602264933595545760) (lf 1071971072872398928) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1099008066820260004) (lf 3342673)) (node (node (lf 15100813457) (lf 7969930269934786052116) (lf 15100813457) (lf 15100813457)) (lf 129206509461699) (lf 7315742797) (lf 109961632350236)) (node (node (lf 11068532859376786292772) (lf 8781623039076013375510) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1728595) (lf 1693419988264583272) (lf 126458065109076)))) (node (node (node (node (lf 4630618117) (lf 112162668904506) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 7010555469509138186272) (lf 3288719399) (lf 3288719399)) (lf 6376071191) (lf 1941693)) (node (node (lf 12013707411) (lf 9150639028225121796196) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 936849889374634032) (lf 105015911211163) (lf 105015911211163)) (lf 1144037465621381278) (lf 3244321)) (node (node (lf 121506840682637) (lf 891813890684928012) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 8781560015069509140550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407143297191) (lf 3457383)) (node (node (lf 6778298403) (lf 7010528442413815775254) (lf 6778298403) (lf 6778298403)) (lf 1062970472097464460) (lf 140203773452463) (lf 139648446742556))) (node (node (node (lf 9887797112474236461060) (lf 9372062987713613070400) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819226791) (lf 8191210140623480274976) (lf 12819226791) (lf 12819226791)) (lf 66526963769417) (lf 1153061708850118846)) (node (node (lf 14295408773) (lf 134702523793446) (lf 14295408773) (lf 14295408773)) (node (lf 11732696719620923834398) (lf 104465953226814) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 8302034753247350751392) (lf 3391803)) (node (node (lf 6375596055) (lf 7010438369321756573716) (lf 6375596055) (lf 6375596055)) (lf 1646665) (lf 136904835916005) (lf 3539321)) (node (node (lf 3288653861) (lf 999900282413105174) (lf 3288653861) (lf 3288653861)) (lf 16040730831) (lf 2007219) (lf 9150539918246993887276))) (node (node (node (lf 385055) (lf 8634031101774372962380) (lf 385055) (lf 385055)) (node (lf 3959840787) (lf 891813892295540772) (lf 3959840787) (lf 3959840787)) (lf 122060556353690) (lf 3318163)) (node (node (lf 12416458901) (lf 7010429357724455305228) (lf 12416458901) (lf 12416458901)) (node (lf 175926223028272) (lf 972886383511928902) (lf 175926223028272) (lf 175926223028272)) (lf 15772442819) (lf 3227975)) (node (node (lf 10625612834976808796176) (lf 101165002424340) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15638143177) (lf 130307900137643) (lf 94568469331996)) (node (node (lf 102816082649251) (lf 1071939182068793366) (lf 102816082649251) (lf 102816082649251)) (lf 123709085573325) (lf 991351) (lf 1572928))) (node (node (node (lf 5436219409) (lf 8634103163766457532500) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270054) (lf 1044936279760633894) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15101304989) (lf 3227925)) (node (node (lf 12550643867) (lf 828747003226963980) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 1044957171689521246) (lf 4765294659) (lf 4765294659)) (lf 61029942616103) (lf 3490133)) (node (node (lf 2617548835) (lf 7010456384819777716246) (lf 2617548835) (lf 2617548835)) (lf 44535388921925) (lf 7315497005) (lf 8486421093999130017820)) (node (node (lf 97318390292621) (lf 7305631313796454940698) (lf 97318390292621) (lf 97318390292621)) (lf 14295916739) (lf 9445854497302812360888) (lf 139652204838996))))) (node (node (node (node (node (lf 1161964990027153412) (lf 139653010145376) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577741) (lf 972878684917268506) (lf 130304007577741) (lf 130304007577741)) (lf 51132995510293) (lf 1007723)) (node (node (lf 1319057) (lf 9150639019429028773972) (lf 1319057) (lf 1319057)) (node (lf 1581241) (lf 7969786166841337839658) (lf 1581241) (lf 1581241)) (lf 6510338127) (lf 3277079)) (node (node (lf 18143888236565) (lf 828752500785184780) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 7674737351848366751806) (lf 15235342531) (lf 15235342531)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 11208532131) (lf 7010483406417541988374) (lf 11208532131) (lf 11208532131)) (lf 59928820162629) (lf 15906676909) (lf 8486457122796149047324))) (node (node (node (lf 1351813) (lf 109964048269376) (lf 1351813) (lf 1351813)) (node (lf 7449468971) (lf 101165807730720) (lf 7449468971) (lf 7449468971)) (lf 12618104422856315781142) (lf 14093884496544902529118)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 7674701315354766327856) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332287299617) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 891789696731480076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5302198343) (lf 8781650087062056714310) (lf 5302198343) (lf 5302198343)) (lf 9076870068535266164902) (lf 3309935)) (node (node (lf 94569074278532) (lf 792716002353086486) (lf 94569074278532) (lf 94569074278532)) (lf 6376005711) (lf 1144045712428351662) (lf 123156845821996))) (node (node (node (lf 95118293049477) (lf 8412670170690432434248) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 7969885240535582031904) (lf 4362477613) (lf 4362477613)) (lf 16711885013) (lf 17249067233)) (node (node (lf 1237139) (lf 134705745166440) (lf 1237139) (lf 1237139)) (node (lf 17114341567) (lf 1044939579503476798) (lf 17114341567) (lf 17114341567)) (lf 1859683) (lf 3408193)) (node (node (lf 14966595743) (lf 7674566191972782178324) (lf 14966595743) (lf 14966595743)) (lf 57729796874311) (lf 128108541542600) (lf 3416479)) (node (node (lf 1400875) (lf 7453340372176197894166) (lf 1400875) (lf 1400875)) (lf 16040714439) (lf 1859763) (lf 126455380754476))) (node (node (node (lf 1695889) (lf 123158993305676) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1044936279626416164) (lf 12550824083) (lf 12550824083)) (lf 6510321741) (lf 3195149)) (node (node (lf 1777825) (lf 7969660049559096819724) (lf 1777825) (lf 1777825)) (node (lf 106115691323553) (lf 972888582535184458) (lf 106115691323553) (lf 106115691323553)) (lf 107598678076773038304280612) (lf 3195211)) (node (node (lf 12953329823) (lf 891794094777991188) (lf 12953329823) (lf 12953329823)) (lf 1486246156383641666) (lf 1071986469458690250) (lf 123155772080156)) (node (node (lf 1053944578930204834) (lf 7674755344256643710998) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 123709085524113) (lf 16712130791) (lf 116561923440716)))) (node (node (node (node (lf 1335443) (lf 1884262) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 7674737332057157451802) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1098999269854716114) (lf 1711434936395595868)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1044936280029069354) (lf 1531963) (lf 1531963)) (lf 12913288357932668928030) (lf 3195163)) (node (node (lf 10478164982626875818004) (lf 8781415867995595816972) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55531042021443) (lf 7969930293024530235454) (lf 55531042021443) (lf 55531042021443)) (lf 131407277777063) (lf 3490145)) (node (node (lf 11476983971) (lf 7969714098252183502870) (lf 11476983971) (lf 11476983971)) (lf 130305886871693) (lf 69826438324327) (lf 9371900838335818137628))) (node (node (node (lf 1187973) (lf 9150539929242110165056) (lf 1187973) (lf 1187973)) (node (lf 11879702699) (lf 972878685319921696) (lf 11879702699) (lf 11879702699)) (lf 5973385289) (lf 141304358953183)) (node (node (lf 1243008891726479364) (lf 139653681234026) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953559213) (lf 1071953475719954480) (lf 12953559213) (lf 12953559213)) (lf 123710025212113) (lf 3522857)) (node (node (lf 2214846487) (lf 7969885229540465754124) (lf 2214846487) (lf 2214846487)) (lf 127007486189767) (lf 57731273498697) (lf 3252619)) (node (node (lf 125355869642884) (lf 8560081966206000955414) (lf 125355869642884) (lf 125355869642884)) (lf 7449731147) (lf 1007715) (lf 7527136367765052981292))) (node (node (node (lf 774704907479523460) (lf 9150593976835685220424) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 864788446912544912) (lf 8560262115688654241824) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711885001) (lf 17248821441)) (node (node (lf 14563860629) (lf 5682263784414951669772) (lf 14563860629) (lf 14563860629)) (node (lf 140200551866543) (lf 114361557975108) (lf 140200551866543) (lf 140200551866543)) (lf 15504023779) (lf 3178821)) (node (node (lf 12819095703) (lf 6494019607249497178132) (lf 12819095703) (lf 12819095703)) (lf 128107132035271) (lf 61030211084331) (lf 3539325)) (node (node (lf 10994736881380318609451) (lf 8560145016600784257046) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 53331750395977) (lf 958565) (lf 105565599039546))) (node (node (node (lf 113261375897744) (lf 128656551526476) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819259559) (lf 855785095410728998) (lf 12819259559) (lf 12819259559)) (lf 6241755165) (lf 3162383)) (node (node (lf 1270031589472165906) (lf 5903633720499123699724) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 141300197695665) (lf 972891881070067792) (lf 141300197695665) (lf 141300197695665)) (lf 1099008067021611234) (lf 3211601)) (node (node (lf 123705863938193) (lf 7969885233938512265236) (lf 123705863938193) (lf 123705863938193)) (lf 129206375243971) (lf 1071985919098699946) (lf 139648446742556)) (node (node (lf 26941055131661) (lf 8781587010278994346006) (lf 26941055131661) (lf 26941055131661)) (lf 1008921229322190992) (lf 2023655) (lf 1671244)))) (node (node (node (node (lf 1089541) (lf 2031736) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 6494019613846566944800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269854716052) (lf 2105533)) (node (node (lf 1812111379) (lf 139653010145376) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 101166881472560) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 140202833862863) (lf 3391773)) (node (node (lf 103914386186389) (lf 7305703363693911605260) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 1071965570347876420) (lf 55531042086981) (lf 55531042086981)) (lf 127008828350631) (lf 3457381)) (node (node (lf 15235113123) (lf 828752501456273430) (lf 15235113123) (lf 15235113123)) (lf 990906280989769868) (lf 140203773485263) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 128655746220096) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 7305766425083811184672) (lf 11745452199) (lf 11745452199)) (lf 8120901705) (lf 140204310257855)) (node (node (lf 117108525670547) (lf 936825696562053132) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956091) (lf 7969903263730184568880) (lf 69823350956091) (lf 69823350956091)) (lf 123710025113761) (lf 3326251)) (node (node (lf 4228112411) (lf 5903633724897170210836) (lf 4228112411) (lf 4228112411)) (lf 126457260597442) (lf 8121032805) (lf 3449251)) (node (node (lf 15503515811) (lf 891813891356016662) (lf 15503515811) (lf 15503515811)) (lf 14027448523) (lf 111830139851395718072385586) (lf 112161729380396))) (node (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105564995944592) (lf 828759099465662500) (lf 105564995944592) (lf 105564995944592)) (lf 14966939803) (lf 3195139)) (node (node (lf 1777815) (lf 6272559594774731063308) (lf 1777815) (lf 1777815)) (node (lf 9371810785588751483038) (lf 130854232637508) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15772475619) (lf 3342661)) (node (node (lf 53328528793629) (lf 792714902841458708) (lf 53328528793629) (lf 53328528793629)) (lf 15638012103) (lf 109412288176133265261412394) (lf 3441023)) (node (node (lf 102815948431523) (lf 936831191234412566) (lf 102815948431523) (lf 102815948431523)) (lf 12396644407632502259728) (lf 2007253) (lf 1523770))) (node (node (node (lf 5435957261) (lf 139651667968076) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 936849888703545382) (lf 16577454231) (lf 16577454231)) (lf 1810589) (lf 3326223)) (node (node (lf 10671595675) (lf 7453160222693544607756) (lf 10671595675) (lf 10671595675)) (node (lf 9445602264933327044768) (lf 999917876880851032) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1099008067021611172) (lf 3391829)) (node (node (lf 15101075617) (lf 8781587009179482718228) (lf 15101075617) (lf 15101075617)) (lf 15772246211) (lf 7315742765) (lf 9150485866255372320796)) (node (node (lf 11068532859376786292748) (lf 8781650060673777647638) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 696403) (lf 1693419988264583256) (lf 128657088397396)))) (node (node (node (node (lf 4630683653) (lf 8634031091878768312378) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 792721499911225376) (lf 4228259887) (lf 4228259887)) (lf 7986683975) (lf 1810621)) (node (node (lf 14161191059) (lf 9371999957110039068772) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 972878686393663536) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 3277089)) (node (node (lf 6936696433977169445004) (lf 909828289194442764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115941660810297348) (lf 7969930297422576746566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9076870068535266394310) (lf 3391851)) (node (node (lf 6778363941) (lf 7969759134248457289750) (lf 6778363941) (lf 6778363941)) (lf 1062970472298815628) (lf 1144045712696983758) (lf 105564659515436))) (node (node (node (lf 9887797121270329483268) (lf 7822338331533634011208) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040452263) (lf 891800691847757856) (lf 16040452263) (lf 16040452263)) (lf 12691900407449987481672) (lf 1153061708849987774)) (node (node (lf 117108525670533) (lf 101166881923120) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719070832476190) (lf 891817192172601406) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 9445746397716005191840) (lf 3162431)) (node (node (lf 6375858207) (lf 8559964871516177481748) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 128108608659657) (lf 3187075)) (node (node (lf 7046750245) (lf 1044936278686892054) (lf 7046750245) (lf 7046750245)) (lf 13893198023) (lf 2023651) (lf 123156845821996))) (node (node (node (lf 647215) (lf 116561923440716) (lf 647215) (lf 647215)) (node (lf 1532083) (lf 909828290805055524) (lf 1532083) (lf 1532083)) (lf 122060556288154) (lf 3449251)) (node (node (lf 14563942549) (lf 666609715228344332) (lf 14563942549) (lf 14563942549)) (node (lf 175926223028256) (lf 999907981276201030) (lf 175926223028256) (lf 175926223028256)) (lf 15772442787) (lf 3260743)) (node (node (lf 10625756950164884652048) (lf 891813891221798932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1663051) (lf 131407411962059) (lf 102265050841116)) (node (node (lf 129205167022243) (lf 7453376400973216923670) (lf 129205167022243) (lf 129205167022243)) (lf 123709085573321) (lf 8523800679) (lf 139650862661696))) (node (node (node (lf 1187981) (lf 9150611997831264501844) (lf 1187981) (lf 1187981)) (node (lf 1107989974287270038) (lf 1071957877524906022) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14832804045) (lf 3326229)) (node (node (lf 12550660251) (lf 6493974566855176880140) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 1071978769453793374) (lf 5033730115) (lf 5033730115)) (lf 57731273252903) (lf 3359063)) (node (node (lf 2885984291) (lf 7674539171474529533974) (lf 2885984291) (lf 2885984291)) (lf 51132727140427) (lf 15906726117) (lf 8633995046589074866204)) (node (node (lf 103915460059301) (lf 828753601236353050) (lf 103915460059301) (lf 103915460059301)) (lf 14295916691) (lf 9445854497302812229816) (lf 125359358771296))))))
set_option maxRecDepth 524288 in
private def p21002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a340774b5d89d6172a59bc38900791d4e0458b5e8e9f0ee4199420b894e057a104c20b041218823a6c2410b4d1d2e20280b08e8f13e419d474585fa0caa1c9c405105908461c98052841b084430e820c8c67090431982d68e8319a434280c48c1f183c36582de8e7f19145ae473786ae3032141c685176509ee13d85c30505198e30286628e5f0e9c5d7472d8c0a2f02394c605166d1c9e0978c1a8e4b18145d145578c0e155a2acc6070ab1155630385548aa7181c2a9440d8ba21032205c5d1081517d62e685f48c4f181431342938c120a4a14bc609052d0a5630482948bf317342fc44098ba21022314c6050c5118b6302862c89d3173c27444e58b9e1392273c5cf09cd1c8e39b872c8e071cdc38147118e8e1d1235cc7470d711a5e3a38696800f1cbc003467d8e5e19f2372c73f17c9194e39f86528d9b1cfc37246cb8d9a1b2a357c6cd0d5d1c3e388870e8dfb1c4437e471d8e521c8a38dc7290e391c5e39487168b6f1d4c2db47098ea61c6a362c6c50e111bd636286f48daf1b1436b47078e0e1c9a34fc7250d3d1b463a086d08c1f1d3c30747498e9a183a3a2c7450c1d1cae3a5860e8cb31d2430745b78e5616da003c659000d194e3298006976702645d9462b8c0a18aa5bdc5d316f5180e2e9860296cb174c5b24b678ba62d9a5a6c08b16992d6e0478b5a89e3175427844118bae1042277c5d509dd13de2ea84f689e7175427944f58baa13d220bc5d7082d104e2eb8412881f175c20744158bae10522fec5d30bf918062e986008bff174c2ff4b6d86062db25abc02716ad2ed60458bb4984b191c3104c238d3a057226ec5850c41048626e8014823f048430f811e967b193c1578b3c984316241ca4bd9826e2f6260fc14709391b0e38386c285ef185430f82f285e30bdc30b82f08dd71b143754c1d8cca1a3639f868c983702540624c19811208c46094c17842a020c12a4c158122304e14382549823061c0d646b3818e02a20d5c1870355074635981d0981f0a1c17a4c0d804e00d2605c33d07ad19d61e2852880c319d40304c0981aa0a12603c44b098930161ab803498070244600c3bb00dd2ffe5de803e97fb05ac17c466f85b6057232ac0610caa19ba5fdc37b07d92f565ea816086cf0c041b34bf981222fda373c7410dcd2fde117806e97eb020c5f9c23100dd2fc6033806d04a52fbe033825497db09042d24beb8476169233bc67700c12fa6031806904a50d9e2a8836697cf189415f4be58cde01825f1c291057d2ebe25283d6975301845d481608caf001c0308baf0cad2f8603683f096ab12941d38b548da71cbc3694bdf8312084a371c6c50dc52ef65de806097bb06240d346718ce201825aac06107ae2d5433742e18d920b825edc02d17852f6604c80c483970a440e54bd784660b5a5e9c06917a52f1e2e68bc685bb0adc16e46bd8e8e1af25eac6850d392f4e031825497a31bd4362866c979f08c412a46c98e6a1b225e6c5f51797183c39987470e891ab639486ac8cc3198437e4bc987e612aa5e3c5d90be91cd639b87348def1d1c37b462b8bc2122431547518ea61d445c84bc5877a01ba5ddc07f17752f0e0c381a68d6701845d786b28d631cfc35846a78e5e1a9a333c7410ccd198e331862a978317343318b90977f1d043594bbd8cde1cfc3324bbb8046013a339c67300c12ee6030832b0ce61b7639786dc976f026432d4bb5804e2d7a349c3b700dd196e32d80608d0b1cbc342465b8cb619d2340c73f0d011a1e39286928cb7196c34380c4976704d40624bb18a7e06b2347c7410d1d1b6639f86d8975f1d043384bad85ce0b5a5d4cba90d311aa634387250d511aae34d867b8e8219ea32ec65d0d552eae3aa871f8e8e1c7a0d7c23903c906a60d4800b035d2ea639f866e974f08f45d2c18703752e8e2ec8629166a17ca5d0c00d0026069a3a1c6290cc71d4433187430c1d2cde2ec8b36973f01ac16b4b9d8bae11fc2074b9b8322064c2e546618cc21cea5c8c5d91721197e39a865f0d920b7232ac6550dda0f4a5ccc15305ae2e5e036849c972b17a42e9864d051217fa5c9c15b05bd2e46302862a8bef17342fb472d8e5a16da37cc7370df12e3e2f2863c971b05c426246ff8ea61bfa152c2a3054a09940f14b8b890601140b781249713065c11d81e2969316e45a44b87856218825c2c23903c12e0e11b81e2970316045bfc47506e20e525bec4a907e71cd439b870c87d30fa403383f296f719142fe4b798ba210bc1fb840896ef0a8c153818916eb08e40f146038c96180a5b9c2ab054d1afe39f86be8a2f172c28b833a96e319245b7c2af0c411c563928686831b183c38a87370e91062e0c5818d0b952db61df833296d70f240374b6988f60e6a5b3c64d0c052d962f3860096c70e8c1ea4b6188f60e7a5afc35b00692d762e985e50bfd2d6e25b8b5987760fc25abc08900692d5639f86ec96a708d42d344b5896a12bc3104b4d87722d325a8c3b906a20cd25a7c3b906a20cca5a6c35107e11b1e30782dd0e8a1d1c3634b4b8b762d261588b47890618825a2c23b03c92d0e0c781e0968317342fa84e7167f1ccc389c7470e252cf62c4847b0c412cee04f80a702452ce61ef83e700dd2cde2fa8629166b1cc4599c7530ea12cc621a843110f12cbe2e6853b087a17e21ffc3fd07fe00522f9c5cd0be5) (ReplayFast.packedGroup 6 0xa7422e4da381fa117a6d0c61d0c36367e07e845d0b920a9a6cec06500ce078c00983789b370f2411d806e9a1f05c46874d9981fa35fa6cbc25f04f935662208d589b2b0b1c5f34d93801e00240d64d9189a215fc2784d8f8b920a025e1c0271785349e0c18d269b1b191c31f4d8b805a0302547caeb160215445474d899b12226c2bc886e9b1315d42b9886a9b0f11e420848ab8bc617742f088aa9b0b17bc267851e9b07022412a4b6b80fe2daa6c0c02306b63492627c07f189d35fe1fd845c994f05346534d7d85fe0df41b04d2d8a1a34b25c1c18f170535ee010834b09c60c722d0c75d033e1da22cfc59f00da16826bcc1db041d35de0b582b10c920bd26bac5bf0b7217145cd8d73846206ea6b8c57909c934662ed84c91a3217d26b7c483025135b63138b350bed309e00c8c2687ab1bd41ea465f8cbe17e201dc07300751d0600c8095025e1d046b24d6b95fe2ba42a88a8c9ad304f4062411b823618826b2c10d1ac9359e100804e9acb01cc01e40b18032042c0584d638cfa1a4260ec01f1839309e0868c26975f00640398bae9ac3171420a4d5f83e600fa61ac4cf09dd0bbe1778c349abb17742fb4d5b8ea22f1a175c2eb187535661fd8ca89aaf04bc0b04d5581fa097c15145b38b6614126a9c4cb0ae6139a6a8c4cf09e1353e2a585490d4b133c27a45278dce1a92291c5270b7e148a5d7c10d175d35361fd84730829352e2ec86269a930dc42b34d478b1201341cf4d45856e2e426a1c30106c12ebe01e8baf016133fe23284aa96f717945bd48f98af623e2144c5e9051233fa6a0c5870c4134fe1fb84089a7b150c0d64d3b95be140c57f4cb7856632da69cc4cf0a4934de2e285c9033134d612f82ab0545307603b813902162cdc60e8d2a9a6711dc0944d31801a004c1ff84129a5f0e8c1be836106361b4c3744d2d878e0cd2695c097021603ba5f3c5ed0c792d1e1568b46827f04fc1168be69a530c2c2e54d27844606ca692c07f0069348e01684f498eb31d42fc4d21822e329a68fc3c30abe0c2c1bc4d1d86be117a68dc16f1a1d32e61548cb89a331ccc38984e49a2f0aa43104d158bd618ea689c5db0be534362bc8d0c96df193c5b74d1189961392687c47d098133c62f682c719e13436189853509c9342e0a28cc89a1317642f94cad88ca32b2683c61d0c360494091802900a534161b8839c99f3133c67c4d0389a207542b44c9f8886327a680c5e719ff19342fe4cfd951e24940f78aa299f711342ff4cf98a7e13ba486c1f3121923e60cf84e891e733e447c837d11e533e61c1838513ad332e66584aa85f305dc17c4cf78dfa102267ac46b18cd0e6e241839a990302ac6404cf38882103a640c4650b9a10e43a486590dfa3202678c6490c7d33be395871709c933b60b582f499d719842054ca199421022674c237031e06ea673c231174916ce2d585b3084933960ca81970b95184630b861104ca338e2e58197054d338624e8cdf80c60fba66ec08303fa014a66dc5df0c5133660a2806e99af023466ac14700dd334e1e3833899a306240f04ccf924a00644b147518ea21cc259fcb3f0be933361c1837d11bd1a1e2a883628cd71a1c335803c99971c3c3a4474b803e1d2a664c23900dd331e2c08568998b025404c88ce9987191c31d4cc18bde172a65fc21b02fe07b40e64cbd876613ec1954cbb80da019c0dd800b0069095e041805284a3095c032825099730b0412f82a0996f120c0268128996b205c659c537101532c665882f898cb0ad46324cb198061312657c3f7085a102a656c3f719591d6e387875a995b10b4315840b0df21d5a655c64d0c4132a623c840e994f026c0814ca587f6103a651c3c90b4d328637e8748993f11cc20b4c9d8dee1c4c27285b30811326e15b8296993303f40934c9788ea1764268837108b6159c2c684850c4d3256395871d0ab1324e242845c990f10c4643840a992313442b34c8f82e20bd2646c47506e2116a645c477191303f422e4c878dfa1cec2fb4c858bb217da641c6d10ddd320639a840b0b5a17da63fc4d509a6005263ec439081602ac094839f02aa0f342564c7b87f6116a63cc5c108b531de155862098eb1b2416f416f82de05940374c738862319a638c2b505bd31be0ed856898db2f2c2f94c6b83b60a82634c18903c5319e5e585f698cb055417a4c638e6a17da630c4cb0ab1317e1d786e498bb02040374c5b8012069a60dc47508c100ee0ae8c1b0075316633386da9227088411689128d0300640398c570e4e1a043324c57821a00ea62ac4d70acd314e03a8385003a00fa628c47d0251313e011805082930ef42d140a1829202840814c4d8b120e72261c44b097b130c30a84bc989708cc1294c498076306c0af4b6796ce180c0bc4c4782760312622c077003a0e2401f4bc18afe2f02053c103014e116a621c02706ba00d2620c25300da0fb2090c4df024130fe1dd849c987b0c1c18285ca83a3089414881d084230eec1ac83f0840f081c1084c3b8122095261cc3a70dc930de0a7806e986b0bac3104c338dea0f5a618c5810ad930be26884ee985b08d41274c038466054c6014c2b82a62daa614c4a707a1309e0af803d1837199c34d4639879218e2138c27704e2172a5b5c24116d52f961e28338978313442b64baf8cfa19a25d1c3c5066518e631c874c96bf)) (q (ReplayFast.packedGroup 6 0x1ea412387dc81bf18443f480de9903102c7198cca8c6b0a2c30040df8c6a037a3fdce4308c118d615680fd0c6a161412f8da681bf184414582ad01fa38ac308825f0bd239343098d070bfe037c69147e9859a3882308c817055a03f471886108fcf119c23287e68c231fa470f82ad01fa18443fd84771c5612146d481950ff232046d487f908ca10e46654d07855a0a9468387f180ce12723f4ce1f0c22200c30387f10fd211ac3fd819518e5394638887550c4d32060aa8c81024522c630286071161393e1e083789c9b0a9c151823919fd392e23588669c5703f423b8e2b08bd3926233885e9c8f133c2794d23855a348a639c5dd18e5380e242863e96fb2df42fb4d238c6a2ddc5ba84f50016186c040c123024e02040294cc18baa133c6604b47910a15dc3dd46358b8e13545ba4611968e120c2c282ad01fa380c7238635054617242e3826708c218440248d23024d391e15680fd1c060a942418585093a37861dd836907292116422842d086a391a43dce3f0541213e0cc81dd00dd21164228de1109d211643d84371089213e217884e9c8f10cc4254e4587820f0c2f24e1f8902387a721c3c109393906299880e979717345e54b139c7e0a8a588cb131622129c51e4b138946128451c4b0f94762c3c2528b129c7f099413380149c3f0fec70f462f845e078a308c0fd168e0db4317861100292e261508b890b9538f632482c30c7d38ee2ea826509aa172a3e4c8af0aee1f320cac1950f9138e61e788529c6f14f43004e35890202ec22284169c1302ec7044e0f8582383a292c5250a420f1c19942a580d2054c1524cf98b0a33e25a3c5d50b0a2d1a710c5e904be0ab47104d9d81fa38c262ec477024e048c6ce836918b938ce0558155024538c612f82cd054538be2278b649b87179c24180fd10b20db41b4845d17062fac2e28dc29c5b133c29584f29c5711dc42c80dd1c0716147014e2185422e0c7104e298b0a13d23e4c86f0afa1f22713c46908ce1dfa2f2c6450bc9389644d857b0f91388e05d8416821f11a40874e218516365a70fc0bb0829136e2f784db0b9520264068cdb101138765c182a096eb0a9c5ba82a298cf17346334e1b879e12a2636c5cd18d938662e382a09c2f2f242fb4e1588e632923b3c44508211d963b287e908de1d9a3b2c46708d21d923b4c7eb08de1da2709c47307f600b420a4cdb8b1e0dcc5d58cda9c23174c12f85e90b9533fe67f81e29c1f0a1c6cb4b3f8ae62cfc6884e0d8af61c4267bcd110e3333dc38c4e0b8e0e1b82704c16b025133fe26a8cfe99430c5c6504da18b1e177c3134c89833e2d02320c61b1b4232241e186409c0f0b2c6644531865214c421b8e0685a303fc168845d0b8218fa703c5f70e721c6c2824dcf854617dc15a8dcf0e61371e266858f1b8d381624486629c070ab423a80fd08ba17142e48da796ee13d26d2c25f0bde0a023adc4890eb532862e88ca09b3f0ab407e8da482d301140b481248bcb179431d40578056015a694c177097d216623b82ad1b3d1ece1848d288aa715cc3d94373899a163c2a941958aee15d43d140dd90b2369c6ce8b8319120ab407e812506e6005422e8127032a170406580dd0501369622e88698b7618823e0c2a904be0b0415147b58f8215ec2bc87b48f831f042be88688f6715dc2ba87b290b3003c0088da48ef31dec42c877908ce1e1242cc46908de21623bdc46b08ca11b43bd4e0180560142307c15b0c1d36de64e8db69bff100c080845c9bfb0edc1bc4dfb859a37e62f6863e9bef122466544e78bc2198a0c6c18d09cd37d62f385289be70ffc2074df19ba21c926f7c5d918c537b61578caa9a9f353c27b4d798bba35e26f5c23902960b5a6f4c08b00690f8e1f1806e9bcf174c325862085c30b842fb4c618ae6318263ec4830e661cec37b870f18f937963238d149bc717ac2944dbd9b7a1d5a6f0c43b1099377e04783f09b7718146dd4ddd8a7a30d26edc2cb04fd376654e8a1b094a2a826ebc167051a0bd26eac58f1121374e2c788829ba3163c4074dcf966618aa6e6c07d0ca9372e00681ac849b093410b4cab8ba632aa6e4c7510bed371e19485049b8b12242554cff831213d23adc62b0eb633fa5bcc31516f1370e29485210a820cca643c5dd190d370631588148eb31c743ac86289b7f069427a4dbd8e6a2f1a3fdc5cd0ba21fea6ddc7110e662f1a6dcc6050e2236de3998d089b6b08bc12a4db38e6617ca6d8c5cf1929043e0ad810e9b5f063c11b81e89b5b06240d64c958c0e15cc2658c949b5718142ec8c6697972f2c2fc47d58c12181c3ea4da98c0a181c40a4d79886a319a68cc80b0ae6204a624c0731891325e2c08c9683a304dc0e8452d8a5a3462613c073184d34be17f8d2e99c30eec6704be3844a2f8a6afc5831af102c604b80b08037006c6af40f3827203ca682c4751a092cde03b8b3698af006462b41cb844a072a397c07b0e5d0d9e1d583668e5317343944cf388f233ca6d1c4771b4536662398d989afb0e8c6be4d65803235926a3c4831a8d340e2c18d02995f11946574207810a081a602c089180936563248d94992315fc6484d758a1635d2692c0231a492e262b08b88971f19145c74b43846e2d0a6cecd9d1b4e014a644c37900260c2464481e69b4f002c0068da583c601b41bc46418c36184c31d86410b82) (ReplayFast.packedGroup 6 0x3832644c64708e23222650c5eb0b3a18f264fcd250419325611a8cd69917110c6944c8989261302255c15b08d212aa3a8c7511a11093610b8215049607a2021c0430499321e063828080a701fc0294c818b8e16fc13f403b803204c401d451b8a36172a630c2b102e2314262ec15305ad316e2338754989b13540d184f0824f03ec0598126980f03e4359c0b30d652e460768b9083eb07240fa4a818176327a412c6090c0e209252ac61702512436540890d14a90a8e0a982a29723071c64d4b8b856e0a525bbc46509591bf607d86fc849f01b4033824e966f007459b4b758b8e13ba59ac00f18b52b0e2e68db8945f08e40f448b18aa20732450c5c509e9227e11e81ba81eb03d40918143015122761b68394910f11dc443488995862bdc3128afa910f100c07d88871c9e1182443c47708ba03ec00a488181ee117243ec5ef10ae172a43ac2810146172a438c06500c60b5a3fac7f515e1215e130826300290fae1dd83ea909f08fc0dd46298bb218a240ac5d91ad9200e23383cf09591fde24287208feb2bd43128ac08fcf121431647cb81c6047a1cdc04d07351f262e4827c8f8b05b425e47b995862a7c16d8a2e85270adc149475b82a209ea3acc47701ee11823a4c857079e21da04ec09d013e172a396c48318991c8623b845a8dfb100c22e46f98b9a10c467a46b18fde18de1e787e48c5b36f46a545538d621a62248c58308fa2dba1eecc8b1b460a96200837883bb10dc3f24165819e10ac12f8081055a03f40b28b8b054e0a8c1ee8e0682cb0ab407e82a716ea05940ee863682cb020415682a502ca12f2206c4cb1a190fd60e383f482d303f423040cf819e05a4040847d1c450fd61af855882d3033c221808081bb193c0b882ad0582303a067c25f0fd20374040847d055a03f406782a316ea0a9c15a8197038e2e0c40c88130bb205a43ac85f90b1a374429585ef0a410f9630286071111037612f80dc85a31ae40fc40dd819e10342a982d1111622c406e887107ee11ac1f240dd855a03f41538b83038e2dd40cb801305460ad4445808108fa0374242849106f211841fa85c1116618b42c6858f114e21d4290846b0a562cd2206c6fd115a222c040847d055a03f415182a7038e08e431b849502ca322c6d18123024a0fd41af838b0156318439086f9081a0c5426188548c830ab407e864105451bf6710864185920b2c31bc2ad010203f45c5806f06d212446d1458b862614e447c449b82da13121f2c887194221c2168c2ad010211f42c58de6859f0f8460340df87ca0f7403740cf8102191c156847d01fa124c15182d11b46367c16786411716126c0374081810236c404080cf01be18dc44e84350dfa1194396887c8dfb1bf4396c25f0f911bf612f86370102037c43e83f719b6227c067889d055a03f423b82a3056a1d6c7198c868c6f097c66d872d0c6e1f24232808101be0ab421a888101fa17646e746378f92037c040872d086a336c15680fd08ee0a8c15a86370aee1ee43e28cad1c661d6a31bc2ad01fa0a8c16582c9056a336c71583f5054e11dc06f80810e5a10d42e686070e9236ac37e840b0156048c62e81550c6e368a3aac5cd1af11cb606f8d9d0103097c040472b817614de24084148103020440180810f4e1cac39685d90a6d1cb60408cdb100d1cae0408ce28a6f132c2b985368e3b01ec32a46758bb23722315c62b1bde1d5a273c4650ff105a639987310e3e2ccc6308b9106be121422f40818f92139c3118081055a03f423b8e2b054617042e282b505920b2c0b487a5086a1d6c7198da682d30ab407e82a71706071c15182b508ee15ec38e84650fce1fdc0b4848900de18b41b4858d0b1e117c33a87f48e3b188c30285cf0e221cac39687550e3a12146e08d1d18c1139e3e484e68c6f1214665408181fa18dc04047c981fa18de15682a30bae0fec6cc8e2b0c6e1f2229bc5371911139e66d88150102336c446843908ca0ab407e82a7038e11dc2e686070ae6196464a86f906be11846d183f5090a3202040c0cf01be228406788950102336c2e48e2a810303f41568b7500160a8c15a80cf19b6370c23284771166139c04080ab1959139e0678cdb0f960ab407e82a3054e2dd4459819717060ad45bb84770b9e05a4165884f06d2368c24284e68f9715ec2b987ca9b87033c4454db181be223a6cec0cf1141342e366866499c7033c44a4cdb855a36725d5c25f1c3a365a5a3c0491add20266ea8896819f033c40246e9800e0ebc37483608c5b15545d5862c8fd338942bb85730f851f863738d7c8eb31d642aac4cb0aa9033e3f480cf1c611f266718b74819f11dc07e87e9055a1f842e085c9054e2e0c3e482a5093a37841458e050502034c06781228f930ab407e87e90fc217241fd847702d20a8c15a82a7038e037c22f835f1b860da468581230156204c3e4880908ee03f422f80ab0f920d7c66d84651b611f263e48cad168d38c623b80fd055a38ac2e085c916ea0a9c0058b8301020a2c066828081bb11dc07e80dd08bd38ae23b80fd055a322c23082a51c8538162e08613051617fa6d5c8810bc238126d3ccad0f55336e3fe87f719b61fd23f0c0fd055a306c6458369054a127224dc49b06d2117a1f1c3db07c51ed618a87e08aa7154c3da4d23987a0cea59ac31719ed18a62fb8b350c51341e2e68daa8c23))) (q (q (ReplayFast.packedGroup 6 0x7ec0a088d1066a2354095822900c21a7c0a188cd02a223a42528161028b018c03482d905b6095446c4143866a23540be88e517b204ac11486730d4e06cc001865a828305f44728bd9066a235409581430282051435488cc97b301ec74e41fb89f22cf4470817d11ca3a6c4688bd906ae0d5447588df11ce129c59e88e11bde05f4472833511aa04ac03488e312e60bfc1e886f10dde1bb436986e70dca35ec1b18223043a234c2a688d711b206240fd81e297b32cf4470806b06712cf617588cd01ae0bac466815111d2106c47346a991ba3314114865a85d7108474c417d866a2354031817d11d606fc4698c0d06b20d4447388e10836108435488e882fb3a6c468833511aa22d417588d9043a01e40be42eb86b601ac031806904a630ec1f88b3d1c1905f61ad817d11d20bac75c417d82fa1aa60a888cc82fb0534467815311ba2f64354817c85d70ec460a88e082fb0cd446a8bb511a605f41ad8069036606f427c88db11b20bac61d8d1d0a913ae609580610e2a3a3c4668eb511d2054c0a688dd17b2233a75ac41d1d313a0e07488e6982b0ed41d688ed11c60c0c6964c1399ca07a2600c0791d390cd674183351826143c28988ed11c23a6c46880691d6a239460088dd1d7201e446d8c1511b13ad603d8eb911ba054c75a4c13836e23ac60988d90386234c60cc027035a133c702433580c601a45d281bb11a6002c0098035066a23ac1aec1c311b6306446c433586ba0cd4473842111c13ae6095822d0766108c474814d198a196a75bc1fb04a5304e04482311826236a600c23d18023ad621188e896a30d444808b509d6704bc466813104ea237219ac3570a2632ec19a4eb1811201ba757c131043e1b92755c2250ce52fe610e822311b22fe446b4e9386062d3a6ebc07d067e1bc46eb4e839d1e23320c8c3451d31063e0c78187041a23941d281eb1d36234403d8eab055e085430d812903220b9446d4191831e235c0c8817b001e23741508e93044a040c3388e83119d3ab61d488ec9d57063c0c38bcf04193aa64698ea783862362751c067011223647518ea586ae070c4754ea380260cca750c07d07ad3a4e098813b1d253a7e13588da9d3b234474dc0e511b53a664738e9781d2236a74ac45711c53a4e46680d111a13a46468812d026623a422b88ce9d1f035446d4e8d931a12844c8488188ee2202745c483072925ce7458973070a2392745c38906fa238a65ec2fd197930462ea8c109d130e94253834507ad3a1e00683349d0b025432d4e83977e072a740c37d1bae154473fc6ef0dce0d8a6ebc37d1bad39f61e3833a9cf72f441e94391810a0e441f540a5814a040a423c4e3108d39e6145827a90b711b4237885a8b4b16946c246f98bba1be273bc3f70862102a73ac2250cb5183e234860e9ce7234c27188de9ce304240af4e6f8dba0caa5b9c6070aea11bc388487b85562c4c0eb887a962700540808b1284cf076c133810116e536fe2c38dbe9cdb085404180509cd713540d18e289cd311a43884e67862e3412732c3c30e991ed63da87ea8f4f1ffc0cf87a69cc705c425f4e618d9e0c7a72fc6671ac9397636c86ce899313246774db1803e36c272dc5ef050936ce2c184d70ad12e2614f84551711329e2ca8568813b027400a4c1b9836329c22d4c9d993a36ca72cc5cb04de14a272bc1d716e532561e48c949cab16542f24db786e2368a29ac31108d615e429a8db6854705341514e4d8bd6165429049f9874a0ea455a40538046014a47ece4d13f223f2729c58509ed027e04d809f08b9393608688fc8f9317043e44e438b3e168c1e4863e9c6708ec0f44e319c62299c55181bd14f938c671881c3037e29b2718ca570382294a715c47f082d38962e8846d0e21388e3a78901801a00d247ec901020e23f2710c341080a1dca4fcc10b13f1387667281e09c2f052c14e80a6986730cc3514b8599ca2e125d4c21f175125f6098897c9c1b018c03583ec9c170ea41d9892c97ab04bc5ea80c49c0f1b5c3364e05804e06b40d38b118b0e13ba105c07b04152c3e5888b0e9c07133c29e84f0979f02245e74def877e0c0c19d4b53846a2fbc5a94d759aea339c27a4c29868a30a22c8ce0b0b21379e1da83a9095136762bf8d9c9bc30dc460d4ddd88e2124c22e46618cc235726ebc3a307a537563098ddc9b9f10d43154dc98bb6163c313430b8b8a1174230830b1c9d32ae2c08caa82cf059c16282f09b870ddc22d4dc1850e05ac1784dbd8b9a11bc6dd4c858862352c642411d8a0613f4570411b823a046a5d6c145175936e630183f09af70df46bd4d2384d209b46914c018116054c600419783ca07840cb85669b630bf41a08dab880a0c6a6d3c359011612cc1f54beb8ac62faa6cec4d10ad135fe2398d7e9b330ad47014d798cba06ca1fcc09507f2109a6b6c56306f11d9e24080bb0ecd10961fb84249ac3119421c8e169abf111470a4ceb99d617ca6a5c7330dee34fa635c2ab18d534a62c38d6109e931be2c18c6e9a3b19346eb4be3826e2f8a396c04d0e5905a623b81688aab15cc2aa4d0f8c9e343a688c5891b7d34162b98d1096d7054c5b54cf58556357a00dc0750035338e2c08d0498af01cc62b46fd88ee1bf2626c5871899209630288248a2f17a4325828b19f50e6661e8516872f0e6430d83969997101418f4cad8b9e) (ReplayFast.packedGroup 6 0x3cc47283bd036503ce02d818f09f2053c470814111da05f4475812b074a0d1c129823f00de0f0c0c888e30de20c04737405b831e13e40a788e1028223b40be88eb00b622d4044808b11b223941d28347028a23540e188d311b6009c0c38269002a03cc17d830911be0cac47186dd1bad05160be814511d5063e0be88eb031e23540df814580ca019c0a241bf829e23840be88eb031e235427f814111da3a6c468812b04a606fc46c425391aa05f40e088ea849f053c470814111da05f44758e9b11a204ac0dfc237046a146412a88e500de238c16c8bd9074a0d1c1e4830111d20cac09984a50dbe1a7c0b0418f829e23840a088ed1d362344095823f19d2213c5d28eb311ae002c46981bf00de00d41de833d031e3a6c468814111da0ef447283c911d212945ec83a107ae2d54379821b0d3e23640b082d9049d06fe0be88eb01123a9a0a7c14f028223b40df83c700660ce20a7c17d11d605044768bc511b214740a741bf828223b45e288d9078e05f4475812b036701bc11f814f838223520a0c17d11d6016c0a084f909fa13ec46a88e119d2235c0a788e517b20ea40df88d3004e061c5d2801500ca0bec18181b311be238c19e8e80837f05f4475814109f6238427e88d509f206fc0328ea3037506fe0be88eb028213e427d88e1029e239427e88d519d2235c74d88d1025606cc19e835511be239c2538973077e2fcc75341b3806a32ec743414f81162d420a0c14f11ca050447083b302fa23ac46f834305fa0cac370865d03662354045817d11d6349c0e081bf11ae2364469822f1d6d06ce129814111c20ecc0be88eb11be0d0c17e832b0dc63a6c4688ce911ae089c75986771802236467381b284a705040be858d00b6148c1298027030e005426c85ef0a3d094e2c6817d0282148c475835d11a506ce0be88eb029e2394469814111c20ecc46f834305fa0cac36d8bbf011604ac46b8ea902fe2fcc11883b711c6094c0f587e0829f3a640a088e102fa23ac1a38bd907663a6c4688e890de21bd436e832b0602106c47188e91d220f040a78676828305f447581b307720efc47288e305d623640a0832f16ae237c1cb8ccd1c8e39cc1a58840828306cc0be88eb0772239474d88d1078a23a42528891097a0d540a08cbb11a90bae0d9824300ce01b40be88eb0382070c46a88d3069e0cbc60641b382fa23ac02d81b311b207040e188d511a6009c0c38015060e38120d9c17d11d6053c74d88d1025602245fb8eb117e6235c11988d5030623740a0813106a223940d98bd90d4e33120bece8f119a05f417588e082fb0d5c0be88db1d1e233420e8e828a370d5c2898cbb067105f60be88e88a330f0c59e448f874a0cfc3a241919d3623441d283c911d206442528ea0869f23640dd81870d510b5e26884f484ef160c10b42378122240202dc27711c20b5c467805b07620eac74a88e880b7016c46a834f11d209dc47085191802123c46c8235045e23b446b85031a4e149c2b0405b869e23a428d823711ae08fc476805b046223646008e8f119a08f446e813b0cee1bac2b0c2d7119e09dc470845706ce238a28dc34f11d2123c28cce8f119a016c0498e9b11a204bc32d4515811601ba247c12b00e22f6403783bb11c90d3e74788cd04ee108c47042e58ac638ca16bc0ed1d1e098c20180a884ef09dc1e288e91d1e23341d0813d077223945ec809300b6196a13bc01106660b5c34586f5067a3a6c1a8835511a2239446f88e7094e305428c88d904ee2f1475642d79d1e233416b812f1d390b5e74788cd0126031213bce8f119a016c049801105ae08d41188233045e23b446a88dd11ae04ec13b867317b22394199834f11d613f4693865d0d12311a16bc12b1d6109de35387471a4d051609581c1028908ae1bc847508b9016e11588ed00b622d41318277080603ca13bc05b0432003c0dd422b845a237474f805a81e7145428d405b843204ac46a821d11b23ac446a8bf911ca088c46b821d11b208a446e822b11da016c10c8093001e04ac45a83c911d2123c0798bad05ae07a413188d105b20b942b084a510ea09dc5ea88cc81e708ac47683c311c60f244748bf911ca088c46b822911ba024c147829d119e03cc34a86eb1afa237a247c22b11da0f244748bf911ca088c46b822911ba017c02e82190126003c311859703d20a3c14e88cf01e61a54362848f094a3a725fcc22b11da04ac1de8bf892e70ea41e688e312e630542a882ff1cfd34760998b54998b0ea411686728a332f6428c8e8911c1146619e85190e5e23a228cc35706060cf42538bd9116a3a841ec83a906f623b468f8ea508a6234c73e85190316381260acbd9079a238c4b983a307a12f161e3812b167b08d47584901846a2f12458c4551cb11f8611388b08d53070c469417d974600340be88eb0ea6003460288d91d36234403c830311c6237c472897307463a5c47384a706920cd61e881fb8fc21bba0becba30606237c0be839712e623941a5884282fb2e8c0458900829f04ac10c8221028b3ac446c4141837e07044698b5711b104ae095817d11ca236c07488e70692237a095c17d11ca04ac1d188e3167a23840a088e702870d545b6414182fa239409583a711d2054c46e8151119a051c468814d198a2f64253814517a904ae09588dd029e054c4668eb511d104ae0be88e517b2)) (q (ReplayFast.packedGroup 6 0x2f1c40b469f80f21b54369869f0de205841eb813113a126564d589a9134a26b449c89a713f201ec098801f05fa10143728e60931f01e416d89c913a226cc64183d6927723cc0138187130a06b442784e11ae600cc621851b06b60cf449d80e5131a260c49b898b131e26544c4807d003e0bf420283d719060c7a49dc9b9134601f449d86d30de20f5c4e0493b936e26d44dd899d12752716202801f063d26ce49e89c51396270c4cec01f05fa332a4c2c18711e606ec10c884f113e33a46b980331886146c1ad833d01b603340708e07136e26144d9899d13de26ac4e483b300f204c45d449b393660b6c4d1499d80f60e9461989d1138626744e683d705fa1bb474086e5138e115c4bd4c3380f604c461981609c0f0cf4703841b136d347603d8d1c9c0f27ac4c789cb00f604c45aa48f3804e23ca6f9c4851be6128c7464df39be627aa4efc9ab1306129c4d649179b5e084a379c6f300ee01ec47746f39b760f4437886f30dba1a7c195891713a623d462989de9be712944c74ca18c8e32826edc5cb13cf100c4f34dd7912a26ea6e6c8951395279e200801491ef061c60c48f3830e2ec2469c8f311a623dc1c489e69b7719a433686dd0dea0cac1e889e3094e262a6cfc9b113520d0c4d34d8f85b6272a500c4311059245e5598a211402245c2538a549b0b1e6c2ba87809af7061c6c281ac963b0e941d483a3163935b62108ab49ac7358c21082db1561358e4e48421160d0f5e1d483d69ac304ec73a4d4983d62f0a6a1c027035935062a1835c8bbf191c6c684bf0bbe12ea637c307078631ba4fdc02b035922565988895085a222a4c3c88f0912228a111c183044607324bec58309be07642b4497b92f604d4097813b13f525ee4bd812d026e261a4bdc97d12f5202640488929a570f0c6b64d2798b231121e9c33d07a50a6e0a5829b01493436031806b07e133de16182a905410276012809c8f57067c3d5411d9602047453e4ced88621ff2459c3a91b99126e30d86130935229e45388b28e1715ec2bc87b68b6716cc38584a899bf17b42498d8c91a323442944cd98c3e335e30e839e99ab18fc3878485095533362ca8c54998b021c6064cbd8a7e3542364c2b70d9132c6442857510bd32765318a9f037a29e264ac4cf07351b2616f86c9178d324e0dd8ce904620832645cc8b09dd323e2ba87ee8183004400680c0991731fc0d284f69407280c1488a8698f7147411e8bf898ef03544c74c7380e600fa471c5c711c5311e30f861d09ea0b5c185422985b6270a112c229044a29aa60dcd1f08b519d615b86748b7b03b464940bd8b8616f42e48c12816b02d405e801494ab04b460d48eb89ae23aa2efc08f14a9141e2ef850696a301ec74441f58aee07d2004c00f0011010e158804282cb13840b240cf89c2033a4eac3ab1a851a9e32789d48987193c5a843e787ce130a257c28b0d4d0e462578390985b02446164c3d89ae39325f5c3c317d5059e1438166915717c445547098c8e1c2261cc47318f5221e2e88c7290eb098c43a424d855e09322b9c57319ed14c62ee8530801300244434c2f890237ca44ec47511390b3e23d82ce89b7098426d4c2388ee367a058cd2b1ac602c260dc0731ce130561188cd6980306ec10c865a85d3184c1ca42e385c60ba43104343868632f25fcc5c11b1d2fce23d858507c20e525eccbb515dd2f362338317087232722d7c7130b9a119c68685790b5e1c42179c64905e52f260d984f487f32f246ae40af87ee177421c84650bee358439987310e761bdc37f870f1cee34fc21383f90952007c09780af00f619f46114b5996b20eec031849c978b1b8c24748cd856223320ccc1b703311366327847d056232c426c4b8d88fa2e325d6c5cd1b752d4623e8e629683162463b4b3d8baa350252ac3bd0321275623c8c8a8a6b10ec29a48ad8a8238ba144c53d0511229e453858f115925ce23a858506da0e72480c3bd07e1141e266858f0a0d23b60cf880a91d7165462a856f0b062d0a474c57d1cd1239e2b685670476169a472c1df0331238e13f8281047a03ca179c2f30c7d23862e68bcc91bf0b0c1798e3c85af15fc16b48dd874a0f4a46dc01d0636381c01e48d9886a357246bc4671c352356097815e84a70fec1b88c1b0829080626882eb0b0a0b5c67181890056080412947098bd6125c2cd863a8b67178c37f87090b650bce32482f505e6325431e414f875e053a469c8f313a907be01b81ef1219234661e8332919f193c68b48cd850e33b245ac5eb0c7d1aae10586ab0e9521060358cde8cb319642d784e48e8f160c6f640298052014224ac49511011d162c08d488d8b10e4636466b803a01cc084866b01dd1aa663f84f28d4f113c2f486008d2b032412f8dda8d0f16bc5a046778c2a0e7a32ec2b30245158623c84c4898705d426145278b522f2a291c3c119a9147e309861d05e514762e085c904fd1466427856889b3193c1588c8e8737161c27a435d8afe30ba1a7c3f7062e11ac204434782a61272183c58303b615b2175c3711861094e0278065010a2e040f1424f810a013a0dfc589073506ce2e385bf04f906461208cd8831f185452a417d80f630e20a7c2ff0d0d05162cf85a7078615b20a0c33d16d904ae2598b5881e72e6c0dd405b831e13e402d80f3049e2362079c05b028223b40be88eb0256) (q (ReplayFast.packedGroup 6 0x340c2c382b3042604545038895191213aa191c3a90cb6024c70a8d8a8183026c00a8e1501810c262e5830901390af61398027030e2ec415e431f962e0e2449842bd84e6146c1ad80e501c206c406d80330186009c0c38d730376227c4278c7b15ea0af457d807d01c20afc18f845708422c9a18fc07d018625ec18f83a515c50c7e32d80990842284215fc0e1018632041868b1d002a024c04d897b0cb50af66b68aba8543159c48b429180f62882139c0e501c200cc061818711ee227c14842298f9a091c41d41b181c60392088c3a90442164a072c0330186061c13681bb113e01940728c4301d20a42072c2bf0066061c013826d1ae6227c42781bb03622e3c5f386470c2a105c08882a1027633a430981a70c2e084c31181ad09c2086419e822901ca10844b840e58276025406286830d121b4433d86c3057a09cc55782db15ae03945214273880a007c3a58273064108a60dd806d00ca213c18f8b25163225e41f782fd012a007c1bd822901890a8644a8b14822304440c3826d113e213c0d88be70c2a105c3238b8f11290446088818704da35cc44f884f03622f9c3098027037600cc0d38623035a086415082bf15662c2409d80c50d121b0c15e82db15ba039452342bf84da009c0c381bb00ca01b444f80330186304439b8d2305210a8604980951916146c4b74111830e09b46b98ce9113e213c0d88be70c26009c0dd8065006617b40d386170426185420b86470c862e3c08881ad00d20c8c4f3889505422ecc15f813b018a024c04a8c7f002a250422b830c857f259450687271476044c0bc42a18066061c1368d7319d2227c01381ad0362213c5c785ed0c862f9c3098647034e185420b861704262254270833d0d061a3c37386d105422c144b28a9105fa025400f8367063a2c341bd8457189e2834082813501dd0a8634586e30d121b0c34186e70d0a00cc0c3826d1ae633a40dd889f004e06c4311884f171e17b43218be70c8e185420b889513ce0ecc10c813b057a0afc150834307262a1c501836708ae2ada1c9c033027609b40d885ed004e061c0d6889f19d2030c16d839305222a2c5ec807d1d550e4e0138c1101ca09a45ae8a4e85432ab416d8ad101ca29020d8c1b1030e09b44278ce9004e06b46ce84ea838b0aac15041b18362061c136884f19d2009c0dd81ad1b3a1384036889f1ae600cc19e81c506b6146c2108b23156a25c45858a93162e01f404a8405003e04ec6b080c5163a1a0c36889c506420bec1bd8378838b06c4088818704da213c01381bb035a01b444f8d730066030c60884af0522039470285c518fe104c69180931ada10844b88b0b162e292420282db00f220bc21a8bd48363061c136884f19d2009c0dd81ad1b3a01b4034889f1ae600cc0618c1103620a440728e0518fe348c04984eb15762c545928a51027601e416d8c0117aa0ec424f849d165906c60c3826d109e33a401381ad1b3a35cc019819b036214ac1ad851b0a86071418fc84f113e2cac55d8b1512f22c941d2807d0276025460042298d061b4418e41c5914e22ac2f987390d5a0712088c18704da213c6748027037606b46ce821900da01a444f8d730066030c19e81b1050e37046ca81a705e21474148851f05ee0abc0aa80e702ee104c295835b0a36150c1098037189e12741bd839506be044409a82288223225440b88ab0be61ccc39c86970e3e1c6c409831f0c1a04443cc85070f390c7e40c8373101d00fe1d1838307a22f4401f427987fe1052078c2fd01e109b60c38027176223da114c8950452108c5948b2d11662ae2114cb1f164a22cc5594033806608a40c38027018e06b463f8e04845300cc0c38279113e08a40708290845300cc13c84af030e227c6b9829101ca0a1c0748e050b8a104c1c9826d045224e449e82db126d09b64c989cf05b626ba114c03304f2061c6b984af004e06b444f8291050e03a470285c50826213c072839304d206ec13684e100da304418f83990c4a101411489888c4b363c63b4399910614cc445431f867a26b44d38405003e0e644d48d9f05fa1b6c368831e872718944ed8393127d189641a853310710e4e41a88390a660e4c4f944eb901e20642c78812852332047024279806623da139c37b0237041462740f187662ee2019c69f01e217a413682730066310c70a811a826f02d4209411b893e375a078c2730d3e061c47981bb109e227c6748d730066310c28d835b004e304469e81a7035a161c275811b01e209a46ed40f1893e01b40348c7b04fe127442b8e15113a188c31e830d1b9a185c22b8213189e041413c80f1112a2602078c13717c60a44360868f01e109e644a899e8237061c01388f3113e09cc0d681a70b0e34f434f849f037601a44278ce91ae600cc621835b1822190c13c82d90ca218940bc82b30236084a312cdf313be2c3c16d899084f3061c427889f0c8606ec0348ce91ae609e41438dc119720bdc63d827f014a117213cc2790a8a367421a88a7107a12244fb427993ea272c4f88625107509ce0c38027182209e413980c7035a1abe63f8dda8d3f061c0138c11035a13ac34f82790d4309cc6ed469f91e6009c0c38985035a150c27081bb0432213c44f8d730066310c28d835b0a560cf40cd81b1127626544c786a113921a7c4d946a180f204c40b081c50d421abc361873d057a) (ReplayFast.packedGroup 6 0x349402c808b00e2331402d88f5120624c4493812f094e382c1a483d700bb1b94376405b804e00cc01a8065174a35ec01d80e516ae0164662805b13a60d241c4898b13ca017425388b313522aac0668389184e256202ec05b004e00cc0c3803500ca2e946bd81ad09da01740138033006a01945d281871af6142c2f78cc518221a844c5405d80b600ec01380331a4a00d404584a7026201744e98275160501761a4838910862d84426405b8076009c0198187006a01945d285ef1af6142c02c8071198a304402d8a49147e0ea41a48389027a195202dc0270066349401a805900e2031402d897101c22b8a02dc0331a4a009c01a807100b2031401d84a7025e0ea437286650dda016c4b3834907ad016e0708bc303d63114565403b80b600ec07080e315b900ee02d80331a4a00ec49780e9123900ee02e805b007601640138033006a01945d281871af6142c2f78071198a30440888945149202541d4865b027b04ec0608a368223017402d803b004e00cc692803500b201c409780c512e2259c1d48389003a35245ff40c5825e02543a0865b07520c7a02ec05b0076009c019803501163314692892d163e2914071896d1a921a0202dc03b004e00cc6928187006a01945d28d7b0116331402d805d018a03a4525893312ea03560d381eb0d0103160138033006a01945d281871af630446628071011617bc28580590076016c02e80c5128e293404a83b30cb6030415f40c5806633140138035011601c469280c50766352409e40c5825e196c04a896080bb03840718bd880b700ec02c8027006600d40328ba5030e35ec27c807116ae3314692805d01aa06ac19f848f08461b7c37087150e0e016c07080e31245016e29584f9035a016c29e80950e4e0314482813b02221d4442a41ab81aa00cc692892901d2246a06ac1870066009c662803500e201945d284f900b200ec1d28d7b0a1617bc608805f01aa038c07481ab1286025432d813b018228d20d5c3a5025e196c04a895c81ab0e94520812f0cb602544b480e115a1017e247805f0db6138433381ab03d6311202ec02700ba038c55d8a23155a04bc19f80f080bb06b4270805d00b623fc48a826d0e4d01761d2805f143e255c0978e848077009c019803500ca2e946bd84f901162d5c6628d250076039402e898311e226ac4d680e3127204344d38b3718b2123a02fc389003a0cfc17e848f1cba0c7202ec027006600d40328ba51af600ec02e80e901ca022c4dc803b004e00cc01a8065174a35ec02e80e901ca1f9419f89b480bb03940138033006a022c66289eb00ba03844dd405d81d609ac143862513b20cfc413403b9a9200ec4f180e9136d00ee0198b57198a349413a80cd01aa035c3dc896f125e2c24523810d007501660198b5700ba0164013803500ca2e940c38d7b0a162f0c10181ff0bde3494608805f1b5e0a846ed837710ad02760c38027006600d40328ba50bde3314608827504d609bc18480ea80bf097c6ed405d978601740138033006a01945d284f90116331469281eb00be0274210813d036229440718949012a290c13680c4836300cc6928cc5004e00d404581eb027a01945d284f9036203840718afa836306c43408727125609b65e2868a8363016c4b58d27091d04f65958a4d126a038c3408976813b017c210805f004e00cc01a8065174a061c6bd81eb0a1617bc5ab8cc51a4a304404e80c184de376a04ec221045a244c50e8aa90d02038c4aa405f806607ac02e8b57027a08b4110805f013a09d406b8aa8813b009c019803500ca2e940c38d7b0a1617bc5ab8cc51a4a30444d689a5130623c40718e59035a24e41ff853d00320434228849f1891017e09e8221045a009c019803500ca2e940c38d7b0182080c0ff81eb00be142c2f784f901162d5c6628d25182210ac0d889a51356277c135826f068a03ac04e830905f60a84469829d0de506c6110822d00ba00cc013803501162d5c6628d2504ea03344898aa7143a25542538019021a312209ec03316ae04f44d880d5154904f60f5805f043e06c409e827501aa2b2209ec13d004e00cc01a8065174a061c6bd850b0bde13e40458071198a349460889ef11f627441a2826b04de03ac04e830905f627a44698dbb18a627720d8c0d701d2270209ec9f504ea2c52060c1eb00662d5c6628d25036209b4060813d01aa035c57d426d84da089c1108a1712162a1c34080e3129d09b6136821b152a243c50c80e30d022542136cabb12322894071868112b504f60198b57018204f20d8c03316ae108406080e5027b268410d89b081cb009c019803500ca2e9428581870bde304435040c180662d5c11682270442266c13a8a828067009c0c38273006608645d88ba480b3016455a82271509016610d8221152500ce1398187004e00cc5d88ce8806709cc0138187176209cc28d803300b20d6c07280e10362036c19e8187004e35cc0608117084604f403e8290827b0e9c09e8bb716aa27f208bc42315b50166139851b06b6039407081b10066009c0c382bd04da35cc67481bb113e34f402c83228183030408b8115034e06b42c3821286472b6c2108aee857f04bc09d8a3880b303840618c7b0b1a036c013832300b204bc09d897b057e115c51e432381c2036c191807d00f6286a191c3a901c2036c2c68027176e0c8c05d81a7035a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2a3c8ce270f2211bc43247718c12181c3d688bb0ee200e440d478f8c26185c107425789261c243238de50b3a346a102c20504ad0b3e3278177059d1e262f583988f0f02ac6a6477d8f0e216c3be477f8f1e1e24235877e8f1f11b4237885c865f0cbc42f846f0f150a8e07f878f08be1724151478f81fe11823c3c85b0f0d1e0e431878f08d61e0a431c46d08de218a428c02d00291e4671387908eeb11c43ba42138426083a413c5f110891dd62df88de8a4b210c237877487cf1214413429b89260a6c6c6432f88da11ac3c0432d87ce357c659852b065e133c588852b19660f9c19784cf10a20cb42f68ba10a4a2f6c6a647ad8c12181c3d648df8b8a124c60d836690b30acc59e423199d208c21f3ce4119660cb4428885911e6237c26782d305aa1c2403788f70bda14ac5d081a7030e124c1f3852491bf39042958cb311ea237a47bc52b11eb161c61a48df9c82214447981a7030e32cc59a8c7f17420cb442c82cd0bda14ac61e852519f2065446f48f3804e2142477c5ed0731237e2e68b310faa14cc38887331ab921664288027065a17b4659852b10b2161c5ba88df018e00cc142485990a2009c19685ed1742069c42b818710b1028e051827e914b323c409485191de3902379c8a50aea21b2354c0b7017e1aa22d2c7d7103218a43ee453b88fa193c5c345338a66392443c453388ca392a196c32d1c8113be37c87ee881f13cc27b85c50de50fbe222840e846306ec118820e86bb019403683ee865f14ec2998850865b13bc659852b099e13cc1ae85ef006200cc69c8521065e0cb45f6885710b113be65984cf0a562c44477852b196613bc2bf85a511e3019c60645a597421692477ce2d1965169626785ef0a4a0ccc0dc85a489df32cc267852b09dd1466674851891bf14ac63f84ee858b06ec0d940c9850e0b14064827a8f0b10c43c242139c02084a469c489095505e6033806b02f112662f682d5093218fa3bec46b0ef923462558d9917251886238862091630ac470440f38a3a03ca0cbc1970ad51fc607580251bd1158622181770ac1018e03187f0914f175c1fd85ca9107175c1ff887c90b3302413e485585a601ba426c2c9059601ba41ec27d05020b2461b483988fe103c23f83fd87fa02d420b482f841e27ec109482786be30e240accf107923652057c489015d0c7e3048cac83230a1c18f417582ea06421ccc47107311f361318c868e870a1c22581708dbb0b1c36e4629856e18a238cc6050e851c1e244843510291bce30d840e89b3041c73b4125809a120c09242f98c9e0be20b8c17109b2130a344c68918a91b8e109818b13f5079e67281e685870b0c15485ed19e236545c48cb88aab07242aa46df892633c236ec5ed050e0bca36dce430c791b5636a86db07060df448d46db959a0e2448f46d592422b941c28ace8da30b4c65046c390ae0a02311c2b30c451b0660b820e8d5b17142e488d08d43346c0b7806f010a314234fc5dd11c1015604180548807124c201468f8c8e124c6fd468b89263232152c4931bba0a9422f468996da14a2341cc7906cd029e053845e8cc316245b846438b1237b22d6c46b062e07b42d585ad0e3235c231cc2b1090632aa312c581194d188e2c4804d0429177e26b85950add164e0ed8e19060d15962b282a68abf157c14e8de08abf16041b882eb0ad6135c31c4507991a36dc2e284ec89e30f2424e44ed88ea0dc41758e1708bd123e2a484f0882b279c6e18014882711c424985c50b7e116c2af83668807368c611855d10b10fe61568c9887af0fec2218ca88763181c40943998926177c1b3439382ea32221b3c49319850cee2ca8d14864711d41b88581191a117c5a5840302050c7e1638d76863b124c32384be8613135c2ca85690c26345215fc58516c10af62f7833a811b02346da42a189ae160c2b78b431be90a7e2d485b119d50a4656e8a790a062bea139c1590cb509b62eb8479184909ae1568d5484730ad42f68284840710d41fc41ff856601342c4821683db15e45e64111886219842368110836311e425d41ab89ae16546f1413d8e8a17146464111886234fa078ce0f014103962e5829f1c39031615488de8183159c2b6823b1c3902f611c80bc813b35bc2418cd680eb009401a405f989e2eec23d8c2080b7016c490807d1221016e03a807715390166492810d146500ee0f689068067009c0c38033006a01945d2803b0a36306201dc033004e00d401d8065174a143c47b403b830e009c019803500ca2e942f784f9011601c45ab8cc51a4a30446bd850b00b200ec072805b013a0e9421080c500be269c4c48b510dda3abc06089c280bf0d14247805f0dba23bc37884a707ad031647d805f13b9027604e8421131902762f78071013a108427c89ef13ae0d040788131025a2724458897e813b106c21089ec80b7009c0c38c11006600d401d842b00ca2e946bd85ef0a16022c0338063198a016c522809d093e128c590849d1c2a376c42282690e7d02760138033006a022c02d8b23198a29145ab8ab100ca2e946bd803b01ca2784215850b00e203141da83af16422c6c04e8b0705b6115c5ea8099141d03160138033006a01945d281871af600ec072808b00b627846628a45025e016428585ef00e22d5c60886e50d32355c0608d6280b7009c019803500ca2e946bd803b01ca) (ReplayFast.packedGroup 6 0x79a02ac5f100aa024442280bf88563852048c09119e20b1c32485d5017e161c1578b710962303a05fc05501220b1c48a80cb0d1502462f8894900aa10ac05f80dd0122059c41340918b26024426140dd8be2252416b81b101ba02fc5f482a9099e17bc078840e8553015421580dd0be20aa20d8c0dd017e032e23c864f00aa10ac4878bf10362131460a82e705da09ec3e480cb1b0d03763458054817f02fc06e893f02cf014c06940dd8be2252416b8055017e059c1eb85f101ba0be426785ef081f0fec23987fb114d0be62f8842b0553152420740dd850e097c24783fb198102fe02a85f1017e251c42240bf8be2015442285f100aa02fc215864f050e0be40bb861f098a1fc40508c46817f0aa417c884480ab02fc0c88054817f015470f80be81a7120445840bf8be2252402a82d7032a0cb405f80810a66217205fc0bf00aa243c06e8d0f090a193c19688cd056a1d4406985618b7a223202ac055099e0e6c2b085f10dba18746a7456180aa0b5c0788195065a2094474862f0ac202fa317c2d700aa03c44128195065a079a069c2d7104a065440d40558be2252405f82d701a60b5c05f80550ac20cb40ca876511f632e43178b83002603245f8849d06f230e22b0c6a70122158202ac5f112920152208c2f50c3a0bde27a84f71aea06ca069c649058e17b46ca82351c85015616b8195017e034c02a832d0be215243b881e7865e2f2a069c0bf05ae17c465c862f09aa13ca05fc0bf056217c41438d4f0c262ff205fc0bf099e0e6c05f81e70d5a0b1c6ca828705ee0bc428f8d510a1e09ec3e480d301961042356c0bf065a0b5c07888250d5a065447446ad8be225146a741e7817e133c14381e7058e147c27a46a5858e24520f3c0bf05ae03c40ca832d104a20744a286a5017d0666130819883cb17bc5c181e5168a079c03686ac81e317bc12f82c119721f045c180f11cb502fe2f880bf0c26353a05fc0bf05620a1c5fe46a989e617143548536817f17c44a4828705ae02fc32482c70bda365436d891d8a3e08fc5e440bf817e0f5c45585f105ae0654143832d091e209448e48fb904a22ac63640bf850e17c447d8451065a02fa247c2a905822eac28f85bf091d25262c38d4e91f7251447d84f6928f0ac417c49458c3a0be614382f8922b05dc14382f0836b06d448a42f3858e17b4179494388ce2eb24a0ce39112524fe240839b016e34a2126c58709aa31fc023824c927b15d4457457d8f5215f43f745b18b622f2a474c765179514fe29f8e46826f111409b460b8b9a0cb42fc87330c161d945e5860705ae204a305c60b100a1db43d488e90fdd21ce2e687111586181c43947fb814a1fea3f1c435086e1f8a49dc8fb1b2124e60a6806e8f7710243dd8ac311191b0667481b50d8117062e0882c89e7152427946218c9e18822efc47108b906fe61d8459037d0a7e14f8bca87c70f8c1cf430989ae172c18484530bbd0b5616a8854913312cc06f885f85a6363240fc35d18751a2626b86888b3316642cb806e840b00ac10247bb90be15f43dd44bb90da15e444c4441888212ea318c37108ea378422f85c50c621d1214fc32d0c12181c14f881e925f2cc4633486197e23ac23cac795085a1e321c9c90707261654008484981be2da2410c00b009d1ee61a387b88f7b15b42b3859919a118f63de886100721e320d7cb45035e18f240ec7791795029e1e180a68d1710c4424418d8b560632314c3cd17011706446892f0c522082276c81d08d62082209c49308261a2c27685c08993173c264413d890a163409e493786d60f2a49acc7f09e924ce30f861d073e0e74686893181161a4a0bcc1791bbd24be4468dd311090c362e4830c925b019403385a69257181472849299cda083a0f0c581186207842b349278c9617fa0c6c5cf0319248e2878568923f09040a2486b878215aa3fdc7fb08b91c2e38587c30afa21aa48ec76518d9024604883bb07d9246602283f089ff11e45b744fd923213f427f8ae2923329cc27d8a7e922f2bcc56a838912490cde0068336922b05142b441e184760782489c1210ad1243e0488c40861b171c186490b97ca334c2f2468f88e20a92282c2350b450d9e266858f1b42106c2824011853217b4238868f09260d9c05383c306f20a940088102920f17b41b3439385321c2436880df072601ba482c60d06e636841af87f69007177421a8c6c8e6b15e45d643f3887a200c1f98b2e8cb317d439987350e26196218ec4710639240e18887e491970fdc46543f589960fd46a944bb87c211ec3238493097523fe21b8842909310dc42448fb8be215222dec46b10ed15de2bb87a889571ccc2e6876d16e61fba087c4ab0b7a043a47bc4931bc9237e30388de91eb161444e408d83fe023431140bf8a922be205bc0bf016e31fa2e0c5c11b1923ce3038bca8f3f067c3cf43f583360fd246fc5771cd121960eb8d368b5b10e42d646878b521a1a2e1c07b10c90a6e2e1829a8b27193c5c645618c9e15821fcc47707f1126615585928013004400442998c8e126205ec2990179232e2328c7c8cb3173c32c48bb87463a02362c4650d8922ce11088b28d0f182c34341ef848607ba129c47504a505f6099817c90cb0e9461443f58c460fd43964785886a1e1214dc5c905363772431c8cb179521764128bca90b710c41f2481b865a)) (q (ReplayFast.packedGroup 6 0x1ccc389858b019735643f240a980aa002405440c78c0a32b2054c0a9065a2f1c3998713018d02a606e832d178e1ccc38985d90f461e942bc80a90e86032a06ec32f065a2f1c3998605195a1e8c3d2875d0af2389202ac00911460cb400480dd01c21c2c02a87eb12861ffa070c009065a1764302870b0ed2238206ec32d00121c2c5d687eb08d61fca065c1ed062e1e9c274405588860152063c8f90ff20c5c3f740b3862e1fe2054c5350f41021621e88d680ab05c402980e118c1002602a8c95001202fc00483fb07ae1cac305400980aa14fc34580550a7e015416b80a9099e0cb42ea84f50c36187406385f90e661af466d81e5033202cc29980090bde17540b686d105321c2412b8cdf054a01bc2768085056a34cc07682950172096435740b381520b5c19680c719b602cc02a80a905ae133c27a86130c3a0cb40638cdb032a1b4414c870909261a84055829e818f06c40ca80f10bf21ccc37b85b10f7502a602a853f0d160cb402a82d70a7e02a41c9817681530654065405581ba03e407a8055073613542e382d70bda00c409440558292037407c82b30b0e03d405480550be2194409b8859073613542df85c70b8a0b5c1598587006231fc06386b3050a04645178214829303e406e80f50736171412f8031180e31fa07cc0f501ba38d407c80a905ae03741968081016504a62ea80090d5d03e60548b3081eb0bb42f8854901ea1aa406e40f5927602a40ca85f1065a152442285f108a214cc43140b38a66065410940a981ba02a416b816d120e337c64482d3029102a606e8a8101ba03d4159858705ce0b5c23e8055015202ca07ac05501f20b5c412819501ea10ac06e847d065a05b445588e1025212143e284bf0c2613d42e284d31bfa1c82094c8ab0bea1cc459982a881f30b5c07a82e701ba0cb421580f9090a1f141ef83dc81f322ac2fa8733032a09ac15a8d5b0ac2059a07ac2e705ae037423e805501f204a42c382b3016704dc1cd84d50b7e171c2e282b30b0e00c463f80b3018e03d40f341378d8208c2094c32d05ae03e402a85c1104a065409b8bca81f30b9c16b80dd05ea02a623e816d01520e6c63f80b9025102a6156825f01f202cc0638b3b01510bd6156825f04d603f416582c9054e2ce4225849b19fd00fe03b803e85cf0b9c176c5870be2353a173c055065a22ac2fa87390e360b5c0ca868b05ce20942e08bcb08d621dc43788431b8e21b2173c2d70be2037423e80fd061613ca094c2ad0cba04a407c804718fd0aa627685611a8a28020d8c7f9026f11ac3f740dd85ea04dc19680dd05ae06c417c879104271f545e541b185ce17b4109825f07f6229c71d84d3055104de0d882e681bb0b5c10982ed05ee0b5c0ca832d0bf21cec387857105ce17b4109805509ea171426a84d3026e0d9c05a80dc826f18342ba8d85112620dc0ad8137128212b21b3c73d0d961cec3878d851056234443342f7842615c422188a119510bb62b8836705d90b9e17382f58856385410942ed91fe15d421b885285cf0b5c109832d0bf21ccc17682e705ee0bd42b8836789ea171426a84d3026d0bde176805505ae0cb42fc873b0e1e0bdc40982f98c0e23a217bc575127a20dc6c288d311250bd63b2887285db084c6ac82e785ce21dc173821305ae0cb42fc87330e3e1cc459982ed10de21b46e483e706e50bb617382d70de621bc266858f0a62210a173c2d7065a17e439985cd05ce22bc5b9879c85cf22ac16b85f1065a17e439c871b05ce341c237879b0a4a371c3cc42e78ae2353a154c0b51a99093624e83470eb5084e1968213049a0b5c1548cb10d3e181c44242a980221de2126c21305ae093445288130c0e221a126c0110ef5084e19688ab0bea1ccc39c87310e362ccc109824d05ae32c40b3877f0efa0d9c3c1424d8862084e19682d7114a032a0f3c285145e2f5c10741b185ae00420bbc5f1108a0cb40ca877907622f2a0b3c5cd10b61c42065c32f019503c65e585a901e1032e29380ca81e317cc3998c6d10e6240c1f240cb9b5231b2064c4530acd02460368b9e80ab015429f8055019238d404840b78b8a02dc29b40c981220b5c06480f10582032c2c3828709ee13d46ba85bf0f9a0932065c0f10582032416b80ca81e303242c3828701220bdc6e040c98122064402a874305ae02044558825032a14cc497409180aa14fc02a8d5f01920b1c45580910ef20b5c160832d01e21de40b340cb8b0e0abc065820e82e7171447140dd8c2a34a2064c0551abe0244598805505ae032406e8cbd0c3a1b7206ec8151b2a17b432482871c86141448e40c980aa14fc048877905ae0cb42e680dd0192209445585f30e66229438840c9850e32e467480c903660e6c117886081bb0244143877905ae0cb42e682f10a3e05cc06e8825115617cc3998177055e084c6d78bc882ef065438840dd850e0bc465c8ce901a209ea048c0551ab2037416b82c701220cb419780f181e22eb467640f1886232c206ec05501ba2452048c0551ab203c42c38055197a0b5c196809105820b1c41281770bb61bcc0f34177865e059e41288a518d903c602a82d7065a024416082c7104a06541978ac318da176c29f88108123024402a80dd8c9e0a1c0bb82f50c3a32f420840918d4a02442c382af189e085a065c39b09aa28ba048c2d7065a065448a82c1104a) (q (ReplayFast.packedGroup 6 0xcfc538412781ae2662092cd6501c6253207ec1090173115c4ff409b8c9216041b8814906462d245a585670ada1d646cd408d811a32dc159812501360134093808d196e0acc092809b009a10040ff822f056602340928cb7013605ac12580b90baa03f40df8c1282d716fc1cd808d196e0acc092809b009a1002093c4010c45023605c82f1011a013424182b3024e0f7205cc16b009a02e465b82b3024a026c200c97307b902e6159858702d632dc092809b017224d2125c2d704960f7201fcaf3199e2bac01f892487ff342c01e42858b9e0a1214fc2b10baa192414f43e78c9633ea1f2c5e71c6d0bde2f382f687bf0bd441943dd834a068c00a43b5812a35a21d8c7850f290e66309867686eb1e7c3ed4373842a085c1b7c22f1b050d9e30b861304a22f4c5fb8214854720cc3cb815b111d06de26d81b710c909e619685d911c105de0bb83710e5a09e20cac647080504f615684770b020dc409e8db7054616ec2e284b50329058e16b84d119f216144738bc11922019c1ed8163072e00ac6b3432381da0c8a0dac50d19a5059e67481b50a3104661b8820102321cb40b34353811601fc1cb432f867e237218bc5950d110c4e0368bee86171ecc6fe43098bd2249a17cc3bd0b4d0bde29e85fc85eb091c3e142f382b62dda178c04d12e50bbe44f884f171d0bb66268015034a394a173c58709aa068c27a42e38b8a36fc1ff42138316084a16ec4750c85028e05185ca85371dd414d8dda858f17b41cc81b1191109e62c284d105ae0dc43de426d86da09b205dc0bb04f10b16268874485872e9c5d2823f171d0aa62a184ae854b135c5a189228543009c06b86c2853f120c26e42958ba21fe2142c5d10fe509b6200889d08ea30fc22d426b855e0bca134c4890bc218146fb8c650cc50996273880484b7067c3d440f38bd2174c079827a849f01942c08413008a0dc4424424b86de1cb205cc2b102d602e2124c25f18d5059e671816712322e02118c4471729084e672892883c30dc45c08ce303c2002c12741e7900a079c3eb41ed86d6065a0f3c609100507966e8881283630a642f6889883332d341cb41958b022da42b38c31008a366a07dc5c5024203ec6f0418d82ee0466156813d0b8a04620bbc58109060ab40bb8869027905de07e863082e311dc37e841482cf1604036836b032e058e2c0836b077a3a2a05cc0b9168d05260228ce2827b0dc40b4411989060dc43a28db7054613c2076c48306e203dc22f40dd8026372a065c76d08da1fe2063c725027a1d4205fc57b0f5102ce1b883070932171406e40a98e8a32342c687e680ab031c054404784ca0462008c0090022202a021c2990bda166431d8be7092e2152008c7ef0086004402380cb0ec9011e2bc832d02c60c4c3f28d5f00870cbc2bc832d0166058a008c01104be010c197846f0af20cb43b78765178e0fec3998713008e14b42728149098e17bc4534047862633cc3b14043865a010c0238579175a1dbc3ef816306261f9434f85a90bea11cc1fd8e151a9a1ccc39d8cf3085602ac34b870f021e201a023c32d008d004602a832d0faa03b40b380bf00221d9205fc579065a02fa0b3c579065e1a7a076c57902ee011c0b383d70ec9032e2f6819880ab032c2c181eb02e2153419680ed031a0154197418d865a05c42bc8163062e0c4c3f28195031a182405f418d865a1d7c0d885a9031906c6196869e832b059c3e840ed8af205dc023816708c611bc3b783fb178e0adc36487330e7a356c39486bd0d9612141da813305ba1174124824501da19c45c58c9b177e096c0e640558eca0a64136849300a906362fa87330e7611cc1fd8e151a9a1a5c3878cf3085602ac08787d281970cb40c685ed032a032c3b281998eea0a6c45340cb8af2032a0cac579065e02a40b1819f062e1e920c6c579031a1dbc3d5846f015106362bc8dbd0ed9011e2bc832f175a011c0b141778ebe36f43ec4171808615e419687610f9e11bc0b3c6090d3d02fe05f8bca82c7173432c85ab0b5233ba063c0c7101505263f6846f0ed504a62f583088233137c47240f989ae189207ac2ff117503c616187c081c30a8462a40dd8abe141a069c12d0cd501566bf8d211a99010e0218649058e0cb4466804300aa0abc36e40c78af21fba02ac009018e01543b2870b01971ea40cf80a880ab1b7c0214047862e1ff2021c819001217c465a80c700aa002407880cb0086204c68c80470fde2f1c3998713081a38d43f2404380861fba023c5331759010e02a80cb018e03c400480f90086011c2c687071009011e2eb84810b060b8c177824b12fa034c0fe85691b660b12021c5830af2010c157820f042e07540ec804707fe03742c68beb0fee18b206ec94307fe175c2f880e109f2135c44185ef18aa03742e5837504d209bc037816305e103866748545050e38c206ec8010bde135c294852118aa2db41a98c2e8197015406380f1178e1ccc38980090fde03842eb80dd1026103406540e1978e1ccc38980e101ea204a070c5f101c21242078c0f10fde1d9439a40f9900a16b43fc40f181e2175c06e881309562f1a07ace670ff103c619787350fdd038614387430a96231a06ec58309fd031e004880a81531a1c0c688e080ab206402a87a901521fbc06384671009031e1968bc7018e1cca054c05501521fbc3d4832d178e) (ReplayFast.packedGroup 6 0x10453d801d13fe29e4014894d003601441c58e2b14ee29c41a484a1080a00f421f841d0be2017c4cc83b101a2041c50a403d8052253404b87050cf61d2c20e81070079013e0208a7b009b01fc53c404181b601dc4848a71071629dc1bd8a79005225340208a731b621b4c37884210b8600f601e89988083036c03b89090082012c0268029129a29e45388405003e0e2c53b83491c560e3c1bd801d13fe025c181804f14a602e43a587730cfe0d5c36b8a7d09c60c8205cca7114f229dc1a4837b005225340838a15028e03444cc813501720d5c6028d2d14da22cc53f40b9805225340838a1514a629e453884051c56006c53e84f716ce138c196887e809f036c03b890900820134014894d14f238ac1c6801d13fe006c45e82090e6e013c0838a15028e12e45b38894809f01dc48480db00820134014894d018629e2020c02900ee2424538801b129a00744ff80970046013c0828041142a29e43a586790d1a02e206dc0771212008c5388029129a00744ff809700ee242453c801b00a204143a586790d1a010450a80b981de04d404f40418052253453c801d13fe025c3a5867d01b5007600e804081431b4c37885c2803b02e453b8077121229e425080a101fa044c50a813300f6057c35186f5003a1cba07ec0a100ee242453c8029129a313c061ca711c5610143c540a180ee242405c8a77004629e425083a70052253400d8105189e0dec538801f080a0d2406183d10de21b4c20d841d063629cc4cc82fb077e028415e88571079030e05c8a7714f201ec50a80d1083a266205cc07712120e2c08d845900ee242422b838b0172220462740b9803601dc484838b0d26313c03b890908ae29ec1c583b714f2044c37e8a15026602e41bc854d0432008c029801503d607540bd897d14d607342a980c281730c0c03fc41b14e501de03f8a1500ee29ec05c807f142a00a44a6810d01b619f407e407f80fe0c0c5a78a7900522534002810b13fe03444cc841d008104965ad8a7a80ff29e403f809f81a2266203fc42114e501de014894d14f20434002841b013d00f60688a14803b0d140a08a72800b29dc014894d14e22cdc3348685000a0d2453c80e701ae28543938998800b29dc5388b370cca1b34014894d0032001453c803d14e60d545b6801c800b2cdc334867d00ee10143a5800500fd00f61d28389067e00f2069c37b071629c448480d313fe3a4c09240d38052253404b80d2824b115c539811580ea29ea084c3b700360d641f640fd80522534083809714f21d2c53840db8052253404b812d0d2203ba061c235048229b40418a6e813f3a4c539408380f219ba03ac41b0846049c53c405f80ea039c03a8a1506aa2db40938a7114ee29d41be83a300f6127c014894d025e309c484805f020a23541ea86a280eb00a44a68a71003e29dc53c8405069201d44cc8095013e285425e812f0d56041c04189fe813f05b404f8075133229c453b8a79069200a44a6840516da29d420e837d14f620fc25880da813f29c453c8029129a10141ab8a7d0c060cb4445407581a229c453b8a79069200a44a68405003e12f403a847d098a185c091808388ae34bc53a4075897a28545388a7714f20d24014894d080a01d43b9835714fa180c196878c80eb00a44a6801b021a041c48489ff00460144238845701b5010622b8a7a805303340718a79133200a403a842106a229ca014ca7101c629e40148a7b083a0102014c09f008229dc0718a79094e01ec03a833d01fa00a404189ff08ae0422041c08314ee038c53c84a714aa242403d80fd005201d4061833d05061bc41e883a914fe2dac13d408394ee03f4014807501c629e4253807b067a020c35140fd825e29dc0718a79020a082c34e869b0d0a199c59b8909022a2ecc4ff402980360dec1c48029121101d600d807481b70e5c6108bba813f036c50a403d80ee39ec01e407f8712236a00ecd7d14e9006e00e8a79003604940458a7700e201fc0438909142a129c5388389013e03f4084ca7507460cd204fc07f1212022c53b8a710712007453c8087142a129c0928071166e19b4041c6f507b101060668998803b006c0458a7700e20104539807f1212021c50a8a710712007419786ef0dce199c038803d13aa0522020c12506aa1f9200dc08b14ee29ec00d84a5045d006e53d808314e601fc484822f011629dc0928d1d013e022c53b83a7011229b410f821b14de29ac12586ef0dce199c00d8a7506020e0c1b0401b811629dc03880650ac606fc00d8a53031231a417281eb053a0424020409f94fe027c0458a77024a088468e822e81070bc453d808b14ee0e9c041866d0dea092c04fc08914d9020e53d81ff010629d41818089010e29b450a8221043629fc5358d2b06f6006c6b2847514a6253404f818910a1042608489fe8107022c53b83a701061bbc373808b14ee35f45384083824a022c53b807107a20e0c48480831d4229b20ffc1ff05e301fc484424b824a022c7508a7683ff07fc117c087142907fe0458a7714f60e9c0be8125011629dc03886ed07a206fe1c48a70824b022c53b812502d729e41a48a70829303f453a4125811629dc0928a7d069629c2092c149067a06d453f808b14ee0ea40a4833d00e22db45388a7506fa039c044807f01ae2854536890913320494110812f177905260458a7714e6)))) (q (q (ReplayFast.packedGroup 6 0x10c44058d5d0e661bdc1a782cf0fdd014602287f9087211944098d1911e5011602287ef07ae201423380510022066c196805300aa202a029c0531abe1f92029c3d7100a01143f7832d087a014402985f90e761c3c042876d07e6056c3ee85870bae11cc5b884891031014e196804500a200443b687ef07ae2014233857d0f52015c01c8d5f0fc61f941f483cf116e2f2a028c32d008a1fbc1eb880508ce01442be81e700a20f5c02287ef100a119c2be8bad19b62062028c0511016011400481a3034a120405d405187ae201421a8d5d0e6601143f78e350b5e1f92026c813065a2cfa022c3fb0e560114029880a808b01140268805086a0cb42fc873116660144030881907f6325a030c17700a301344028435065a17e439986b9016e38a40cd808d0f52204c02080810fae014440c829f0c2207d2026ca81008b0804030804d008901866a688130eda201421a846901560cb423f85d70b9a17742f987330e761a5c46f870f0f5239ac171810f0fba198440c848909520f3447a80b4809b080440985771cd60b8c0264053808a138405f8d190166094a022c76d08fe175c0298819008a1f74330832d0dbe03c40f384691009014e02983d71009014e3b68469086a341a028ca81016e38a40cd808d0f52175c1968bc70e622ccc399871f0d72204c04087d7175a07240fc803707f6384c4b9890510fa203a027c71f0e26010419688131a0a0fd420387a902ca0c7c3eb40498eda00a40aa815b100a11ec18e849303621302022c045100a01240aa8443063901262f68048809b110c5ce4049808a2014024844103b9012602288050bba00a42fb873d0d960b7c15a84930c7d01163b6846902b600a446c82030e7a121436582df056a37e2014c6150c8e192440287dd005210d419685f90e661cec34b870f008a1db41fd8787021d011670f80298052191c59887f904ca201430b86130b9a0cb466d85f90fae1ccc304871100820dc431880f711960114024859901f6159a020c8131a3202342bb40298c8e2cc43fc82650c921f74402837b0eda056c2ee88d907ee044410182e10e661cc439d873d090e122c37b86ff0e1e1b2c20582f305be01f410f80610caa1c5419f8028807b056c63a85f9056a335439d4029876a10a2011cd790dc100766a588d88037124c42f4003800629e400d8a77003a29d4014894d14e2007c1a484051a5d000e00180e71429006e0018a1501ce000c50a809f14f2006c1a88003142a1074092401b800628540688a73000628544cc842101ce29e2002c4b707d5000e00180050081000e001800514ee129403d801d14ea0eb4014894d067a008c5398a71003e0bfc1be83d10de20d543698dab14f10016001801b000a008c7118a72804701d4001400586a20d64026400394f600f400e8a7500060eac53983a314ee0ebc53f800514f200a44a6835114e210145f2874f036a2d946988a7d065a212a002ca79067a29c41a68022800729c40018a7f007a29e4002833d06820d345398023836a29f2002c00314fe013c537803d14f60554014801b00a2001411280231b35014653d803d02aa00a403d807914ee29b411b802382a203aa002ca7b000629fc1e4804f14de04c401e8a790052253400d86730ce21b9436986670d320014484802300a60414083805113fe0dec0a6806f046a29b416d8161093e129c53b8b4d14e636c45384053826219c433386e50d32001448486730da6020c1058a6d14ee360453e805314e100160988029129a04340028c57010605740f58a6d05b230b2001c00314e1017e1c28bae8007007453a804f14de04c41168029129a000c02f890900e60e1472f867080bf0cf46924003807a29e40278a6f005225342028a7b000601ec039807914ee242453680231b02081c53e80530d9e1b641a18a7306a22d5c1c88a5309ee105c4234053803a29d417f8029129a101400f89c50636138c1bd820514a5000e00e8a75026208b417f8029129a101400f86730ce2317c33e86d3177e1a6418d837b070a24240118c4f00a604140f580830e9629b40018cdd0fc229aa027ca7b0036013c6158a7e809f29ec0a9801b009e0eec664803d1806007453a8a6b0aa229c400d8a6d00be0d6c5da8a53197e1adc3758bfb029d017e5358227003a29d42a88a7914e229f41a6805f14e60d443f2405f868613ec2c8404f807a29e453b807b14f6007453a8029129a05ac0278a7314e20df4050837d1b61013e00d8c2b14fe054c00e8a75078a332453580f514e100f653d803d009e01060028040809f29ec01e801b02550016014894d021a0012020cd25121100f61ac803d14e2007453a8a7706fa01ec53981fb065d00f61aa83c50666003400d8034803b0104484803d142a00a44a6810d000a007406981088083010453981430039010601e8a1500820e2c53b837b14e2017c4ff812d00ee01fc08a804f00360864037815314de08b4112821f14fe29b42b181fd1042078a03fc029007a285402f89ff025a04540278041071629dc1c6837b14e2006c6a38123055a01dc10c806f02a629bc116822514fe158c5a24077867e0e9438e405f88ae0452027c3690083014c6278041007a00a422b84770cb9010600e8115028629ca01ec0e7003b29c401e8105003a27fc0208a7b027200a44a6809714f21d2c5af8678807b013c03b89090046) (ReplayFast.packedGroup 6 0x18d2042c3bb1271020e19f87e4810311345ca407f8a1e213a03dc06d03d901e6371820e80ef14ac264407597be085a030c0151c7e395a02bc25b0f8501562bb881280a72a6455f82db145101460328be0809f10bc3f2404d8a5e1f92025c50d17461792024c2470f7d01160de8a5a808717bc1528316807b113c5ca40398a5612ba01bc5bf006d001604780048013002440b40378b7205ca016c84d0491006e0168393003500b600d88f70b3a1c2412b802d0b92125428a402d8036095c3c481b1006e006c12b802d11ee16742498647067622d438485eb0d1e0c2c0a586190d4100de00d849304ae23dc2ce8647116a11c422f814b0e121452016c01b01c61e2200dc907006e322401c831d0926112c00d80691c1a168c076802c803717b401b8c890072006c28a4039892611c41db83bd0d0500de66f89070926191c6fd829908e205b40538174805b104c2d1401186f60042015c4fd023900a63d5880c803b16843d3815b06e9002600488130c0e00a4452802a8013011402185d50afe002401682af0c422cc44028029003a20643fc87ef08d6341c2ec846b190a12241c38b7c805b00a42be801d10321814015c04509de1fe2004c01d1032181402287f900521fbc23580090afa221a004c01d1032010c0148009006e1f5c01587dd008a1fe424284310ce900ae00e88190fba010c0148009006e1f5c15b81a3034a279c2ec80450ff210c46e785f70b4a2014399858d0bbe1af45c88d9c803b010c01480090baa007423886470056068c0d288590bda0a6a015c01d0c8e124c19d85dd008a1fe401487ef08d615f401587d70c123904470402b8f5200a42be8043003a01143fc87ef08d600240ca876d00ae00e42188111110e0c4445c844b0fc90076021857f005200240cd80450fde2cc400e80370afa1ea401e8bc1199a071c0c4880f0bb600ac4f381690eda00e40fc8c630d7500ae3d480290afa010c004819b0fde00b4015832d07f2344c3b6873300720b4201ec043005200240138377008600a4004801d006e1ea42be8045166220143fc87ef08d6175471f803d03be061c0948cf71c821f7412882470eaa22fc460865f01b208e201ec043003a00a400481a7006f134418381a3034a099c1bb8014803b00a400e861f08ee1db43eb85dd008a1fe43048b31100a1fbc23585f70222319c39d83870e1e0bcc36e87dc803b1f5c304804516622014021857f0ff200a43f7846b0012175419685dd003a17cc39d870f006e2dc417381a50fba1be41c382f309521db42428170806f1f5c30487ef0afa316a00ec045166220143fc80290fde11ac00e4029808600a401e803700520dc40218163023100f60bb8200806f010c01482c509a20bac11d803708260b1c2cb816e806f00a401e8371006e010c162858d0b4a04f4100403d808600a426884750b0a1754467853b16de078201bc043008a1fe421d8b3117e61f92014c0450ff210c4196881308ea010c2c285d50be2173401b803d0eda01244678d17100a00a440c8d090e66237c3d485d508ea161446787c119720b0408080ff03a6012c136887a80971614006804b1a220bb41f184cf0a9101260228043006e00f406588130c0e0cb423a85d50be22f2c2bb8b410052194440c804901fe0b2c69a40498556097c02481c503ae074c06f88f51626012c15f404984be0cb440984750baa0ad416487511be2037c24284cf198223d46ff8d1113ce0f740db403d811a097c3204037865a204c23a80430baa011401b876d019601342bb8049100a013c40c80290bda198401e87dc809f012440280450fae0cb42fc8733006e1db4065873b0e1e1cc437f86f70c560aec6e285d9008a1fe40ac815707ee39dc2448707015a109c6f3865a8093204c02287d7065a17e439980370eda032c02685770e7a1b2c37b86bd08ea010c2c285d50ff22dbc3ee80491032169436482b70a9e136414b404999be0124638404d9026181c40d40378fae204c021808d0f520724020832d0bf21ccc38f86bd0d72181c2c285d5008a1fe42ee86c5100a14ec3ee804d06be00da026c5590aae16d42c68293120e206201bc08d0f5211d42c2839d006e091c0fb4043808a1fe42e6880b08620fdc2ee8d5d0e661cc438986f70e3e0d3c3f7832d00a6010c4098d19009a181c2658d5307ea0c6418785b70f52033c0c087d70392155412e86e90ab1010e028880500a6013c3ee880b008a1fe42188d5d0e661bdc1a787ef065a04f43eb8055103200a414c824f0085015615b80c680a3014c40580450ff210c46ae87330dee0d3c3f7832d093e11940288371031a1cb402a4053809e1f7440580450ff210c46ae87330dee0d3c3f7832d0e761c3c3b68053100a014431482f280a7202c02287f90862357439986f701962de43f2834f0fde0f8422588ef1702206468c8da904f1013e02780450ff210c46ae87330dee014c4028caf04ca1cec38787310dfe17741fb876d015a0a1c030881909121c1c6e78dc5084a109c11683b3027609ca030c04500a60994405832d0bda09ac0628055817e079a027c0450ff210c44058d5d0e661bdc0298805195e0b641a787ef020a013c0c680af01362062029c80b008a1fe42188d5d0e661bdc1a787ef065a177432786df1032014c3f28b79062a1834065852d009a203c26b8581169602a2029c0450ff2)) (q (ReplayFast.packedGroup 6 0xc02fc01b14c206f41b78a9c8043006c0f5801d14c20044502817f00c2000c0de8a9d06ae360c02f8acf15b608cc01082fd1582001c35a81ca80c3002400e8011089e22b4030801f0c2e17a42ff406180120044227873f115a160c2cf84eb15e9007e00d8136803b006c00480110a86364c06e801d002a0624544817b035201840f5844f15de1cfc5028357159e2b6c17e805f003e001c35a81cb08362b045788c5d0a2e03d200fc0090022113c577801f12c2033421089b880bf026404b89b9019a258200ec0310021006605480088023004447880fb00be03b4080833915b6000c06b80e31a4a039c00e89b912c2248402d8a2d153a025400c812f043a035407280de81ab03ec06b89b901ce28b407189611a4a2484008802702f6035206fc0df0cad03b600880fb01ba06a4567833303d62b6c17e80d701c634940738027137225844908a2d035a025400f8c5702f603b202fc0330023004454e801d8036041c12840118012006c00e801114c2070c0de805f15e6000c062851b01ed017e004801d0022298412181bd000633a464f401d94c2041c004801b01f6113406b80e31a4a039c4dc8961145a025400e803d013a017c22b8b6d022e2bc202fcacf12422b9436a87b500bd041e0838d251241041e0f580fb01ae038c07389b912c21a0451640fb8012006c07d85e707ca17fc30986171a4a01d41b9800901f60f942f385ff0c26185c03a8a6107ce2bbc06787a680eb01d40d440fb81f60424001810b020e2982085c0fb11e20ce2084c0090a360232083c107011206f454e410781f60cdc01a40fb95b62bbc0538ace810f111c0044029803606a4014822904a22962040c0fb07dd015600d87dc809b020c4af40438ae2010c3f440418912224201ecd250f95006e004803d0036010402a89030fdd0106004828d0102006c1f488050d622b3a00dc009003618e41588b950856041c326828d0102099440281911032010414a82688037006c01e80088037013400d880b0512002200dc00905ba006a02ac1070ff1006e08387f9009a0154405858500360f3436e861f010d006e083801b0012145c1468b7b0a5620146788485021216346ca410980122e54215880f01a616ca02ac009020e02041328805101e206400480d30bc601345ca842b0c0a122421287010e061db44058e250e1a161402a84a9079a2dfa026c009007a0024146804d0102041c1328b9508561fe41fb80a1081215cc37d88130e2e23e43d484750e8d0136004852b009a3404407410784620022082c6370f7d04060048dd505ed03fe28b800881fb03d429140fb888a0ff207bc0d315b503d60348b968037006c13240f1905e061c3c740ef8b8a171c2b2846081db194c33240eb91d606aa074c33d0655039619287e481bf0c9c3f240db8a721f9206cc34d0fc9034e19487e4819f10cc3f2404b8a82012a020c041114901ee2c0807a81370d6c04d40a384c6028a065c7a706ea183c2d040c98b8a0322063c29d1bd500fe019803e815b097c05640759a4a2d5c03a40c58f8e091c41a40af815e06b2061c50b0a2202b2042c2d70b4501662c1805880f3021403c40c1810a084a051c085014502fe04280c08177021407240b9810a09c205bc085182502d60428b848167021443a40b1810a2e6a057c085031502b604285ca805b160c12481db005a30ac43540ab8bd217f2054c4490611028618a87e4813f022c25982108137022c480408f86921f92043cd25073d02162e9800880e7226c2c788a280e31ac4402403b81d20002002c90d000a00ec48840598bd60c5a01fc0e90541005e1e48c1e80230bdc3098e02800b24340f781f114ad00066928925000a01c40458089010e2bcc5518059005e005c071801114662be4253892516da2bac1d1838300021bbc5b140018dce199c1b0800118e5005e002802f00b2021c5198089011634944928963002e00fc34089be807f2bcc06b8af9094e2db456a8349007d0166570800501160282012c3450fc9005e5518925002307ac0f98cfd17ba299a002c00515fa004404f8ae08023001457e8035004a005c6068d25010a01cc57c801101a210744df401195aa258c57c8405124a28cc02c81330946309c624837b122e00440f583b91b72353431e4085800a2bf401a802512c62b54006800b1a4a2494073805906662d3c0478af3183a282a039c035001a02141994005806a00340028ba315c100166928035001a0094039800515aa026c57980a715f2039c6d3811f09062d1c30e84570739029e1a087e480e7258c02c80e701a22be44df8ba308422b82002c035001a029c002833315c1001601a802512c62b5400b800b1a4a249417e809b15e6001451980730152282c22b8aeb07560e141ff836081533494492803500162b54012896301362bcc0028a33014e303404b80a915f2035c6d389bf06f61d02054c42b080a0d046dc8baf00221dda002c0e7000a2be441c8e20814f0f141dd8ae10143026c5794085806a00944b18ad51a4a24940428a0b023e039c0688af9137e101409a80b0810b04140368035001634940478ae101362bcc0428afd013f106c57c80d7084626fa04dc08315a9023e1d0806d15aa24941df83c7078a0ee45758b0115fa2bcc48b82ff166e199435f86cd06c6153454781e9053a0a3c09f8ac680eb01d46a1408d8bd2) (q (ReplayFast.packedGroup 6 0x852010c637020a05640108247152d017602e8123027a018c44b842d1abe223202ec05d00c704f4004405d827a048c067889680ab041c00e404f81260072024c137002e004c1af841b009100962c683a306be007400f8123154201f4110804f000633a40128d6b151a01fc03988af019a0ae415b82470ce22efc0e7404f8b1a070457e83571a762b4c1be886c8093007400f812319c20d7455082f9004a0124001402595fe2a840918ce9004a01fc0f2814e809307041ad8afc8027048c024801319c20d74420893115d1004e0918009003a007c00b8049009e001c03e83a500aa004c02e815b15da0f0424e842102a2270202ecaff15d2167c2ad8d1f17d60512009c1230012007400f804f0026000c03480f515fe2314574859f0ab6347c5f58e650a9a2a34562818303a2282409180f70166365c3e4827d00be018408182610c2e024c3b3882f0e1609940a7841f1255004e091801301ea08fc57f4013803e33a40dd800b001e004c07b805f00c2184c014891315da393c57f40558246002400e801f002e0124027805500ba000c0398025018a1084031407381ea08f4562405d8a06203a02ac01d003e001c02a805d0012048c15a842100c6031405488a900ea0adc41180f71b2d018e00e801f000e015402e858d024613ec281800319d201d403b806301ea03f45d28a5f00fe04e412d807280ef2bf404981a90296096c5324075803a007c091802501ea03444de405d824628c451580f5078201061a380410939015600484a71009013e54d8aa1078212740a884211345012600b841b001100966748ba501ee1e3c02f4017803a005c003835b0261007e04c810e802f2a6403e801d0012048c00f84a7094228a456f8063183e005c07e83a115c62b64099802507a621b437786e706ca163c43b402595b20df4565401f803a2a6403e8123112e219c0108245003e28a401283a7091a017460540258246230c56f806301fa2b6409c8133011a0df41bf8381111e01dc448401f803a2a640108245009201f4091815500a6007c56f80631856044c57180f7005a018404c8808803f0e9c0be86ed18150076004801d07d2001c012808f1a4a2b2c5b686d5019e219a00ecd250012048c027801d004a007c5ac8006809f2db40cc401f814e106c569401d80122b2c04780d9000e00043a9800b1072013a004c009003a03b402f86170c26043c04c8141153e349403a8a63042e096c0a5401d8012043c04c80ed00be051c0448b571a4a0532004c12300122bdc03180f502b6035457d801f1516015400e80af15ce01fc2a888ae80ab048c0048af700c603d406a815b15f6015405780d303c9007e54f8ce90006007c64e81c1004e062457c80930359034e648807f19d232740138dac815f048c03183c101fa1ee203fc56b0ade184c2df805e8083054407940098246002402088a8803f303464e400982be2be400f81230b3e01fc06980fb0246167c014892d024e3274606802700121f340d680af035204840ec891f0f9101fe24286130c36156c63c805e8053048c674807f047e03dc0c981450c26017a00fc48502c22b74148801f111209d421189ba803f057c57c8029003e184c069401f8246007c069c0f700bd00a604980d2803f185c6748029003e339c078416182be2be46f780f700be184c30a816115a22b9c09183b9000e0e541be8867091221da0b0c3570671057e29580e482bb2af454b82db144d056e07a8ca282b3240c31b8878809f013c067887882af1e4c31b878081cb03dc03040df801e002c09081df0ad1032e07280a11206037a00dc01b0195031600d80c48013350400440ab81560022046c08d0011024600d8090818f006c063404b809600220a9c01b02f1053e00d8228829b006c1b3414b80360f7a0a4c01b0545051e00d83128287006c5e9414187ca002209fc2ef001104f6184800882770bdc00440f381e6002209cc2a9001104de00d881e826b242c00440e181c20022099c8ad001104c62578008825b006c6c1412b9cf20022094c01b179d049e00d8b52824b395400441238e7e002208fc01b10e1047672280088237179400441199c22002208bcb7b0011045600d86328227006c5cc4111971e0022087cb650011043622780088217113400441098c8a0022083c64b001103ee2fd800881ef17a400440ed8bce0022072c01b1059037e00d882881ab006c12a40cd803620da054c01b106902662a08008812f006c12840938a860022030c6010011017e2ff80088073006c3d8403180361eba010c01b1061007600d883a80330a2c004401185860022003c0090022113c39f88190012006c008844f0e7e00842a0801d14c200640038af50b3e2d4c2c18a9d037a00e400140198012006c00880210a8600740308a60800f002400880210a82007453080971ba207942c681a1033a067c227873f0b0625f400c800300be2a242b4803106ae088c0908acf15b61ad404982fd000d006600480110042150444f81bb003203d43fa4097801200440108543101500e603f819302cd00860108af2803b0024008802115e6150c00e85e900722bc40138455015d00e60048011089e2bbc0108af308360d5c56d4021801200e4008401d80120044227808d0012006c0088543003a2984010806184a20dd454e825b05e90086004801d002222b40108a8919d2) (ReplayFast.packedGroup 6 0xc8009021a000408b8013000604d4025833105aa022400480130002000c09a81170a26012c182850901720014198810905aa04ec06e8d2516da021c07f83530041001600082cd01ee009c02c80b48007000400982cd056a0024043811701fe042401480d701c6039c0038d25006a000c09d82850062003416a800f0022027466c8015004e083400280430f5a009400d800a802b06ac07c82771685004600082cd0012021c08b80ff0042009c2ae81ab024a165413780c90185003e000800901ae00d4692808701fe0d4c01080eb004d00360048087000203fc08e859b01c20e5c01380208007002406b800100260b3400f80371a4a00d40018009010e000407f810901ee0b5c1cd84f5035e00aa001c0010006046c692800901fe045c014800701c6003c07380d701ee004401f8281061a0db422b803d0019000e000800901ae00dc001801f00260b4c07b80170502098400e8067005e168c00a8377061900766928001059a03fc6068032802f004465d80848027002400080f70026035c095851d016204fa009c0090002045c088850f01ae09ea007c04d12b9000600b80008007003c07b80b3113e028a000c00101ee0024001801d0202021c06b80e301ce008c6928035007a001c04e818f015600c4009850b0a2606e401080c7005a147406580bb03d60092010c20d0041004e0008003003a040400480d701c6039c01e8031010e008c692809d006a04ac69980c705660082001c009021a000c000808b02a60024071809f0202004c04380d70ff2349460680a1004a23b452d4013930e05245184003800204044058009010e1fe400980a1100a002407380d7000200d406d803b0a1e000c0958da50226047c6ec8c0d0089004e00081010012035c0188013006b04a40968233025500c607b800901ba00fa009cd2500b6001c00480e701c6035c01c8031006a004c30f806300e100e652b8953143624444d188ed0d0100d6692800901ce038c06b80310026085c2c480708063252c4cb8a691426025409783a90442196a015c5850041009e07b8daf050202f413d4025936a257448d8681144d003647e81568003009c004810d01ee035c69280370002097c34a8119050231ec65d8ce900de0224006808b06a6336422c82a6801b08340048087021a0082005c08314b9000600480d7006e038c0868d2501ce009c07b8001025609fc28e8cbb19d2098419c80f3109e35cc649806500d203d40028035001a0144003802d001600e431b80308017331c1cb809d014a08aa000c0270012043408f809100020fc4004810d1a4a035c01b8035001600cc1cc8547015500060048087004e043469280d7006e047c01a800b00660a1444f800301220ce415a82650a8e1d340128001005618140e080a909761b1a019c009010e043427a82d70736312c2c28a2f0041009e004810d01ee009c06b8035006600dc020827b015a047a020cc7b174a2fe2016c05301060572014c09f0136046a012c89707d21d24003402380a20fa40738d2501c624cc6b7402187d2001c01080050f6d007e2a38116803b043400440178216002600e800906b60392009c8ed00ad002600480ed021e026402a805e8013007407b806106ae005c07b8061012614ac09e8097000e004c004801f00ee2a8200fc13d024603d40204009802e06a400484a10f4e106c52e4013827a005c04b801f06be0da4009401f802e03dc0308093003e1fa409e81230b3e017c30a805d0bc20f2c2428ca5050a09940f2892a803f005c07b8061012606a402f86150c2604f404b805d0bc2007c12f8023004a1634014827d008e0ad4040828504ca0e543858718804b097c03680f700be185c30a86130246037c0dd827d0ace01fc06380ee804704f403e401f80da03dc02f8613027a005c04b801f032e01ec1af8012803f048c04880f700be184c030801700520f0c3e481b3017d005e02e86050246013c07b813d0006017c0308009003a007c04985e100ea01ac1d08147004a16341e383c90b3e00b400980170602106c31388c515421d5c10e84190092045413e82590e4614040c2802301d101266378cf509be350a016c0f700be009403a83c3077a0232012c075003a0094242802d07b601ca016c025090a01d40a3813d001200b4009835f00920f2a016c0f7003a0d5c030402581ee0074030835700ea03dc00e805f0c26185c30a802515fe0eec1e0808f005a020470f83fb00160302016c0f700c20074049807500ce048c03c8091004a2bfc01683bb0782023c6c4813d119201742f082651255023e07b805f011b1854174402580ba007400f8079024601d40488067004a0f6c0f2802d126d009603a814700ce007400f813d001201740248013000e009401681e480f303dc02f8075028e01b4030801d0126185c309813d009e365c3e481b300f202dc2b3807d86be0dac009407580ea007407b806106b601ce003801d01ee01841ab813d001201cc03e8adf084226f203ec4a1100901ce09e800901a201cc4024075827a013c091824c803b04f400e4073894e128451840638b120e7a027c063009e050c0a38bf4809f01cc07b805f0c2e184c030813d009e03c2039c0f700c204f4039406381ee04f402f80610c26185c031807399d2026400e40638066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21002 : (runProg 6 (evenMask 217) (s21002,get4 s21002 0) p21002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h109 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21002 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5398 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z7346,Z1108,Z1108⟩,(R u121 (R u109 Z2126 109) 121),Z3121⟩,⟨⟨(R u71 Z362 71),Z5778,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1391 91),(R Z7633 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u126 Z2393 126),Z3422⟩,⟨⟨(R u109 Z644 109),(R Z6936 u28 28),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),(R Z7768 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629,Z3718⟩,⟨⟨(R u1 Z819 1),Z7184,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1927,(R u126 Z2806 126),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5548 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z7437,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2198 43),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5860 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1495 u125 125),(R Z7694 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2459,Z3473⟩,⟨⟨Z700,(R Z6996 u28 28),Z700,Z700⟩,⟨Z1738,Z7824,Z1738,Z1738⟩,Z2661,Z3805⟩,⟨⟨(R u20 Z880 20),Z7237,(R u20 Z880 20),(R u20 Z880 20)⟩,Z1977,(R Z2873 u120 120),(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5657,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1175 71),(R Z7464 u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2279,(R Z3261 u125 125)⟩,⟨⟨(R Z491 u90 90),Z6519,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1580 91),(R Z7736 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2504,Z3608⟩,⟨⟨(R u71 Z733 71),Z7064,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1820,Z2700,Z3868⟩,⟨⟨(R u20 Z977 20),(R Z7256 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2018 71),(R u121 Z2956 121),Z5299⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5715,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7526 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R u109 Z2346 109) u125 125),Z3337⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z6894,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7752 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2560,Z3649⟩,⟨⟨(R Z783 u12 12),(R Z7132 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1893 u5 5) u45 45),Z2758,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),Z7273,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2067,(R u57 (R u43 Z3030 43) 57),(R (R Z5352 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5403 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R Z7359 u28 28),Z1119,Z1119⟩,Z2157,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z5785,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u91 Z1427 91),(R Z7647 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u43 Z2407 43),Z3428⟩,⟨⟨Z654,(R Z6961 u28 28),Z654,Z654⟩,⟨(R u65 Z1703 65),Z7778,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2642,Z3757⟩,⟨⟨(R u65 Z843 65),(R Z7194 u98 98),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,(R u126 Z2818 126),Z5017⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5602,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z7446 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2213 43),(R Z3233 u64 64)⟩,⟨⟨Z436,(R (R Z5867 u56 56) u120 120),Z436,Z436⟩,⟨(R u126 Z1530 126),Z7701,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2475 u64 64),Z3503⟩,⟨⟨Z704,(R Z7012 u98 98),Z704,Z704⟩,⟨(R u43 Z1773 43),Z7843,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2665,Z3830⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7241,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1987 7),(R u57 Z2938 57),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z291,(R (R Z5669 u56 56) u120 120),Z291,Z291⟩,⟨(R u20 Z1199 20),Z7473,(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2285,(R u126 Z3294 126)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z6565 u28 28),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1590 91),(R Z7740 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2509 57),Z3616⟩,⟨⟨(R u71 Z742 71),Z7081,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1829,(R (R Z2717 u84 84) u120 120),Z3876⟩,⟨⟨Z1032,Z7260,Z1032,Z1032⟩,(R u71 Z2023 71),(R u121 Z2963 121),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5739,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1369 91),(R Z7530 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u62 Z2364 62),Z3375⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z6898,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1641,(R Z7756 u28 28),Z1641,Z1641⟩,Z2586,Z3665⟩,⟨⟨(R u76 Z795 76),(R Z7148 u98 98),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u109 Z1899 109),(R Z2767 u125 125),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z1075 u69 69),Z7282,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R Z2077 u120 120),(R u121 (R u91 Z3048 91) 121),(R (R Z5366 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5411 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z7382,Z1125,Z1125⟩,Z2185,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5844 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z7656,Z1461,Z1461⟩,(R u109 Z2429 109),Z3445⟩,⟨⟨(R Z676 u30 30),(R Z6982 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1723,Z7788,Z1723,Z1723⟩,Z2648,Z3763⟩,⟨⟨(R u65 Z851 65),Z7199,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1965,(R Z2848 u56 56),Z5038⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z5635 u56 56) u120 120),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u71 Z1161 71),(R Z7450 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2245 43),Z3245⟩,⟨⟨(R Z462 u12 12),Z5871,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1542 126),Z7713,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2484,Z3517⟩,⟨⟨(R u7 Z713 7),Z7021,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1803,Z2674,Z3858⟩,⟨⟨Z917,Z7247,Z917,Z917⟩,(R u7 Z1995 7),(R u57 Z2943 57),Z5240⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5699 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7485,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2289 u107 107),(R Z3315 u120 120)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z6886,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1595,(R (R Z7744 u28 28) u98 98),Z1595,Z1595⟩,(R u121 Z2538 121),Z3633⟩,⟨⟨(R u71 Z749 71),Z7117,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u68 Z1851 68),Z2735,Z3880⟩,⟨⟨(R Z1049 u5 5),Z7264,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2052,(R u62 (R u57 Z2971 57) 62),(R (R Z5330 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,Z5748,Z334,Z334⟩,⟨(R u91 Z1379 91),(R (R Z7589 u28 28) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u126 (R u109 Z2377 109) 126),Z3384⟩,⟨⟨(R (R Z623 u5 5) u45 45),Z6906,(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,⟨Z1653,(R Z7760 u28 28),Z1653,Z1653⟩,Z2608,Z3691⟩,⟨⟨Z800,Z7157,Z800,Z800⟩,(R u109 Z1905 109),Z2772,Z4975⟩,⟨⟨Z1082,Z7287,Z1082,Z1082⟩,(R Z2081 u120 120),Z3071,(R (R Z5375 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z7433,Z1129,Z1129⟩,(R u43 Z2191 43),(R u126 Z3206 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5854 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R Z7690 u28 28),Z1484,Z1484⟩,Z2437,Z3469⟩,⟨⟨Z687,Z6991,Z687,Z687⟩,⟨Z1732,(R Z7814 u98 98),Z1732,Z1732⟩,Z2656,Z3782⟩,⟨⟨Z859,(R Z7217 u28 28),Z859,Z859⟩,(R Z1973 u98 98),Z2866,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5650 u56 56) u120 120),Z267,Z267⟩,⟨(R u71 Z1169 71),Z7456,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2254,Z3257⟩,⟨⟨(R u76 Z477 76),Z6087,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1563,Z7727,Z1563,Z1563⟩,Z2490,Z3528⟩,⟨⟨(R u7 Z720 7),Z7042,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1816 u67 67) u107 107),(R u20 Z2682 20),Z3862⟩,⟨⟨(R u91 Z961 91),(R Z7252 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u71 Z2010 71),(R u121 Z2951 121),Z5271⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5710,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z7518,Z1235,Z1235⟩,(R u109 Z2339 109),Z3321⟩,⟨⟨(R u76 Z582 76),Z6890,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1606,(R Z7748 u28 28),Z1606,Z1606⟩,(R u121 Z2547 121),Z3642⟩,⟨⟨Z773,Z7121,Z773,Z773⟩,(R u68 Z1862 68),Z2744,Z3884⟩,⟨⟨Z1056,(R Z7268 u98 98),Z1056,Z1056⟩,(R Z2056 u56 56),(R u57 Z3019 57),(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5771 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1387 91),(R Z7593 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u126 Z2386 126),Z3412⟩,⟨⟨Z631,Z6912,Z631,Z631⟩,⟨Z1658,(R Z7764 u28 28),Z1658,Z1658⟩,Z2613,Z3710⟩,⟨⟨Z808,Z7169,Z808,Z808⟩,(R Z1920 u69 69),(R u62 Z2789 62),Z5002⟩,⟨⟨(R Z1101 u30 30),(R Z7297 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u57 (R u43 Z2099 43) 57),(R (R Z3097 u28 28) u64 64),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5399 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,Z7349,Z1109,Z1109⟩,(R u121 (R u109 Z2128 109) 121),Z3123⟩,⟨⟨(R u71 Z363 71),(R (R Z5780 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1392 91),Z7634,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u126 Z2394 126),Z3424⟩,⟨⟨(R Z646 u69 69),Z6939,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1698 65),(R Z7769 u98 98),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632,Z3719⟩,⟨⟨(R u1 Z823 1),Z7191,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1928,(R u126 Z2807 126),Z5011⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5578 u56 56) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1141 7),Z7440,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2207 43),Z3211⟩,⟨⟨(R u65 Z428 65),(R (R Z5861 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R Z7695 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2461,Z3475⟩,⟨⟨Z701,(R Z6997 u28 28),Z701,Z701⟩,⟨Z1765,Z7826,Z1765,Z1765⟩,Z2662,Z3806⟩,⟨⟨Z897,(R Z7238 u28 28),Z897,Z897⟩,(R u7 Z1981 7),(R Z2874 u120 120),(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z5660 u56 56) u120 120),Z287,Z287⟩,⟨Z1182,(R Z7467 u98 98),Z1182,Z1182⟩,(R u76 Z2281 76),(R Z3263 u125 125)⟩,⟨⟨Z493,(R Z6543 u28 28),Z493,Z493⟩,⟨Z1583,(R Z7737 u28 28),Z1583,Z1583⟩,Z2505,Z3611⟩,⟨⟨(R u71 Z736 71),(R Z7074 u98 98),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1821,Z2706,Z3873⟩,⟨⟨(R u20 Z983 20),(R Z7257 u98 98),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u71 Z2019 71),(R u121 Z2957 121),(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7527 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2348,Z3341⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z6895,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1634,(R Z7753 u28 28),Z1634,Z1634⟩,Z2576,Z3651⟩,⟨⟨Z787,(R Z7135 u28 28),Z787,Z787⟩,(R Z1894 u5 5),Z2761,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R Z1072 u69 69),Z7274,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2069,(R u57 (R u43 Z3032 43) 57),(R (R Z5356 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z7360 u28 28),Z1121,Z1121⟩,Z2159,(R u62 Z3181 62)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5786 u56 56) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z7648 u28 28),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R u43 Z2408 43),Z3430⟩,⟨⟨Z657,Z6971,Z657,Z657⟩,⟨(R u65 Z1704 65),Z7781,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2643,Z3758⟩,⟨⟨(R u65 Z845 65),Z7195,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1954,(R Z2821 u120 120),(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5605 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z7447 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2242,(R Z3234 u64 64)⟩,⟨⟨Z440,Z5868,Z440,Z440⟩,⟨(R u126 Z1535 126),(R Z7705 u98 98),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2477 u64 64),Z3505⟩,⟨⟨Z705,(R Z7015 u98 98),Z705,Z705⟩,⟨(R Z1788 u3 3),Z7845,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2666,Z3833⟩,⟨⟨(R Z913 u84 84),Z7243,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1990 7),(R u57 Z2939 57),(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,Z5670,Z292,Z292⟩,⟨Z1210,Z7479,Z1210,Z1210⟩,(R u76 Z2286 76),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z573 76),Z6695,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1591 91),(R (R Z7741 u28 28) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2512 57),Z3619⟩,⟨⟨(R u71 Z745 71),(R Z7085 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1830,(R (R Z2718 u84 84) u120 120),Z3877⟩,⟨⟨(R Z1044 u5 5),Z7261,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2024,(R (R u121 Z2964 121) u125 125),Z5308⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5740 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),(R Z7568 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u62 Z2365 62),Z3376⟩,⟨⟨(R u76 Z595 76),Z6899,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1643,(R Z7757 u28 28),Z1643,Z1643⟩,Z2590,Z3670⟩,⟨⟨(R u76 Z796 76),(R Z7151 u98 98),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1900,(R Z2769 u125 125),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z1076,Z7283,Z1076,Z1076⟩,Z2078,(R u121 Z3055 121),(R (R Z5367 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R Z7401 u28 28),Z1126,Z1126⟩,(R Z2186 u98 98),(R u126 Z3201 126)⟩,⟨⟨Z387,(R (R Z5847 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1469 u30 30),Z7672,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u109 Z2430 109),Z3446⟩,⟨⟨Z680,Z6983,Z680,Z680⟩,⟨Z1724,Z7791,Z1724,Z1724⟩,Z2649,Z3776⟩,⟨⟨(R u65 Z853 65),Z7200,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1966,(R Z2850 u56 56),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z5640 u56 56) u120 120),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u71 Z1163 71),(R Z7451 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 Z2247 43),Z3246⟩,⟨⟨(R u76 Z467 76),(R (R Z5872 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1546 126),Z7714,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2485,Z3519⟩,⟨⟨(R u7 Z714 7),Z7027,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1813 u67 67) u107 107),(R u20 Z2675 20),Z3859⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7248 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u7 Z1996 7),(R u57 Z2945 57),Z5262⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5702 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7491 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u109 Z2332 109),Z3317⟩,⟨⟨(R u76 Z579 76),Z6887,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1597 91),(R (R Z7745 u28 28) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2541 121),Z3635⟩,⟨⟨(R u71 Z751 71),(R Z7118 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1852,Z2740,Z3881⟩,⟨⟨Z1051,(R Z7265 u98 98),Z1051,Z1051⟩,(R Z2053 u56 56),(R u126 (R u121 Z2992 121) 126),(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5749,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R Z7590 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u126 (R u109 Z2380 109) 126),Z3385⟩,⟨⟨(R (R Z625 u5 5) u45 45),(R Z6909 u98 98),(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨Z1654,(R Z7761 u28 28),Z1654,Z1654⟩,(R Z2610 u98 98),Z3692⟩,⟨⟨(R u76 Z801 76),Z7158,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u109 Z1908 109),(R u62 Z2777 62),Z4992⟩,⟨⟨Z1088,Z7288,Z1088,Z1088⟩,(R Z2082 u120 120),(R Z3092 u64 64),(R (R Z5376 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5538,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z7434 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u43 Z2194 43),(R u126 Z3207 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5857 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z7691 u28 28),Z1485,Z1485⟩,(R u109 Z2441 109),Z3470⟩,⟨⟨Z692,(R (R Z6993 u28 28) u98 98),Z692,Z692⟩,⟨Z1734,Z7818,Z1734,Z1734⟩,Z2657,Z3784⟩,⟨⟨Z864,Z7227,Z864,Z864⟩,Z1974,Z2868,(R (R Z5051 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5651 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1171 71),Z7457,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2256,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z479 76),Z6095,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1568,Z7729,Z1568,Z1568⟩,Z2501,Z3530⟩,⟨⟨(R u7 Z722 7),(R Z7043 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1817 u67 67) u107 107),(R u20 Z2686 20),Z3863⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7253 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2012 71),(R u121 Z2952 121),(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5712,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1253 57),(R (R Z7523 u28 28) u98 98),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R u109 Z2342 109) u125 125),Z3324⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z6891 u28 28),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1614,(R Z7749 u28 28),Z1614,Z1614⟩,(R u121 Z2548 121),Z3644⟩,⟨⟨Z774,Z7127,Z774,Z774⟩,(R u68 Z1863 68),Z2748,Z3885⟩,⟨⟨Z1058,(R Z7270 u98 98),Z1058,Z1058⟩,Z2057,(R u57 Z3020 57),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5772,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1388 91),(R Z7594 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u126 Z2388 126),Z3413⟩,⟨⟨(R u109 Z632 109),Z6916,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,(R Z7765 u28 28),Z1659,Z1659⟩,Z2619,Z3712⟩,⟨⟨Z811,Z7173,Z811,Z811⟩,Z1924,(R u62 Z2790 62),Z5005⟩,⟨⟨Z1103,Z7298,Z1103,Z1103⟩,(R u121 (R u109 Z2115 109) 121),Z3102,(R (R Z5380 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z7357 u28 28),Z1114,Z1114⟩,Z2151,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z5783 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1393 91),Z7636,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2401,Z3425⟩,⟨⟨Z652,Z6945,Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z7772 u98 98),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2634,Z3726⟩,⟨⟨(R u1 Z827 1),(R Z7192 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1931,(R u126 Z2815 126),Z5014⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5583,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1143 7),Z7443,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2210 43),Z3231⟩,⟨⟨(R u65 Z430 65),(R (R Z5863 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R Z7696 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2463,Z3500⟩,⟨⟨Z702,(R Z6999 u28 28),Z702,Z702⟩,⟨(R u43 Z1767 43),Z7829,(R u43 Z1767 43),(R u43 Z1767 43)⟩,Z2663,Z3823⟩,⟨⟨Z909,Z7239,Z909,Z909⟩,(R u7 Z1984 7),(R Z2875 u120 120),(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨Z288,Z5665,Z288,Z288⟩,⟨(R u20 Z1187 20),Z7469,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u76 Z2283 76),(R u126 Z3291 126)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z6557 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z1585 91),(R Z7738 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2506,Z3613⟩,⟨⟨(R u71 Z739 71),Z7075,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1823,(R (R Z2714 u84 84) u120 120),Z3874⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z7258,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,(R u71 Z2021 71),(R u121 Z2961 121),Z5302⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5734,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z7528 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2360 62),Z3372⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z6896,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1637,(R Z7754 u28 28),Z1637,Z1637⟩,Z2581,Z3661⟩,⟨⟨Z788,Z7141,Z788,Z788⟩,(R (R Z1895 u5 5) u45 45),Z2764,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R Z1073 u69 69),Z7277,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2071,(R u121 Z3045 121),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5407 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,Z7366,Z1123,Z1123⟩,Z2160,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z5787 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u76 Z1439 76),(R Z7649 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u43 Z2420 43),Z3441⟩,⟨⟨Z663,(R Z6972 u28 28),Z663,Z663⟩,⟨(R Z1706 u98 98),Z7783,(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2645,Z3760⟩,⟨⟨(R u65 Z847 65),Z7197,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1959,Z2825,Z5019⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5614 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z7448 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2243 43),(R Z3235 u64 64)⟩,⟨⟨Z447,(R (R Z5869 u56 56) u120 120),Z447,Z447⟩,⟨(R u126 Z1536 126),(R Z7708 u98 98),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2480 u64 64),Z3512⟩,⟨⟨(R u7 Z707 7),Z7017,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,Z7850,Z1794,Z1794⟩,Z2668,Z3837⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7244,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1992 7),(R u57 Z2940 57),Z5231⟩⟩,⟨⟨⟨Z293,(R (R Z5690 u56 56) u120 120),Z293,Z293⟩,⟨Z1222,Z7482,Z1222,Z1222⟩,(R u76 Z2287 76),(R u126 Z3303 126)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z6884,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u91 Z1592 91),(R (R Z7742 u28 28) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2518 57),Z3620⟩,⟨⟨(R u71 Z746 71),(R Z7097 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1832,Z2719,Z3878⟩,⟨⟨(R Z1046 u5 5),Z7262,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2030,(R u62 (R u57 Z2966 57) 62),(R (R Z5311 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5744 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1376 91),(R Z7578 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u62 Z2367 62),Z3380⟩,⟨⟨Z599,Z6900,Z599,Z599⟩,⟨Z1649,(R Z7758 u28 28),Z1649,Z1649⟩,Z2599,Z3689⟩,⟨⟨(R u76 Z797 76),Z7153,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u109 Z1902 109),(R Z2770 u125 125),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1077,Z7284,Z1077,Z1077⟩,(R Z2079 u120 120),(R u121 (R u91 Z3057 91) 121),(R (R Z5368 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5414 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1127,(R Z7413 u28 28),Z1127,Z1127⟩,(R Z2187 u98 98),(R u126 Z3202 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5850 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),Z7684,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u109 Z2431 109),Z3449⟩,⟨⟨Z683,(R Z6984 u98 98),Z683,Z683⟩,⟨Z1726,Z7793,Z1726,Z1726⟩,Z2652,Z3778⟩,⟨⟨(R u65 Z854 65),Z7201,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1971 u98 98),Z2862,Z5040⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z5644 u56 56) u120 120),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1165 71),(R Z7453 u98 98),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 Z2248 43),Z3247⟩,⟨⟨(R u76 Z470 76),Z6030,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1553,Z7717,Z1553,Z1553⟩,Z2488,Z3521⟩,⟨⟨(R u7 Z716 7),Z7030,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1814 u67 67),Z2680,Z3860⟩,⟨⟨(R u91 Z954 91),(R (R Z7249 u28 28) u98 98),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u7 Z1997 7),(R u57 Z2946 57),Z5264⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5705 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7502 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u109 Z2334 109),Z3318⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z6888,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u91 Z1598 91),(R (R Z7746 u28 28) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2542 121),Z3637⟩,⟨⟨Z758,Z7119,Z758,Z758⟩,(R u68 Z1853 68),Z2741,Z3882⟩,⟨⟨Z1053,(R Z7266 u98 98),Z1053,Z1053⟩,(R Z2054 u56 56),(R u126 (R u121 Z2996 121) 126),(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5750 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1384 91),(R Z7591 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u126 (R u109 Z2382 109) 126),Z3386⟩,⟨⟨Z626,Z6910,Z626,Z626⟩,⟨Z1655,(R Z7762 u28 28),Z1655,Z1655⟩,(R Z2611 u98 98),Z3696⟩,⟨⟨(R u76 Z802 76),Z7163,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1909,(R u62 Z2780 62),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R Z1098 u30 30),Z7289,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2083,(R (R Z3093 u28 28) u64 64),(R (R Z5377 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5539 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),Z7435,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u43 Z2196 43),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z421 65),Z5858,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z7692 u28 28),Z1487,Z1487⟩,(R Z2452 u107 107),Z3471⟩,⟨⟨Z693,(R Z6994 u28 28),Z693,Z693⟩,⟨Z1735,Z7822,Z1735,Z1735⟩,Z2658,Z3789⟩,⟨⟨(R u20 Z868 20),Z7229,(R u20 Z868 20),(R u20 Z868 20)⟩,(R Z1975 u98 98),Z2869,(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5652,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1172 71),Z7458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2259,(R Z3259 u125 125)⟩,⟨⟨(R u76 Z481 76),(R Z6410 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1578 u27 27),(R (R Z7733 u28 28) u98 98),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2502,Z3591⟩,⟨⟨(R u7 Z723 7),Z7044,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1818,Z2694,Z3864⟩,⟨⟨(R u20 Z971 20),(R Z7254 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2013 71),(R u121 Z2953 121),Z5275⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5713,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),(R Z7524 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R u109 Z2344 109) u125 125),Z3326⟩,⟨⟨(R u76 Z584 76),Z6892,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7750 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2550 121),Z3645⟩,⟨⟨(R Z779 u12 12),(R (R Z7129 u28 28) u98 98),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u68 Z1864 68),Z2755,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z1060,(R Z7271 u98 98),Z1060,Z1060⟩,Z2058,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5775,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1389 91),(R Z7595 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u126 Z2390 126),Z3415⟩,⟨⟨(R u109 Z635 109),(R Z6922 u28 28),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),(R Z7766 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620,Z3713⟩,⟨⟨(R u1 Z814 1),Z7179,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1925,(R u62 Z2792 62),Z5007⟩,⟨⟨Z1105,Z7300,Z1105,Z1105⟩,(R u121 Z2117 121),Z3119,(R (R Z5381 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5402 u26 26) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1118,(R Z7358 u28 28),Z1118,Z1118⟩,Z2154,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5784,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z7639,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,(R u43 Z2406 43),Z3427⟩,⟨⟨Z653,(R Z6949 u28 28),Z653,Z653⟩,⟨(R u65 Z1701 65),Z7777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2635,Z3756⟩,⟨⟨(R u65 Z840 65),Z7193,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1936,(R u126 Z2816 126),Z5016⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5595 u56 56) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1145 7),(R (R Z7445 u28 28) u98 98),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2212 43),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5866 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),Z7700,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2472,Z3501⟩,⟨⟨Z703,(R Z7009 u98 98),Z703,Z703⟩,⟨(R u43 Z1770 43),Z7831,(R u43 Z1770 43),(R u43 Z1770 43)⟩,Z2664,Z3824⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7240 u98 98),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1986 7),(R Z2876 u120 120),(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5666,Z290,Z290⟩,⟨(R u20 Z1193 20),Z7470,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u76 Z2284 76),(R u126 Z3293 126)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z6562 u28 28),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1586 91),(R Z7739 u28 28),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2507,Z3615⟩,⟨⟨(R u71 Z740 71),Z7077,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1824,(R (R Z2715 u84 84) u120 120),Z3875⟩,⟨⟨Z1023,Z7259,Z1023,Z1023⟩,(R u71 Z2022 71),(R u121 Z2962 121),(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5735 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z7529 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2362 62),Z3373⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z6897,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1640,(R Z7755 u28 28),Z1640,Z1640⟩,Z2582,Z3663⟩,⟨⟨(R u76 Z790 76),(R Z7145 u98 98),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z1897 u5 5) u45 45),(R Z2766 u125 125),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z1074 u69 69),Z7278,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2074,(R u121 Z3046 121),(R (R Z5363 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z7378,Z1124,Z1124⟩,(R Z2183 u98 98),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5840 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,(R Z7650 u28 28),Z1447,Z1447⟩,(R Z2425 u45 45),Z3443⟩,⟨⟨(R Z675 u30 30),Z6981,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1720,Z7787,Z1720,Z1720⟩,Z2646,Z3762⟩,⟨⟨(R u65 Z849 65),Z7198,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1960,Z2836,Z5020⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z5615,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u71 Z1158 71),(R Z7449 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2244 43),Z3243⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5870 u56 56) u120 120),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u126 Z1541 126),(R Z7711 u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2482,Z3515⟩,⟨⟨(R u7 Z710 7),Z7018,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1797,Z2669,Z3854⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7246,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1993 7),(R u57 Z2942 57),Z5236⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5691,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1229 u84 84),Z7484,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u76 Z2288 76),(R u126 Z3306 126)⟩,⟨⟨(R u76 Z576 76),Z6885,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1594,(R (R Z7743 u28 28) u98 98),Z1594,Z1594⟩,(R u121 Z2535 121),Z3632⟩,⟨⟨(R u71 Z748 71),Z7107,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1850,Z2723,Z3879⟩,⟨⟨(R Z1047 u5 5),Z7263,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2041,(R u62 (R u57 Z2970 57) 62),(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5747 u56 56) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u91 Z1378 91),(R Z7588 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u62 Z2368 62),Z3382⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z6902,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨Z1650,(R Z7759 u28 28),Z1650,Z1650⟩,(R Z2607 u98 98),Z3690⟩,⟨⟨Z799,Z7154,Z799,Z799⟩,Z1903,(R Z2771 u125 125),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z1079,Z7286,Z1079,Z1079⟩,(R Z2080 u120 120),(R u121 (R u91 Z3059 91) 121),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),Z35,Z35⟩,⟨Z1128,Z7423,Z1128,Z1128⟩,(R Z2188 u98 98),(R u126 Z3203 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5851 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),(R (R Z7689 u28 28) u98 98),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2435,Z3452⟩,⟨⟨Z684,Z6985,Z684,Z684⟩,⟨Z1729,(R Z7802 u98 98),Z1729,Z1729⟩,Z2655,Z3780⟩,⟨⟨(R u65 Z856 65),(R Z7205 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1972 u98 98),Z2865,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5647 u56 56) u120 120),Z247,Z247⟩,⟨(R u71 Z1167 71),Z7454,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2250 43),Z3256⟩,⟨⟨Z473,Z6083,Z473,Z473⟩,⟨Z1557,Z7719,Z1557,Z1557⟩,Z2489,Z3525⟩,⟨⟨(R u7 Z719 7),Z7038,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1815 u67 67) u107 107),(R u20 Z2681 20),Z3861⟩,⟨⟨(R u91 Z958 91),(R Z7250 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u71 Z2007 71),(R u57 Z2948 57),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5706 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7512 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u109 Z2336 109),Z3319⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z6889,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1603,(R (R Z7747 u28 28) u98 98),Z1603,Z1603⟩,(R u121 Z2544 121),Z3641⟩,⟨⟨Z762,(R Z7120 u98 98),Z762,Z762⟩,(R u68 Z1854 68),Z2743,Z3883⟩,⟨⟨Z1054,(R Z7267 u98 98),Z1054,Z1054⟩,(R Z2055 u56 56),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5751 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1386 91),(R Z7592 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u126 (R u109 Z2384 109) 126),Z3390⟩,⟨⟨(R u109 Z629 109),Z6911,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1657,(R Z7763 u28 28),Z1657,Z1657⟩,(R Z2612 u98 98),Z3708⟩,⟨⟨(R u76 Z803 76),Z7166,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u109 Z1914 109),(R u62 Z2781 62),Z5000⟩,⟨⟨(R Z1100 u30 30),Z7291,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u57 (R u43 Z2086 43) 57),(R (R Z3094 u28 28) u64 64),(R (R Z5378 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5547,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z7436 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2197 43),(R u126 Z3209 126)⟩,⟨⟨(R u65 Z422 65),Z5859,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,(R Z7693 u28 28),Z1490,Z1490⟩,Z2454,Z3472⟩,⟨⟨Z699,(R Z6995 u28 28),Z699,Z699⟩,⟨Z1736,Z7823,Z1736,Z1736⟩,Z2660,Z3803⟩,⟨⟨(R u20 Z877 20),Z7234,(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z1976 u98 98),(R Z2872 u120 120),(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5653,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1174 71),(R Z7461 u98 98),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2268 u12 12),(R Z3260 u125 125)⟩,⟨⟨Z484,(R Z6495 u28 28),Z484,Z484⟩,⟨(R Z1579 u27 27),(R Z7734 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2503,Z3606⟩,⟨⟨(R u7 Z725 7),Z7051,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1819,Z2695,Z3866⟩,⟨⟨(R u20 Z974 20),(R Z7255 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2016 71),(R u121 Z2955 121),(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5714 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7525 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R u109 Z2345 109) u125 125),Z3333⟩,⟨⟨(R u76 Z585 76),(R Z6893 u98 98),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7751 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2551 121),Z3647⟩,⟨⟨(R Z780 u12 12),(R Z7130 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1871,Z2757,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z1067,Z7272,Z1067,Z1067⟩,Z2061,(R u57 Z3029 57),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),Z5777,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u91 Z1390 91),(R Z7596 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u126 Z2391 126),Z3420⟩,⟨⟨(R u109 Z641 109),Z6935,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1666 1),(R Z7767 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623,Z3716⟩,⟨⟨(R u1 Z817 1),Z7183,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1926,(R u126 Z2803 126),Z5008⟩,⟨⟨Z1107,(R Z7322 u28 28),Z1107,Z1107⟩,(R u121 Z2119 121),Z3120,(R (R Z5397 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21002 ok21002)
