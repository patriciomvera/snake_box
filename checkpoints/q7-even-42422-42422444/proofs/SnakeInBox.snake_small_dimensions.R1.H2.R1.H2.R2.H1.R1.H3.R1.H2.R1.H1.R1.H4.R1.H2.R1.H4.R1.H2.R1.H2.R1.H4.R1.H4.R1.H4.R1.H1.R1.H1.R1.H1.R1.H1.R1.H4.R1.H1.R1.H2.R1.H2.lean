import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s23620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14630469639) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 8043735281518988918842) (lf 14966579351) (lf 14966579351)) (node (lf 114362968260748) (lf 693636808805924886) (lf 114362968260748) (lf 114362968260748)) (lf 1007675)) (node (node (lf 1269899) (lf 100066027552796) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 112163608428616) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 7674737338654227218470) (lf 52232775720983) (lf 52232775720983)) (lf 3326241)) (node (node (lf 1204243) (lf 1053954470104891432) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1035947769116541018) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 8781560015069509140550) (lf 122610177917086) (lf 122610177917086)) (lf 3473749)) (node (node (lf 119307817394325) (lf 981879284820557868) (lf 119307817394325) (lf 119307817394325)) (node (lf 98531217785703672605851654) (lf 792708305771692040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315693613) (lf 83571944439832))) (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (node (lf 88521156264080) (lf 128655343566906) (lf 88521156264080) (lf 88521156264080)) (node (lf 14966989007) (lf 7969930271034297679894) (lf 14966989007) (lf 14966989007)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 918820094346887196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1026932871938097228) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 101166881472560) (lf 66526426882073) (lf 66526426882073)) (lf 3424565)) (node (node (lf 1946329107) (lf 15704342568) (lf 1946329107) (lf 1946329107)) (node (lf 104466155454618) (lf 125352782266468) (lf 104466155454618) (lf 104466155454618)) (lf 15772442819) (lf 3514795)) (node (node (lf 85232590957989897477251082) (lf 102266795671606) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 44535120437257) (lf 7674737322161552801800) (lf 44535120437257) (lf 44535120437257)) (lf 1958121) (lf 9060679720))) (node (node (node (lf 172037) (lf 1053925882802470936) (lf 172037) (lf 172037)) (node (lf 6778363945) (lf 1035940071326974016) (lf 6778363945) (lf 6778363945)) (node (lf 114912724066449) (lf 891800691847544864) (lf 114912724066449) (lf 114912724066449)) (lf 3260685)) (node (node (lf 1433745) (lf 8634103132980131954716) (lf 1433745) (lf 1433745)) (node (lf 450611) (lf 1053954471447314508) (lf 450611) (lf 450611)) (node (lf 51133398278219) (lf 972881985465417790) (lf 51133398278219) (lf 51133398278219)) (lf 3440961)) (node (node (lf 954848893111279748) (lf 8412553061706957799468) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 860289795624386718) (lf 666607516205088776) (lf 860289795624386718) (lf 860289795624386718)) (lf 13208400238163494748198) (lf 3359091)) (node (node (lf 18143888187405) (lf 8633995060882726027318) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044949476249747592) (lf 828750301761896460) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1007699) (lf 981886982677020730))) (node (node (node (lf 1122313) (lf 85766202261532) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 119855223881792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569875) (lf 101166210170918) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 2214731785) (lf 1026922976333217832) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 15435874390) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410617757850) (lf 127557845844056) (lf 120410617757850) (lf 120410617757850)) (lf 3490121)) (node (node (lf 18143619768329) (lf 8043699245025388494892) (lf 18143619768329) (lf 18143619768329)) (node (lf 1017928978064261315) (lf 7453205256490795139080) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 1925227) (lf 3416479)) (node (node (lf 2214846487) (lf 100064014827574) (lf 2214846487) (lf 2214846487)) (node (lf 129207314768067) (lf 828753600833699860) (lf 129207314768067) (lf 129207314768067)) (lf 8121147479) (lf 981896874993221643)))) (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 12482953274) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436465227) (lf 7305658333195195957270) (lf 5436465227) (lf 5436465227)) (lf 208915397443676)) (node (node (lf 81000833945388945089052676) (lf 8633913981795782049820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11812577420) (lf 119860189937736) (lf 11812577420) (lf 11812577420)) (node (lf 47834326425623) (lf 1044953871946547238) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 1812127763) (lf 14227767336) (lf 1812127763) (lf 1812127763)) (node (lf 12416630936) (lf 126459138850916) (lf 12416630936) (lf 12416630936)) (node (lf 7181475939) (lf 1044953874094030918) (lf 7181475939) (lf 7181475939)) (lf 3178841)) (node (node (lf 101715631349897) (lf 128654404042796) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486430125394151096454) (lf 101164197117960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438324303) (lf 954848888546885639))) (node (node (node (lf 1597579) (lf 10200875032) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 1035930177333149754) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 828750302701420570) (lf 16040714443) (lf 16040714443)) (lf 3514795)) (node (node (lf 139275) (lf 954848890963263516) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 8412697194487219961932) (lf 12819226791) (lf 12819226791)) (node (lf 12691760790363645214744) (lf 7969849220534656024624) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3359031)) (node (node (lf 5704491029) (lf 126451891093544) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211759) (lf 891789700288266252) (lf 35738356211759) (lf 35738356211759)) (lf 6778806341) (lf 3359079)) (node (node (lf 120407060603027) (lf 837769594302578742) (lf 120407060603027) (lf 120407060603027)) (node (lf 119311039013063) (lf 1044946173351772168) (lf 119311039013063) (lf 119311039013063)) (lf 1958065) (lf 954857684640038923))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923201055637508) (lf 14227767360) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5839167571) (lf 891813892027105312) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 1302663) (lf 1053928083168247836) (lf 1302663) (lf 1302663)) (node (lf 3691405347) (lf 119860995244116) (lf 3691405347) (lf 3691405347)) (node (lf 50033349713947) (lf 114361557975108) (lf 50033349713947) (lf 50033349713947)) (lf 3178821)) (node (node (lf 84023517546408279848181766) (lf 837764097147093036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 175926222913568) (lf 8781316786604770230280) (lf 175926222913568) (lf 175926222913568)) (lf 135805726941383) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 1026920777310191670) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829174317131) (lf 127552744407052) (lf 58829174317131) (lf 58829174317131)) (lf 679987) (lf 116553870213131))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658653724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 983104) (lf 3288670247) (lf 3288670247)) (node (lf 51133264076821) (lf 891813892429758502) (lf 51133264076821) (lf 51133264076821)) (lf 3162395)) (node (node (lf 5436088337) (lf 116553870213160) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 1053967664244621398) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820749) (lf 1044957172092092478) (lf 6241820749) (lf 6241820749)) (lf 3293515)) (node (node (lf 48929945329673) (lf 954857684774584364) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042021443) (lf 828753600028393480) (lf 55531042021443) (lf 55531042021443)) (lf 109412288176133265261412394) (lf 3539325)) (node (node (lf 4228112411) (lf 12482773050) (lf 4228112411) (lf 4228112411)) (node (lf 8634058123378647646346) (lf 891813891221798932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523800631) (lf 14227767303)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 10625473221738958618640) (lf 102263037804602) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5302214727) (lf 891813891356016662) (lf 5302214727) (lf 5302214727)) (lf 14093884496544902529086)) (node (node (lf 112709673787525) (lf 85767678853148) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 13422755912) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 12348588074) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309867)) (node (node (lf 14161191059) (lf 128649974693928) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 128658296356966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181459523) (lf 8191291228506517274698) (lf 7181459523) (lf 7181459523)) (lf 3359067)) (node (node (lf 6789122479188201341064) (lf 1035922480349102124) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1646665) (lf 127555697967112) (lf 1646665) (lf 1646665)) (lf 13503584176538181550126) (lf 10470088732))) (node (node (node (lf 7158066364012550996100) (lf 774702704563159064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 954873077803057216) (lf 3422904355) (lf 3422904355)) (node (lf 1712209) (lf 792718200034115610) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 647185) (lf 85770363387932) (lf 647185) (lf 647185)) (node (lf 35737416572945) (lf 128656551526476) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564360392) (lf 127555160539184) (lf 14564360392) (lf 14564360392)) (lf 3359035)) (node (node (lf 117108525670547) (lf 7527091331768779194412) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216672815) (lf 7674476113383164837896) (lf 69823216672815) (lf 69823216672815)) (lf 1876194) (lf 3391851)) (node (node (lf 6862900449933387776138) (lf 12214337590) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 119310502125705) (lf 8781623031379431981064) (lf 119310502125705) (lf 119310502125705)) (lf 15638077617) (lf 11543830572))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 125351037157440) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839151123) (lf 7969849211738563002400) (lf 5839151123) (lf 5839151123)) (lf 3326223)) (node (node (lf 1695903) (lf 11543085096) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 128657088397396) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 936857586492899398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293509)) (node (node (lf 711652314142883974) (lf 1035922479140831276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5570601027) (lf 7674521149379438624776) (lf 5570601027) (lf 5570601027)) (lf 9076843046387410583718) (lf 3449251)) (node (node (lf 88521223348365) (lf 125356540198966) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 1044943974596919308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023603) (lf 954873077803057159))) (node (node (node (lf 900799099506311300) (lf 774704903586414620) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58826892337187) (lf 125352379449408) (lf 58826892337187) (lf 58826892337187)) (node (lf 12544200348022960848916) (lf 999900283486847014) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3293467)) (node (node (lf 11879456909) (lf 128649974513704) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 128651317035094) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909938767) (lf 127556636950596) (lf 52232909938767) (lf 52232909938767)) (lf 3490125)) (node (node (lf 101715094462613) (lf 954857687458938924) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 7674593206973476683784) (lf 55531042086981) (lf 55531042086981)) (lf 130857656139978) (lf 3441023)) (node (node (lf 10805829787) (lf 102263037624378) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 127553281490964) (lf 44535388921869) (lf 44535388921869)) (lf 16577781943) (lf 1026937269984591883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 983051) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 8634058113476532584506) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7449731143) (lf 936831191234412566) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 95118293049477) (lf 85770363207708) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 8412670172889455689804) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 909835981346619434) (lf 66526426882133) (lf 66526426882133)) (lf 3244337)) (node (node (lf 12013756563) (lf 119854821228584) (lf 12013756563) (lf 12013756563)) (node (lf 12752216242) (lf 15704506474) (lf 12752216242) (lf 12752216242)) (node (lf 15369789603) (lf 1044957173836922968) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 1269787) (lf 94566456688684) (lf 1269787) (lf 1269787)) (node (lf 48933703852103) (lf 909801896486141960) (lf 48933703852103) (lf 48933703852103)) (lf 16040911055) (lf 116553870016523))) (node (node (node (lf 4630585349) (lf 102264782405656) (lf 4630585349) (lf 4630585349)) (node (lf 335907) (lf 112155958018112) (lf 335907) (lf 335907)) (node (lf 1513254010252492816) (lf 7674737332057157451802) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326217)) (node (node (lf 81605370723245044590002182) (lf 126454307012636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 1026932873683042380) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7969930285327948841008) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 117108525670533) (lf 819749698637578284) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015844192430) (lf 5903624711100845686792) (lf 105015844192430) (lf 105015844192430)) (lf 65428391780423) (lf 3285391)) (node (node (lf 1286173) (lf 900819989488533558) (lf 1286173) (lf 1286173)) (node (lf 128107132035209) (lf 7305577262904345001996) (lf 128107132035209) (lf 128107132035209)) (lf 974947) (lf 918836583665713163))) (node (node (node (lf 1122439) (lf 10201579544) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1026940568519524416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698586323) (lf 127554086797344) (lf 14698586323) (lf 14698586323)) (lf 3277077)) (node (node (lf 1140957193) (lf 100064014286888) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 1053958869493825620) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 972888582535184458) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 1253401) (lf 109962706092076) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 7305604282303086018568) (lf 14161600707) (lf 14161600707)) (lf 128108608659657) (lf 3187075)) (node (node (lf 86321998758028) (lf 12214845494) (lf 86321998758028) (lf 86321998758028)) (node (lf 129206509478091) (lf 8781325800401094754324) (lf 129206509478091) (lf 129206509478091)) (lf 135255098540210) (lf 1053952273028038728))) (node (node (node (lf 221195) (lf 8486276978811053899804) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 128650914381888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761551708308) (lf 891803990382641190) (lf 118761551708308) (lf 118761551708308)) (lf 3178785)) (node (node (lf 14026940553) (lf 954875276826345512) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 14630715482) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913288357382309134366) (lf 1071975465952673860) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260753)) (node (node (lf 119307817394327) (lf 119858310889516) (lf 119307817394327) (lf 119307817394327)) (node (lf 47833655337027) (lf 891787497708011528) (lf 47833655337027) (lf 47833655337027)) (lf 7315742821) (lf 1105931)) (node (node (lf 10671579287) (lf 900822188511789114) (lf 10671579287) (lf 10671579287)) (node (lf 100344827939109294114947140) (lf 1044943975133790228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 25233924184) (lf 128652189450326))))) (node (node (node (node (node (lf 90117) (lf 14630469643) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (node (lf 114362968260748) (lf 828750302432985110) (lf 114362968260748) (lf 114362968260748)) (lf 1007725)) (node (node (lf 1663115) (lf 7527109337371195686940) (lf 1663115) (lf 1663115)) (node (lf 3020251149) (lf 8633995070778330677320) (lf 3020251149) (lf 3020251149)) (node (lf 48934106488855) (lf 7969885243834116915238) (lf 48934106488855) (lf 48934106488855)) (lf 3178789)) (node (node (lf 1543675923) (lf 112158239719464) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1035947769519194202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966964382) (lf 7969930297422576746566) (lf 14966964382) (lf 14966964382)) (lf 3490133)) (node (node (lf 101715094446217) (lf 981879285223211052) (lf 101715094446217) (lf 101715094446217)) (node (lf 98531217821735768159698950) (lf 7453277314084833198088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315497005) (lf 774704900767711243))) (node (node (node (lf 1204359) (lf 8486204919017992585240) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 12483231802) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 1044953870872805398) (lf 16040730831) (lf 16040730831)) (lf 3326211)) (node (node (lf 7526974222789667537028) (lf 116558702215196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1053954470104973388) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 891813893100847152) (lf 66526426865737) (lf 66526426865737)) (lf 3473717)) (node (node (lf 5704425491) (lf 983080) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 1053968765098475622) (lf 1564735) (lf 1564735)) (lf 15772442787) (lf 3391845)) (node (node (lf 102815008792731) (lf 8412553067204515938358) (lf 102815008792731) (lf 102815008792731)) (node (lf 48933166948361) (lf 7969885227341442498568) (lf 48933166948361) (lf 48933166948361)) (lf 16040927441) (lf 9060728872))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (node (lf 827433) (lf 1053954470104891456) (lf 827433) (lf 827433)) (node (lf 14027432081) (lf 792721499911225376) (lf 14027432081) (lf 14027432081)) (lf 3293453)) (node (node (lf 1695889) (lf 8634112140179386712092) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 14227783764) (lf 483379) (lf 483379)) (node (lf 51133398278171) (lf 999903583229689918) (lf 51133398278171) (lf 51133398278171)) (lf 3522881)) (node (node (lf 47832447000599) (lf 8486340038001930223660) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356162593) (lf 7305577260705321746440) (lf 35738356162593) (lf 35738356162593)) (lf 128108608643239) (lf 3391859)) (node (node (lf 51129505521685) (lf 918834387998048310) (lf 51129505521685) (lf 51129505521685)) (node (lf 1044953874766045320) (lf 7305631306099873546252) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1007667) (lf 12482723847))) (node (node (node (lf 40134926082057) (lf 918820090991149084) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 15301640256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 828759099599880230) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 3288473609) (lf 1053944574500093992) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 15704342614) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 1071975470918910040) (lf 6241869909) (lf 6241869909)) (lf 3162443)) (node (node (lf 48930482233367) (lf 112161729380396) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734143692867) (lf 7674566185375712411656) (lf 46734143692867) (lf 46734143692867)) (lf 61030211084363) (lf 3441021)) (node (node (lf 4228128799) (lf 900822184887844922) (lf 4228128799) (lf 4228128799)) (node (lf 8043708269824413548682) (lf 7305658332095684329492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447) (lf 1026932871938015243)))) (node (node (node (node (lf 155655) (lf 15301640203) (lf 155655) (lf 155655)) (node (lf 35736342732817) (lf 1026922976333447226) (lf 35736342732817) (lf 35736342732817)) (node (lf 5436465223) (lf 7305703369191469744150) (lf 5436465223) (lf 5436465223)) (lf 69826975227999)) (node (node (lf 81000834017446539126980612) (lf 900805692213428252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417356) (lf 125357748158536) (lf 1417356) (lf 1417356)) (node (lf 52232641372183) (lf 8781623047872106397734) (lf 52232641372183) (lf 52232641372183)) (lf 3162411)) (node (node (lf 5570224147) (lf 1053958868151468072) (lf 5570224147) (lf 5570224147)) (node (lf 1515672) (lf 128658162139236) (lf 1515672) (lf 1515672)) (node (lf 6778806339) (lf 8781623065464292442182) (lf 6778806339) (lf 6778806339)) (lf 3211609)) (node (node (lf 119307817394313) (lf 11543707692) (lf 119307817394313) (lf 119307817394313)) (node (lf 1035937878814244998) (lf 891813890416492552) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 69826438324271) (lf 954848888546885643))) (node (node (node (lf 1335443) (lf 1026904284635398168) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1053944575842664506) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 7305631313796454940698) (lf 14966972615) (lf 14966972615)) (lf 3547567)) (node (node (lf 139271) (lf 954848891365916700) (lf 139271) (lf 139271)) (node (lf 16040583343) (lf 8634058123372137234508) (lf 16040583343) (lf 16040583343)) (node (lf 103972048106303450790821912) (lf 891809487940780080) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3408183)) (node (node (lf 83418980732527781374738436) (lf 128650914381864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956087) (lf 101166210834470) (lf 69823350956087) (lf 69823350956087)) (lf 7315693637) (lf 3424615)) (node (node (lf 120409073885339) (lf 900819985864589366) (lf 120409073885339) (lf 120409073885339)) (node (lf 128107132035271) (lf 1044949471886704648) (lf 128107132035271) (lf 128107132035271)) (lf 16040730801) (lf 981879282806915079))) (node (node (node (lf 10000375941) (lf 8486457120597125791768) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1035944469373550656) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 972878685319921696) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 1433735) (lf 837764092583575592) (lf 1433735) (lf 1433735)) (node (lf 3691405331) (lf 8412697198885266473044) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357961290) (lf 118759604551748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195205)) (node (node (lf 100615582834835) (lf 981879282807078956) (lf 100615582834835) (lf 100615582834835)) (node (lf 1597507) (lf 828744803935240200) (lf 1597507) (lf 1597507)) (lf 9076870068535266394310) (lf 3375481)) (node (node (lf 88521223397525) (lf 100064014549046) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 7305703363693911605260) (lf 58829979623499) (lf 58829979623499)) (lf 13651140118577370775602) (lf 1105984))) (node (node (node (lf 79791760605869319544422404) (lf 1053928081825529884) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782921) (lf 1032256) (lf 2751782921) (lf 2751782921)) (node (lf 48933972254741) (lf 909828290939273254) (lf 48933972254741) (lf 48933972254741)) (lf 3195163)) (node (node (lf 5436219409) (lf 5771886632) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 125352782102614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 936857579513495620) (lf 6241820701) (lf 6241820701)) (lf 3342667)) (node (node (lf 48930482233353) (lf 116559775957036) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412161093) (lf 747672309497905160) (lf 46734412161093) (lf 46734412161093)) (lf 109412288167125515646877738) (lf 3359103)) (node (node (lf 6375596059) (lf 1035930175722225722) (lf 6375596059) (lf 6375596059)) (node (lf 8634058124478159274122) (lf 972878684514615316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798679) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 15704580202) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 119859250413626) (lf 88521357631641) (lf 88521357631641)) (node (lf 6375989323) (lf 972878684648833046) (lf 6375989323) (lf 6375989323)) (lf 14093884496544902398014)) (node (node (lf 95118293082253) (lf 10469507100) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 13422805064) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 118759604551722) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326251)) (node (node (lf 10403111059) (lf 8456421416) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 15436021862) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 8781623067663315697738) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 7969714099905612644488) (lf 1035922480751755308) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 44535120453701) (lf 1071957875511640072) (lf 44535120453701) (lf 44535120453701)) (lf 16040943847) (lf 1026906483658555403))) (node (node (node (lf 872488965) (lf 8412490000317058220056) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 13422362688) (lf 12013854883) (lf 12013854883)) (node (lf 12396576851988690042896) (lf 101165404864538) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913)) (node (node (lf 385055) (lf 119857237147676) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 13691191372) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564360344) (lf 7674737344151785357360) (lf 14564360344) (lf 14564360344)) (lf 3391803)) (node (node (lf 86321931657349) (lf 8043600165833586163756) (lf 86321931657349) (lf 86321931657349)) (node (lf 96114251522628260181950494) (lf 1044912088490803208) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1900773) (lf 3441003)) (node (node (lf 8043492070650799079562) (lf 1035927976698970166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128106595147913) (lf 1044957168468213768) (lf 128106595147913) (lf 128106595147913)) (lf 1712305) (lf 11543085067))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 128649974693952) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107586627) (lf 891800691847757856) (lf 6107586627) (lf 6107586627)) (lf 3178773)) (node (node (lf 1695919) (lf 1026915279751708712) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 14228062292) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 972886383511928902) (lf 122610245066955) (lf 122610245066955)) (lf 3342661)) (node (node (lf 819738705199775878) (lf 1053936877918748716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5033746499) (lf 7969669054559328321544) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266164902) (lf 3473785)) (node (node (lf 720662262378037388) (lf 126456051843126) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385788735498) (lf 8781623033578455236620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795) (lf 954873081225707592))) (node (node (node (lf 900803498022609030) (lf 8043555121041219354652) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 58827831877675) (lf 125352782102592) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530389) (lf 127555698212902) (lf 119311307530389) (lf 119311307530389)) (lf 3375389)) (node (node (lf 14026940557) (lf 8053588008) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 972891874627551300) (lf 69825364451415) (lf 69825364451415)) (lf 3178833)) (node (node (lf 119307280507029) (lf 11543429164) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926090784102505085681668) (lf 1044926382142177288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15973834978) (lf 3539327)) (node (node (lf 10805829783) (lf 900822185827434554) (lf 10805829783) (lf 10805829783)) (node (lf 51132458688581) (lf 7453376399873705295892) (lf 51132458688581) (lf 51132458688581)) (lf 206716307161176) (lf 116556688949259)))) (node (node (node (node (lf 1106053) (lf 1106046) (lf 1106053) (lf 1106053)) (node (lf 88521290514584) (lf 981886981804605498) (lf 88521290514584) (lf 88521290514584)) (node (lf 7449862223) (lf 127553415708694) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 8634031101774372962380) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 936857579513495594) (lf 48934106603545) (lf 48934106603545)) (lf 3309873)) (node (node (lf 14161240211) (lf 119855223881768) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 1032312) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772475619) (lf 8781650096957661364312) (lf 15772475619) (lf 15772475619)) (lf 3277151)) (node (node (lf 50031738724379) (lf 7379535399074901999670) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120453641) (lf 936823494653018120) (lf 44535120453641) (lf 44535120453641)) (lf 16040911023) (lf 9060401192))) (node (node (node (lf 1409392645) (lf 837753101628162072) (lf 1409392645) (lf 1409392645)) (node (lf 368675) (lf 981896874993221696) (lf 368675) (lf 368675)) (node (lf 1513254010118275088) (lf 828753601639006240) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3178765)) (node (node (lf 1187979) (lf 128653330300956) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 8634112166567665778764) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189267) (lf 8191327243009885143088) (lf 52233044189267) (lf 52233044189267)) (lf 3350935)) (node (node (lf 702645114753925252) (lf 7822257251347178405932) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015844192414) (lf 6124985639985762959368) (lf 105015844192414) (lf 105015844192414)) (lf 61029808136231) (lf 3309935)) (node (node (lf 18143888236565) (lf 7822338321638029361206) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107668906121) (lf 693631311247785996) (lf 128107668906121) (lf 128107668906121)) (lf 974931) (lf 954865381221548043))) (node (node (node (lf 1237127) (lf 1053925884144992280) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1035947767908483136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 1044943975939096608) (lf 14295916739) (lf 14295916739)) (lf 3326229)) (node (node (lf 2214731789) (lf 102258876825640) (lf 2214731789) (lf 2214731789)) (node (lf 417813) (lf 14630469718) (lf 417813) (lf 417813)) (node (lf 122060489244874) (lf 972891881070067792) (lf 122060489244874) (lf 122060489244874)) (lf 3260743)) (node (node (lf 18143619768341) (lf 8633977040986658373676) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 828750301493461000) (lf 15235342531) (lf 15235342531)) (lf 15638257865) (lf 3219847)) (node (node (lf 87971467526284) (lf 8486529194683838267446) (lf 87971467526284) (lf 87971467526284)) (node (lf 120410282221763) (lf 828747003763834900) (lf 120410282221763) (lf 120410282221763)) (lf 2023543) (lf 109960223457352))) (node (node (node (lf 352267) (lf 8633850931400998748188) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 128651317035072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295908500) (lf 936839987327434790) (lf 14295908500) (lf 14295908500)) (lf 3211553)) (node (node (lf 11879587985) (lf 112155958018088) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 14630764634) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062734) (lf 7674755370644922777670) (lf 14967062734) (lf 14967062734)) (lf 3342673)) (node (node (lf 119307280507017) (lf 8412697176895033917484) (lf 119307280507017) (lf 119307280507017)) (node (lf 47834058006599) (lf 909801896485928968) (lf 47834058006599) (lf 47834058006599)) (lf 7315742797) (lf 83571944112152)) (node (node (lf 12819095707) (lf 8043699252721969889338) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939107644646129676) (lf 8781541973183208931348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1040507) (lf 8456421383))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524363) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8634031091878768312378) (lf 1318945) (lf 1318945)) (node (lf 13758972044) (lf 7305631311597431685142) (lf 13758972044) (lf 13758972044)) (lf 1007709)) (node (node (lf 1155085) (lf 7822257242551085383708) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 116561655005256) (lf 3288702989) (lf 3288702989)) (node (lf 52232641470535) (lf 1044943976341749798) (lf 52232641470535) (lf 52232641470535)) (lf 3162407)) (node (node (lf 1812111379) (lf 112158642372648) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1053962168028708954) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1044949476047454278) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 119307280490633) (lf 125355869110316) (lf 119307280490633) (lf 119307280490633)) (node (lf 127007083520195) (lf 7674638242969750470664) (lf 127007083520195) (lf 127007083520195)) (lf 1957999) (lf 837755296490422283))) (node (node (node (lf 1597575) (lf 83567179005976) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 12483280954) (lf 319523) (lf 319523)) (node (lf 13893198023) (lf 1071984264730230806) (lf 13893198023) (lf 13893198023)) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 8486457122796149047324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 112158642454604) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 972878686393663536) (lf 66526426865689) (lf 66526426865689)) (lf 3506485)) (node (node (lf 1946361877) (lf 1032232) (lf 1946361877) (lf 1946361877)) (node (lf 35738356244535) (lf 128651317149802) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 3424613)) (node (node (lf 120407194837147) (lf 8486340043499488362550) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933703852041) (lf 8191246156226359771144) (lf 48933703852041) (lf 48933703852041)) (lf 16040927409) (lf 837764092583575563))) (node (node (node (lf 565253) (lf 112160387203096) (lf 565253) (lf 565253)) (node (lf 827437) (lf 112158239719488) (lf 827437) (lf 827437)) (node (lf 941365585509941392) (lf 7305703374689027883040) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326221)) (node (node (lf 1302667) (lf 1035913684256079900) (lf 1302667) (lf 1302667)) (node (lf 417811) (lf 1026937269984608340) (lf 417811) (lf 417811)) (node (lf 51133398212635) (lf 127556101013566) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 8633913990591875072044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 7674512142180183867400) (lf 175926223028272) (lf 175926223028272)) (lf 131407277777095) (lf 3424627)) (node (node (lf 10478164982626875818004) (lf 116560447045686) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663051) (lf 828753600296828940) (lf 1663051) (lf 1663051)) (lf 811091) (lf 12482723851))) (node (node (node (lf 79790579942186610048679940) (lf 954848888546983964) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 15435874368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132995625029) (lf 855785095410728998) (lf 51132995625029) (lf 51132995625029)) (lf 3293463)) (node (node (lf 5435957257) (lf 102262634922024) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 983126) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 8191327250706466537534) (lf 6241869901) (lf 6241869901)) (lf 3195211)) (node (node (lf 18143619751945) (lf 918828890037256236) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530236715075) (lf 1044923083607244808) (lf 55530236715075) (lf 55530236715075)) (lf 61030076604459) (lf 3473789)) (node (node (lf 6375612447) (lf 918836583665762362) (lf 6375612447) (lf 6375612447)) (node (lf 8634004080183119200394) (lf 8781397857995132813332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800679) (lf 116557292945492)))) (node (node (node (node (lf 155659) (lf 15301959780) (lf 155659) (lf 155659)) (node (lf 35736342700049) (lf 1053944574500323386) (lf 35736342700049) (lf 35736342700049)) (node (lf 6376005711) (lf 855785094336987158) (lf 6376005711) (lf 6376005711)) (lf 69826438225983)) (node (node (lf 81000834017453136196747268) (lf 918820090991345692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11812577420) (lf 126457259802696) (lf 11812577420) (lf 11812577420)) (node (lf 65427317907479) (lf 891809487940616234) (lf 65427317907479) (lf 65427317907479)) (lf 3195179)) (node (node (lf 10134659219) (lf 116556688949288) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 15301804132) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 8781650087062056714310) (lf 7181492323) (lf 7181492323)) (lf 3227993)) (node (node (lf 119309428072601) (lf 11543756844) (lf 119309428072601) (lf 119309428072601)) (node (lf 1035941177416278150) (lf 936849886690279432) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826438291535) (lf 981870486713761803))) (node (node (node (lf 1597587) (lf 1053925882802274328) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 102263038083130) (lf 3422871587) (lf 3422871587)) (node (lf 16040714439) (lf 747682203357724698) (lf 16040714439) (lf 16040714439)) (lf 3383707)) (node (node (lf 253969) (lf 10469687324) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 125358016593996) (lf 1450033) (lf 1450033)) (node (lf 12691900403601361141784) (lf 936845484885573680) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3424567)) (node (node (lf 86321931657363) (lf 128651317035048) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823350956079) (lf 630578719186059272) (lf 69823350956079) (lf 69823350956079)) (lf 1603340847750594628) (lf 3457383)) (node (node (lf 120409073901723) (lf 918834384642506806) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912455614601) (lf 8191327221019652587528) (lf 114912455614601) (lf 114912455614601)) (lf 1908945) (lf 981879282806915083))) (node (node (node (lf 81373256810629) (lf 10201251864) (lf 81373256810629) (lf 81373256810629)) (node (lf 30239321546787) (lf 116556688949312) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107619411) (lf 999900283084193824) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 1695879) (lf 94562295316520) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357961242) (lf 15570763844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227973)) (node (node (lf 100615985488019) (lf 11543248940) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 675614715459846152) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394278) (lf 3408249)) (node (node (lf 88521223397517) (lf 119858981978166) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829174300739) (lf 972878683977744396) (lf 58829174300739) (lf 58829174300739)) (lf 2023651) (lf 524299))) (node (node (node (lf 684626317392527492) (lf 6862963500321660567580) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 1035953265466703936) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544200349672429731908) (lf 936849888703545382) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3244315)) (node (node (lf 9731940489) (lf 524328) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 126452293746774) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 972886377069330500) (lf 6241755165) (lf 6241755165)) (lf 3391821)) (node (node (lf 88520954929301) (lf 8634031084182186917932) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530505183301) (lf 7305658325498614562824) (lf 55530505183301) (lf 55530505183301)) (lf 109412288176132714901618730) (lf 3383707)) (node (node (lf 4228112407) (lf 1053944574500143162) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 891794094777991188) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 14227767307)))) (node (node (node (node (lf 548883) (lf 15704342539) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 8412697184591615311930) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449731147) (lf 127555698081814) (lf 7449731147) (lf 7449731147)) (lf 3162371)) (node (node (lf 112710479126669) (lf 1026906483658850332) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 1053952272424058952) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 15570763818) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 12013723795) (lf 14630469672) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 15436071014) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772459235) (lf 1044953874765119568) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 7969822190145161576584) (lf 1053936878858616876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 48933166964805) (lf 7969849198544423469064) (lf 48933166964805) (lf 48933166964805)) (lf 16040943823) (lf 102258474024971))) (node (node (node (lf 1409359877) (lf 774702706844860440) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 109959619084352) (lf 15235080355) (lf 15235080355)) (node (lf 12396576851988690042896) (lf 909811792090578970) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260681)) (node (node (lf 647199) (lf 8634058096983858167836) (lf 647199) (lf 647199)) (node (lf 11215841098488869093392) (lf 13691240524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564262040) (lf 7969885249331675054128) (lf 14564262040) (lf 14564262040)) (lf 3440955)) (node (node (lf 117108525703317) (lf 100067101294636) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911309487) (lf 8781280757807751200776) (lf 105015911309487) (lf 105015911309487)) (lf 1892455) (lf 3457387)) (node (node (lf 8043618172539944263818) (lf 100063611715638) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128107668971721) (lf 1071984263790706696) (lf 128107668971721) (lf 128107668971721)) (lf 130857454665904) (lf 12214919222))) (node (node (node (lf 319495) (lf 128653061865496) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 8456421440) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107586579) (lf 936836688792551456) (lf 6107586579) (lf 6107586579)) (lf 3195157)) (node (node (lf 7600842271574581133446) (lf 94566053412904) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 14228111444) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 127556637884486) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 819742003801809030) (lf 94566053576748) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 97322144410151951708749891) (lf 1044917586049024008) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 87971467575444) (lf 128655075131446) (lf 87971467575444) (lf 87971467575444)) (node (lf 113813212455107) (lf 828744804740546580) (lf 113813212455107) (lf 113813212455107)) (lf 1859763) (lf 954873077803057163))) (node (node (node (lf 1138699) (lf 94568469331996) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 126451891093568) (lf 58827831894059) (lf 58827831894059)) (node (lf 14497259730) (lf 1071957877524906022) (lf 14497259730) (lf 14497259730)) (lf 3391773)) (node (node (lf 10805715081) (lf 8456241192) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 127557308121156) (lf 69825364418639) (lf 69825364418639)) (lf 3211601)) (node (node (lf 88520954929289) (lf 94566053756972) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681115943859833552900) (lf 8781397851398063046664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15973834954) (lf 85771235328007)) (node (node (lf 12819112095) (lf 8043681238323460374586) (lf 12819112095) (lf 12819112095)) (node (lf 42336231399437) (lf 7674737328758622568468) (lf 42336231399437) (lf 42336231399437)) (lf 25233924214) (lf 1106006)))) (node (node (node (node (lf 1204357) (lf 1032203) (lf 1204357) (lf 1204357)) (node (lf 88521290514576) (lf 125356808634426) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027448523) (lf 7674737329858134196246) (lf 14027448523) (lf 14027448523)) (lf 3260675)) (node (node (lf 112711552835717) (lf 112160655638556) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 954875279644983372) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 999917870841004074) (lf 66526426882121) (lf 66526426882121)) (lf 3375413)) (node (node (lf 7748434236364146507923) (lf 15301640232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12752216218) (lf 1053967665184194660) (lf 12752216218) (lf 12752216218)) (lf 15504007363) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 7527109351664846848054) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964745) (lf 127552476184584) (lf 48933166964745) (lf 48933166964745)) (lf 131407411994831) (lf 1105960))) (node (node (node (lf 106501) (lf 10201071640) (lf 106501) (lf 106501)) (node (lf 827427) (lf 13690830912) (lf 827427) (lf 827427)) (node (lf 14027448525) (lf 747685503637438496) (lf 14027448525) (lf 14027448525)) (lf 3195149)) (node (node (lf 1187975) (lf 10469965852) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 1035940072937799756) (lf 97318457409680) (lf 97318457409680)) (node (lf 52233044189259) (lf 1044953872617635888) (lf 52233044189259) (lf 52233044189259)) (lf 3375425)) (node (node (lf 954848893111279762) (lf 8043618180232095678508) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015844126878) (lf 6493920521460625080328) (lf 105015844126878) (lf 105015844126878)) (lf 13208400242012121219142) (lf 3342703)) (node (node (lf 18143888236557) (lf 918834385313693750) (lf 18143888236557) (lf 18143888236557)) (node (lf 1044953874766045382) (lf 828747003226963980) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 974899) (lf 102260353220615))) (node (node (node (lf 1368199) (lf 774704900767809564) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 1053962166686400576) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 7969930276531855818784) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 3288473613) (lf 918836583665713192) (lf 3288473613) (lf 3288473613)) (node (lf 20669939732) (lf 119855223881814) (lf 20669939732) (lf 20669939732)) (node (lf 122060489244826) (lf 127557308973136) (lf 122060489244826) (lf 122060489244826)) (lf 3293511)) (node (node (lf 13745439023113) (lf 900814491527741484) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 720650711733633032) (lf 14161633475) (lf 14161633475)) (lf 15638241481) (lf 3375485)) (node (node (lf 1302559) (lf 1026920779055136822) (lf 1302559) (lf 1302559)) (node (lf 129206375243971) (lf 828750302298767380) (lf 129206375243971) (lf 129206375243971)) (lf 8523817079) (lf 109960223506504))) (node (node (node (lf 614411) (lf 774704905868115996) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 8456699968) (lf 1417261) (lf 1417261)) (node (lf 14497259668) (lf 972868784883269670) (lf 14497259668) (lf 14497259668)) (lf 3244321)) (node (node (lf 14027071633) (lf 13690830888) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 8634103167064992415834) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 8191264204709729747014) (lf 122610177917086) (lf 122610177917086)) (lf 3277139)) (node (node (lf 88520954912905) (lf 8486484153190006341676) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687899719) (lf 936823494652805128) (lf 56630687899719) (lf 56630687899719)) (lf 7315742765) (lf 10201653272)) (node (node (lf 14966579355) (lf 112162668904506) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082829) (lf 1044957169273520148) (lf 114912724082829) (lf 114912724082829)) (lf 1007723) (lf 8456421387))))) (node (node (node (node (node (lf 286725) (lf 15301640199) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 981886979388653626) (lf 35736342749213) (lf 35736342749213)) (node (lf 13960323212) (lf 828753600967917590) (lf 13960323212) (lf 13960323212)) (lf 893021)) (node (node (lf 80999653353768227677749252) (lf 102265050841116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1441965) (lf 13422477384) (lf 1441965) (lf 1441965)) (node (lf 52232641470487) (lf 7969930279830390702118) (lf 52232641470487) (lf 52232641470487)) (lf 3260711)) (node (node (lf 5570207763) (lf 116554004594728) (lf 5570207763) (lf 5570207763)) (node (lf 1515702) (lf 119855224127578) (lf 1515702) (lf 1515702)) (node (lf 6913040483) (lf 8191327255104513048646) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 119309428007061) (lf 126455380754476) (lf 119309428007061) (lf 119309428007061)) (node (lf 927851487757353094) (lf 1044931879700398088) (lf 927851487757353094) (lf 927851487757353094)) (lf 69826438324327) (lf 918820090991050763))) (node (node (node (lf 1204363) (lf 954846689523728408) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 1026922978078392378) (lf 352291) (lf 352291)) (node (lf 14966972619) (lf 720660605593452570) (lf 14966972619) (lf 14966972619)) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 8634031075386093895708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 119860458373196) (lf 16040468655) (lf 16040468655)) (node (lf 66526426767385) (lf 127555698294832) (lf 66526426767385) (lf 66526426767385)) (lf 3522869)) (node (node (lf 5704458261) (lf 125352782102568) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 891787501265010696) (lf 69823350956091) (lf 69823350956091)) (lf 7315693667) (lf 3457381)) (node (node (lf 102814874558611) (lf 8633913996089433210934) (lf 102814874558611) (lf 102814874558611)) (node (lf 12101460469257547055112) (lf 1044943974328483848) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1958097) (lf 918828887084204043))) (node (node (node (lf 9463472261) (lf 954846689658306584) (lf 9463472261) (lf 9463472261)) (node (lf 827397) (lf 116554004594752) (lf 827397) (lf 827397)) (node (lf 1728595) (lf 855785095008075808) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 1695883) (lf 1053928082765594652) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1035944469373567060) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 108863999754308) (lf 52232909840411) (lf 52232909840411)) (lf 3457347)) (node (node (lf 84023517438318590189256710) (lf 837764096744439852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028256) (lf 8191020976244990836744) (lf 175926223028256) (lf 175926223028256)) (lf 131407277777063) (lf 3473779)) (node (node (lf 10478164982626875817996) (lf 12214517814) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50033081294923) (lf 891789696731267084) (lf 50033081294923) (lf 50033081294923)) (lf 811059) (lf 1026922976333217803))) (node (node (node (lf 79791760533807327459983364) (lf 10469310492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 15704342592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734814781461) (lf 101166210383910) (lf 46734814781461) (lf 46734814781461)) (lf 3326231)) (node (node (lf 3288604689) (lf 112155286831144) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 1032278) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 8781623061066245931070) (lf 6241869853) (lf 6241869853)) (lf 3244363)) (node (node (lf 48930482233365) (lf 918828890439909420) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505150531) (lf 6494001586253917896712) (lf 55530505150531) (lf 55530505150531)) (lf 109412288176133265261609034) (lf 3506557)) (node (node (lf 2080595991) (lf 102260353269818) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478226456714) (lf 7305703368091958116372) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523800663) (lf 981901273039798283)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 102262635151418) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7449747535) (lf 101165136642070) (lf 7449747535) (lf 7449747535)) (lf 14093884496544902529118)) (node (node (lf 86321394720901) (lf 954848888547180572) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 128656283091016) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 104465953177642) (lf 65426780905495) (lf 65426780905495)) (lf 3244331)) (node (node (lf 10403094675) (lf 704552) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 15301853284) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 1071984267951456326) (lf 6913024035) (lf 6913024035)) (lf 3277145)) (node (node (lf 119309428007049) (lf 1026915281496997932) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035941177349128326) (lf 972878683709308936) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13503516619794991923246) (lf 10469212167))) (node (node (node (lf 1597603) (lf 7822194189957278826520) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 918844280247222336) (lf 6644097059) (lf 6644097059)) (node (lf 16040845519) (lf 828753601236353050) (lf 16040845519) (lf 16040845519)) (lf 3178761)) (node (node (lf 385041) (lf 1053928081825906716) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 126457528238156) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307448473) (lf 972874282441408560) (lf 119311307448473) (lf 119311307448473)) (lf 3522871)) (node (node (lf 117108257235091) (lf 8456699944) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705591) (lf 7305541231908302716936) (lf 69823216705591) (lf 69823216705591)) (lf 15571132642) (lf 3359083)) (node (node (lf 120409073868947) (lf 100061330014262) (lf 120409073868947) (lf 120409073868947)) (node (lf 128107668906183) (lf 1044953869933281288) (lf 128107668906183) (lf 128107668906183)) (lf 1908913) (lf 11543085063))) (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 704576) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839151171) (lf 127555698163744) (lf 5839151171) (lf 5839151171)) (lf 3293455)) (node (node (lf 1433759) (lf 918828887084204072) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 130854232637508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260741)) (node (node (lf 6715326495144419672198) (lf 1026915279751872556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033730115) (lf 7305586267904576503816) (lf 5033730115) (lf 5033730115)) (lf 8781695141208057757862) (lf 3424633)) (node (node (lf 86322065875085) (lf 8412697182392592056374) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 7674737324360576057356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635) (lf 1138752))) (node (node (node (lf 7379382255801213173892) (lf 774704902110019612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670217) (lf 1053967664244621376) (lf 3288670217) (lf 3288670217)) (node (lf 12544200349672429731860) (lf 972878685722574886) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3277083)) (node (node (lf 10805715085) (lf 125351036977192) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 128650914381910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 999907975236206660) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 84122774184073) (lf 954857687056285740) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042054213) (lf 7453232278088559411208) (lf 55531042054213) (lf 55531042054213)) (lf 131407411962059) (lf 3408255)) (node (node (lf 6375596055) (lf 102262634971194) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 936830091722784788) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 1106040) (lf 548899) (lf 548899)) (node (lf 725166411895472272) (lf 8486484160886587736122) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6375989319) (lf 891795194289618966) (lf 6375989319) (lf 6375989319)) (lf 3187075)) (node (node (lf 112711552868493) (lf 1035913683047809052) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 116561923440716) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 972881979022753834) (lf 48934106603593) (lf 48934106603593)) (lf 3211569)) (node (node (lf 14161207443) (lf 1053962166686400552) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 15704457322) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 8781623070961850581072) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 7969822190145161560200) (lf 1053936879261270060) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 40136939708425) (lf 891787497708224520) (lf 40136939708425) (lf 40136939708425)) (lf 16040943791) (lf 109960223064104))) (node (node (node (lf 73733) (lf 100065759117336) (lf 73733) (lf 73733)) (node (lf 124256760676515) (lf 954875276826345536) (lf 124256760676515) (lf 124256760676515)) (node (lf 1513254010252525584) (lf 891797393312874522) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3293449)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1026932873280389196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311240331416) (lf 1044943977012838448) (lf 119311240331416) (lf 119311240331416)) (lf 3211583)) (node (node (lf 117108257235077) (lf 8633895976193365557292) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911309471) (lf 5534689829625983565832) (lf 105015911309471) (lf 105015911309471)) (lf 61029808365607) (lf 3162479)) (node (node (lf 8043618172539877081226) (lf 109963377180726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 119311039013001) (lf 828743704692031500) (lf 119311039013001) (lf 119311039013001)) (lf 1007735) (lf 1026920777309929483))) (node (node (node (lf 581639) (lf 10201530392) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 14630469696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102157552558725185994768402) (lf 972865486348386336) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227925)) (node (node (lf 1187857) (lf 12214255656) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 8634103163766457532500) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1071965575314260038) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 819742003734659206) (lf 7527172396562072010796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 693629112224530440) (lf 13624729795) (lf 13624729795)) (lf 15638257893) (lf 3539321)) (node (node (lf 87971467575436) (lf 12214796342) (lf 87971467575436) (lf 87971467575436)) (node (lf 120410416455883) (lf 7305586274501646270484) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 13422878792))) (node (node (node (lf 106507) (lf 8412490002516081475612) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 126452293746752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118761551708308) (lf 7969849215037097885734) (lf 118761551708308) (lf 118761551708308)) (lf 3522845)) (node (node (lf 11879456905) (lf 13422362664) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913148743045081579550) (lf 127557845057604) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244369)) (node (node (lf 101715631349911) (lf 94566456410156) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681115943860034904068) (lf 74771354435592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15772434634) (lf 9060401163)) (node (node (lf 14966595743) (lf 109963645616186) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 8191246162823429537812) (lf 44535388872717) (lf 44535388872717)) (lf 206716307161176) (lf 128649974693895)))) (node (node (node (node (lf 1335429) (lf 125352782102539) (lf 1335429) (lf 1335429)) (node (lf 88521290481808) (lf 126456320278586) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027448519) (lf 1044943975268007958) (lf 14027448519) (lf 14027448519)) (lf 3293443)) (node (node (lf 112711552966797) (lf 8633995046589074866204) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 13690912844) (lf 7449468967) (lf 7449468967)) (node (lf 48934106505241) (lf 1071975465952673834) (lf 48934106505241) (lf 48934106505241)) (lf 3391797)) (node (node (lf 1220629) (lf 15435874344) (lf 1220629) (lf 1220629)) (node (lf 12550815898) (lf 1053967665586847844) (lf 12550815898) (lf 12550815898)) (lf 15504007331) (lf 3342687)) (node (node (lf 85232590831888008332066826) (lf 837769592020877366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852101) (lf 7453376393276635529224) (lf 48933703852101) (lf 48933703852101)) (lf 1076488969238724782) (lf 125351036780555))) (node (node (node (lf 4630618117) (lf 1026904284635594776) (lf 4630618117) (lf 4630618117)) (node (lf 368681) (lf 1026932871938015296) (lf 368681) (lf 368681)) (node (lf 14027432137) (lf 7305658338692754096160) (lf 14027432137) (lf 14027432137)) (lf 3244301)) (node (node (lf 1302673) (lf 10470015004) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1053954471044661324) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 8781623053369664536624) (lf 52233044189211) (lf 52233044189211)) (lf 3408193)) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015575691422) (lf 828743704423596040) (lf 105015575691422) (lf 105015575691422)) (lf 13208400242012121219110) (lf 3482023)) (node (node (lf 15944730714125) (lf 112162400469046) (lf 15944730714125) (lf 15944730714125)) (node (lf 972891882211819656) (lf 7305604284502109274124) (lf 972891882211819656) (lf 972891882211819656)) (lf 1007715) (lf 981886979388424203))) (node (node (node (lf 1630343) (lf 837755296490520604) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 119854821228608) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569923) (lf 8191327234213792120864) (lf 14698569923) (lf 14698569923)) (lf 3211543)) (node (node (lf 5435957261) (lf 12482723880) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 15301640278) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 999917876880851032) (lf 122060489179290) (lf 122060489179290)) (lf 3342663)) (node (node (lf 48929945346069) (lf 918828887755554860) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 7305631303900850290696) (lf 15235375299) (lf 15235375299)) (lf 128108541542600) (lf 3391869)) (node (node (lf 2214846491) (lf 1035927978309894198) (lf 2214846491) (lf 2214846491)) (node (lf 129207314784459) (lf 7305631310497920057364) (lf 129207314784459) (lf 129207314784459)) (lf 8121147495) (lf 954875276826345483))) (node (node (node (lf 1155211) (lf 774704906270769180) (lf 1155211) (lf 1155211)) (node (lf 3288703019) (lf 7822338331533634011208) (lf 3288703019) (lf 3288703019)) (node (lf 52232775721031) (lf 127554489450534) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 14027202705) (lf 1026932871938015272) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1026940570264436826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967062686) (lf 1044946177512521798) (lf 14967062686) (lf 14967062686)) (lf 3391829)) (node (node (lf 101715631349909) (lf 8634058105779951190060) (lf 101715631349909) (lf 101715631349909)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693645) (lf 83571944390680)) (node (node (lf 12819095703) (lf 918836587021303866) (lf 12819095703) (lf 12819095703)) (node (lf 13960323274) (lf 8781650059574266019860) (lf 13960323274) (lf 13960323274)) (lf 1007707) (lf 9329164374))))))
set_option maxRecDepth 524288 in
private def p23620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e35d871e8df71aec37d46d38d761b4a38ec71d0e75115e39c84568e371ce438d470f8e721c3a33fc7390cfd18663ad86188d971d6c36546098ed218223a3c7670c111d063af86088dfb1d9430446c78ec618222e5c7470b95188e3a085ca88af1bf422b43558d8e0d5200cc6230031187e30f80188c3b187400c461b8c36006230cc6190031185630a80189b3704240298d9a9bfb077c6fe4e0381da011c6cb4d3780be34da1f1c08307c5029603f80a484c3017413043e581060f921f4c08307d1099602e826484c70174131426780ba099a1c4c05f0711053e02d814e82af016c0ab406f80b201ba039c05900e5028e03f80a2814301fc05040a780fe029a0a8c05b02a101c602c80709a4b020469241b3810206ca0d8c08103610e2e02f838a871b017c1c64d4b86ae352a6dec05b008e36f2700c16b042137fe0ac8dc49bfb01e408281bb033937ee29080309b67038c6d9415580b605526fcc05b03e605d40a74d9d808e03b402c8d9c856f0d0c15b46b98de610da278c4f309e21ae4199438f80be0e3a6fbc1f70a0535566aa85028dd71aec375406d809201b26fac43f07fd19a63ac86689be701dc06e8285007a021a326c10302b60512264c1f301a9131626484c50c5902e632680b89be303fc21080d49bdf05d402d8151003a36f2036c16f00d9009e06a802702a1196639c86589bdb09f415a420f8686083a6b8c6d50c5d191e05c8d710c8d37ae37984388dcb1d6c37243e781060f9a15dc2bb01a9367e05c8d9f028d0fae04183ea9bd30e84219400785ca001a6f3c03301153796319868e8ca3194405c4de380a205840a343d38aca0f4a6f0c6330ded369632380b89b0b361412c46b98d7202e23a1c7610e86172a6c8c05104d600dc03246898c661a62332c16101c209b4149800780a2199438e868904ae004c0038d908ccb014431b86651b491ae632687390d71377e330866c9b27006405c8d930c311a4638e86909bbb04346ed415380b6054a6edc05b04020542366c7490d991b7e35d86de8c93192405c4d95861e02e46ca819c9a7b02e421c8d3d0c8d37666e5834882ff05fc1854dd78c6618fa13bc30f04ed375603d82769ba70abc1a44dd1864e0d123b7c76f0d671d843594dcf8cc219f26e6c6fb0d761912321c6910e3a190a6e5c74f0d8137262fa8dc78c121d343b0875e9b8b016c08681528c5318a43814dc38bba17d2389c7610e2537062f185f48e9f1d443a7464f8c9e02e237fc7610dfd36fe16182dc8ed71db43b58d748cab19543ad86308d630b0c18986b10eda1d2c2fa4dbd81ea05d40364423884603526d4c42f0a0135fe0768da88d0f02fc0628d7e84b7015432686870172163412d468d84f202e46c9868c8d171d643454dbb8cfa18ce3a486329b7306ec1074db380aa09b46d94db78eda1ac234bc0fd043d0d0606883408c7b1a5c31e4db58d1a1a5e34b82b49aa701246a94db3806a01926c1c75b0c7934c66c182b48c5b172c3048d310e81184e31686129b6318b46ba4daf8eb61a326d3c0551b4d36b60ef81bd0172022432387590c7536ae06e8285056936a603f80470141189636f80b90c4a1942325c64b01711b663a486d89b4f08ac12c4da580ca00140a246978eb61a5a6d1c0831b43107406a469b8d3602e2330c7490cc1367e33087490c951a6e326866302891886310869a8cbb1d6432e454b870a156c2a54d9d82b201b26c7c0651b0302e46c0862e8cdf1ce433746859b1e1a126cdc1e7028936663ac86849b2f0164036466b8eb619aa36ac7590da936563358d938eb619220dac0810369185e05c86470c2e19e41084d91828a019432e8d8f8eb218ba6c6c67b1b171d6c32a4d49810635226c4c6210d11361e3b787318ec21cc26c2c6890172188432741b78102044c0db4d8381721a546c0c7590c8d35fe02580a09afb17844bb4d2d8bba18443aecd2b0be518b63b5862d0d5f1d74304462b810206da19dc5dd1a590ce619d80cf067108d631586ae846708cc11a85d89af711bc2fbc7030bee18a631487549af302542034d778bbe17ca6bac5dd1ad535866b086b09ae71d3434fc7610d3d189e3a786270d820d126b8c6170de610d22f5c5eb06fa12426b7c203067a034c2814d6d8bd2184a354c76d0d5135ae2fd86128d431a841a386270d8135a616e8d4d8c1235343504d6782860bb23a2c7450b951c46388876d0ce535963b687109ac71c446b0c76d0e951ab631386ad05d91c1e3b687069abf1d443504455889611541b980190d921d6430a4d5d87be0ffa6adc5e906560baa6acc497089211b269dc3571a75355e041842506ae0faa6aac0c301a208621c3c05f070d354e02c80f502fa01ba6a8c6db0cc71ce43314d4f818e033401847258c121c946a6c7510ec5352e02f8425070d352621383ea9a8f016407e818b076e01ba6a2c42f01a9350e0fb84fc9a8303d40f98175043108860c084b68437088405f821a9a7f033c10e4d3d8eb21bca69dc083084a0f8a27fc1f7042d13ee27f80d109f534e621085009a6f107c1d683869a6b18241a2875f0ec21afa699c4cb0c121c44698c76d0eb934be3a687238ec21c8a696c5f50c2234ae3a58d298eda1daa693c5e1094217da692c11b0365348e2f185f69a43116c22e80309a3f1804163832506213476527849d146526de4e3849d136d) (q (ReplayFast.packedGroup 6 0x30445c5816118913bce02f8059171609b46514ef1877601ca004c6350db60e6c1bf800900cd096614982588eb70a4c3ad4eef8ba6175c11b4eed85a20c6a775c1f902f60542774c34d072a0dfa23cc04701da01ba014c021004a00a40178d2108f13b9e06180c10b3d135626a862a8dd30f442c7871d0dd13b9603d8b7c9dc7014c0f7864e9dc30d7c2ec4edf89ae34ea76ec0ed00e115be214856f06be0f9276dc6fd0e6a159a013c05b004d1c463a687230a59071e38881c69db315fc76c47058a1214b22ddc5bb0b7a1c1276cc36d0a59156628985589daf14542b94ed587b2100a769c09f0511333e19583469727333c5c9839719ad3b465b48c67072e31a2767cc6118d6159463a45598ab214ba766c0830102137a5edc4e91cad2ede5ee8bdb037a2eda765c1271d930b7435387570be51c9e03f828a8d471c9c3514ec78582049416e4ec585820b72746ce8d0c113b06225846e9acf020c0408ec08bdf17bc6b3470588de0b7435387049d8701fc04081d69d8311642704ebf8dfa1c9c2964ebd8c021cda75dc5e31d751ab635687709d733ae41764ebb85da17cc75cc2350ead1896312837e9d6f015411286149d6b01f420987209d6717943084eb183ea0352757c0fb1d5b07dc06a4eab99960e8466d442d885a0e323b5c76b0e9535c669785f485e335c41bf42e985d216f41784be585260a545f24ea9898e0f3a753c56507a13a966f084349bc7010c6f14655874611ac03386550255367e0298d9e9bbf079c0ce8ddf028d37966f28dd49d470a041158dd49d43089c1418dd49d3f03d40c5806e9d3b14742f885d89d37025c1444e998522089c13f82788c7b0fc4142863d01153a5e0fc811302ad3a5619183189d270b4418c4e91813e076a0a0c10f036104f60a0801d02793a3e22c84749d1b19dc0e44e8b8e061d1a744c45908ed39662bc8e588b8b1bfc391852d0b8a11b2743c4e906e20fea268c4f309a13a1619383149d071454740c55d0a5d39fe22c847a8ad315f4357872f0ad139f6160832b05d915ae37e87350ad539ee0d58e7987be138273bc4991af539d6191831a9ce70f7c26d4e7183561372737c2bf05b939b62ee85f29cd71b2c37a4e698e9a17ca733c13908f5399628c85170061398e22c84da85770ae415d46dd89c61b72730cdcb068d397e09481c89cbb1cd437e4e5b85860c5a72cc07d00f6362272bcdc70be51c5638a8e558e9e17ca6c4c5090ad51b7622584ce84b3015436e86d91b12003e325800f04b1394e03e84150e41394603f80ef01a9172e29f872d0b950cce1878332870300e41cb83811ae335c40334e4f872e0e746574e4d808e028a725c1f9022606c2724c4d51a49391e0f682e50289366e1368d9a9c8b043c0f881cb0361390e06f803f07ee022a720c1d1043537ee1db80729b2b07fc0a84d118a4637ea67ec4210a0533ee67e840d082e33ea67ecd11081633f21adc35b06b21762342c07b0532365212bc2251b221a1412b4e3f876201ba71ec40d0e4138ee02d81ff01a938e601983a107ee019c71bcdd7011138d61d280671c6718e437d84389c6308040a74e2f87ee10d2716c01d1b2d38ae70f833c9c530a9c15e44c980b61322713c29b0c95389615e80d30889388e18782990cd21a2c710801304f5388618781e90339387e19f8e1d85a20c7a6f8c2a5040637c270dc2031a89386628d85769c2f0d341bf4e158b2a0352709c151005a0e1a17cc2f905ee17621aac3550b9535161558d449c23195c31f4e0f9b760842706c669033d382e16183109c130fdc0444e07883e0e1a702c41f088937a63178db29bcf0b7c1834dcf890208446e781469bc711ac0954db5825636c632c861c9b5b190c0434d9b81c60a4413f8d9a9b4b0aac19e4d9b844e00dc13c8de500c91db6148876c9b0b07ac3904d6d85560cfa696c29104fe1db61138db504f11da627287368ecf03d40be87658092365a3b1c0fd08891d8608681508ebf05846cd4303872212d217dc2fb0ba20c0a3adc0551b09184e2fd86128d63178c358425b853e096a22ac0db1b59114e229845484ef01ec13b475981ca37a23a8c40d08710f4e03e83d28e9317ec6d8433b8bf60cea3a2cd1d14d119360f0864c8e8307846f1466583c2199239fc0771bcd1cf62fd8d2c8e7717ec6b6406980a201a2032c05100c901ae028806a80cf0144033456d8bfa15b22b4c5fd0ad115ae2fe856a8acf17f42b344d18bfe1342265c5ff0995067603c819c84af015412b408b80ee022a046c077011909e603d8278833f01e40cf438180ae0e02043c077010d0f4603e83d086ff015c1bf438380ae0e0a0d0c0790341096602a8258828f014c0a3414980a605220a2c05302890f3e03e83ce811301dc044427b80f609ea307c5fb0c1d0c463008310899f17fc26744cd8bfe133218bc601062d0c5630083148627180418946118bf61842036c05b00d91ce63a887448e571d4439547378ec21d02376c7610dd919d63b086748c371d2430d470d8e921c3232bc7490cad1c863ac8da48c2b1d6430a46e38eb21cda362c7590dc51b0e36286c28d4f1b1435346778d8a19da38bc7210e2d1c0e39087028de31c8437846e18e421b821aac73f06a91cd639f87348e5b1cfc39646ef8e7e1bba393c73f0e4d188e3b686228e5f1db439747298eda1ca235dc6bb0e79) (ReplayFast.packedGroup 6 0x10c5cb42598076036c6154011802216b402c805f174d093e2e9847a845b16b4297401180b2017c5d080071716004402d8b4f030e2e8c0c68b5f174a1034243848d01d207840ac810300ba2db4593881704b2010c18185f30e9608b43bc804f06da20242ab880f17ba1e7416f824f0d350db61b68365086e1bec00c42598be61b841d34187893a205a008c05900be0e4477d84b51745001e1c8805f00b2001c3bb8259030e2d440088f07168500461c8801100ba01645b985a700be017402c854f176a14ec407401180b6016459d8f07166e2ce4245801102b212d25a8c18704b201645a6c5ad1721061e12c805f00b2061c5c58b4597120e4c5c6418784b2061a5a0c05f00b22d745b1839316bd0c0e02f8059174e2e741c98baa830f0c0c0c38776967b0e4c5b84b3196620e4c596479b97020e4c5c2475580b601645a6839316a10c0e02c8b41168909663bb839100be017412c830318d23c1c5f1430384b21ddc1c883030eaa017c59d8f0717bd1d5612c877700be2fa477c8c4886071d541c88303007209643bb800700be013c10280e103ca1e6c78f8ef31dea168c0328cd70c5e106c14f87790e411e6e0f280e1019a02f4222805f00b6013c7838bd717f205843cd85a30b622fec5f3841b04da01943178eb50e422fcc03b8bb88eab0c0c1d082590eee017c668875517e90b9617286648ef70a14045430380be0964663877717da061e0c3830284b309640ac8b3c84b30e6c1cb8007082e017c02e8059009e306c0f7848b0ef63c7478f8c670b4616c45c98ca10a76038c136825918111dee3bb839707361dec0c38bee8ef7001c1cb839b1836122c3bd4bef97de16b45f84c2189ee1c7c3334c1b80b630645a9c5ad18352d1e2d88ca0967b0c0c3bb4b3b831a12d23cdc05d00be2f8c149829f17ce16945fd462986d618a42364777800e2cec5a387770f362d4c651879b80be016402d8c5d17451dde02f805b0eee2cf461083a5183a32cc240879a9843017c3c0cd03074233b23bbc05d00b60e741cd8c87184232e43c08776968f2cec0038b4718f9308e2fa8c0b9ae60b725a3c5ad168d1dde20b804f03de122c3bb8c0981c609b414987211b3e18bc0028064968f2d1c02e805b181232f46448c831845302602f8c58968f1fd41ce805f00ba016c2408c0b168e3022641c48b0f3709b43cd4c7d800e31f46418ca388fe1fd2641c05f00b6016462e4c7d80b216b45d74c5d969e12043fa4c118736336a5fec3a519a12cee02f80590b6616bc5fe8b3b174d2ff602c8bfd18220e645d54c5999e20e8c6844bfd873a2ff25a9c05b00b22d4c62ac48b0fe9304602c8bae97fb0e6c68a425784d6095a5a4c76b1b851d6e134875a8d731c8435c455389c63b02117cc5307363152031ce0f1b21001e11780071822203a003c553045e2d24031800700ba01645fe8b6917120e4c5c685b116fe09a43ce4bfd96920e44783855280c7001c1c880591e0e2e42003c05f0736018c0038f1e80c70e5c1cd805f00ba1e74031877d030e3c7463385b11e352d261178b49073a2ff25a4c0cd019201645a48bad8a062eb2608c37d0fe92ff61cb839b00ba33dc6798c7d0b622d1c727422f902e017c02e8059045e1fac2518f0d1746320c67683a11a0634242d88b47196908be62c855317fa125440b805f00ba016c117818703023c1478e8f1f18d2304462487f50b62178465185f317ca199262cc55317fa0e4402f80591e0e2e2a5fec0cd0192017c5a48d071e1e11d25fbc5bd05b92d265a4881697cb1d3434f8ec4969312743fa4b3d80be01746418f0319012cee68283a51a11154e2a98bf7167616b459e4b4784da1e7259ec39707362fba117c77d00c61e72116c22f045a188a59dc0591dfe2d1a008c05b00b22cdc0f0805d1676017c5a1804f0b62168c59e8b4917ca039c20c853b17fa0e0c00880151b3d2ff636d86d90cc6192c00681468eab061c18546e18dc21d5222ac07908a91e0602d8c21019202f40ac8161043e31723bfc39d17f9001e02e805f0a9e161402d81870efe0e5c60d8c7f19ea16ac7858cb1000e31623bfc05d00be153c2c2805b1a0a321460f85ab1e1632dc62d800781c609b4149816103c2001c3bf833b0f012ff60668efd1a312fde77f8bfc8aa70334064805f17ed153e2a985cd0a9d2ee61fe8bb89e17032405e8f0a9df3060477c4f21873a335278fcccd072e335278eccd1072e332278dc26d1941096612c801107053bce02f805d18d23bcc2d88cd49b2704ac23184b097ef140c5fb4c2b8382364a5dfcbbf185606fc5e14bbf838206ec5df4f1980be016c602815d17bd3c5e2ee860e9e2b0f7c2b84ba580b2017c77f8ba49e27135c2804f11813e101a787c45909f93c361c884b09e17063410f4f09864e35d2783c187096938461a983ce967f032405e8159043e2cfa6c9c0891c2204aa5a0c05f16820e6c1d08bec9683017c02c8b4307262d0259fc05b00b22cfa1b4c3691b253c161cd83a1198d0e061a683809e07017c02e805907320e945b64f018fae125c3fa46898d120ad277fc0cd1dfb03242814efb8efa1fd424f87d698071b2c1b94bdd8f6a203c128879c967f2f545ee8b3f00b601640ad8b4a97bb016c5ea805916b52f565ee816102ca2f525eecbdd02ba300a77cc0c9017a087a77bc69f05b93bd602f805b00b2))) (q (ReplayFast.packedGroup 6 0x8ac1cb805b16a60632115c0070022063402c805b0b5a2d520c6c05b0eaa0e5c1cd8c188193073405140bd89c6112c23640b78eba183a011c2250eb5001e01180070615013e31385f8801f135c0d94007801e094c011818d02b2001c08180110722033405e805d00b2013c136822f045603241b181e1088a0fb41fe80b716d62e04596829301ce07042468d8305cd02de1c880cd017a11141fe83ed03c2040c02c804f069a010c12680b7016210641738d83090e2ccc2d18b34849b033405e844507fa016418180cd017a11141f681e100ba016402781c101b609341aa8b7316ce0a542d18b7481930044129800f045e08ac1368023031a0564003810300ba016402780c916c22dbc5cc8b8303c20d3402180e705260b9c3708b7a819300440118253001e08bc115826d031a0564064800686f7101422240c9820601641b181e106f6032407385ad170d0dee2d6805d00b22e1c1498b7286c701642d68b6481930e4406680bd088a0fb41a98411019201640278d9f05ce122c37283cf097213f42d68bb284570d8c03e805904560ff42d68ba886c701dc02c83038b5a2cca117c011001e0164136879b04a6008c0c68b4102b2001c181822f0526039c02c8ee500b22e6c021834d03c208bc081804f05ce1b845be42e78cbe0b9c32443038022003c117805904da1e6c1498253004606345a080e703c2056400380bd009e006c1c9840b060608440dc8b7700f6070435c8b3107da028a181c1e102060164027830300f62dda1aac1030e42194c6c943038cfa19e4330872105cf0dec0a3426d801e16cc2d78302845f017402c8b3d16d5003e0078011072e094c011818d00ba30f411785b3001e00441cb800704a6008c0c681590206310c6d9826d0c5e19743d080651c8e2d243d1400f845e00441cb800702b2013c173800f0b6616b465842e7845e00441cb805d0b5a31fa117c01107360e5c0038253004606340ac805d045e31ec1cb839b009e003c17385af19590b9e1cd829f872e33d2007c1e101c2040c6d9826d052618bc319865d1b321d041be837b001d08be1cb805f045d094e14f85ad002231543bf8252853f0044129839b073a0e5c679425384a6004424187f4852f0fb4222425380b203240668bad18aa0042011c023000e047c59f4023802201640118b4500b2008c5a6424d807601dc08181e1090e036c31f863b0cc2186c3908253028908ae1c880cd017a1112011c0110736017c78e8007004600441cb805f00ba3c7c6338db3168d008e02f80231e3d01960f7848b028d008e008839700ba319c1cd8cc90c5e366402f80590b4616c45c98ca10a760a541368da71921004602f801100463c1478f85ad19a1008e011801100be01947858c5880cb008c008839100be16b459d8064830f33c41d08d0480cb1e041d283a319d5008e02f80650046311402f85af18b5008e003805f00ca017461f811f00223c6406480231b660a4c317868b030e06e41158bc3177e06c4620830d1d4508ae003801100ca017c0c381b9023e3c6402e8c3f1b6618dc310829304da038c05e801b1bda02820c3c05f00b63014081811f1e32017461f8db30c62362c01a804f0256314c1b186e118810196008805f00b608ac0328297030e078460e83a1182d061e008800702ca0e4402f805d00b60a7c6408c1d1966040c6d9862f0cba1d040c3824d1a050a7e008800702ca038402f805d0742084433e8633053e36cc63c429f80be32aa14bc29f00220194003816501c2013c14b81e1042219f43308de70c990a5e02f805b0b5e307a126c10302ca00d43188d8b1b2501961158011000e059407080c9017a017c02e8023003606e40e081bb00ca32045e78c39014206c413e830d1936364411282971bc90196008805f00b60e8460b80110742017c02e8c7903c2001c08181b900220e841d381c102ca038401a805f009e01945948bd10b5e2f2c1268db30cca18bc31882e705c619743a08bc700f6366c3708721089e0f34288835480cb004400380650742017c2d78cf080cb008c06481b1061a017c12687790d361ddc032840919fd1de612680c9004606cc0d8830d0742017c26b8cef081a1de40324777849a032401181b1061a017c34d8065081e10242d08d008d3701ec03e8c98849b017c14982971919019605e801b014209f40f0810302ca038401a805f009e1c84324869b0c5e36bc0328db3049a375464643a78376017c61b436d864e2d2214fc011000e059408f805b00b206443be422b8456078402d805f0b5a307a115c011000e0e4406680bd088a08ac14f83ed00be16b42d98165006a2f4465b84871bae36ca14fc0cd017a0e4422283fd00be16b42d985a71a1e0a7c0b280e100be013c67f8cb71ca637a2115c05f00ba16b4642401180b2017c02d8b4f000e2e2c00883a716be0784081815b028e198433e865f07220db45d080e9042206e40e08b2f00b2017c05e801b014209f45bc80e900b2017c02d8b4f03c2040c0ad81470cc219f432f8daf00ba2db40648023052e08ac6ea830d042206c40dd8b5886db016402f8b5f019a02f4222836d07da360c02c805f00b62d3c081805d16da013c2438b2f172e0ff43bb8b9e890f07042434777869e2de4370c07b04561862246c03b090f036c04443a780be01641d38f0b17450e9e1c88f01023e125423e87e486db) (q (ReplayFast.packedGroup 6 0x15e45564ab78af615e455b46f18e8e0dc43788b8187f602141454b7d896231ba5bac60d06892dc62ae853296c311840d784dc8d4b021414645c18d4a1a9c38186090b8211c25afc57f00212cc6598847096a70b4474e461386ae10941f2413f8eba01663098059027e0c8c5a980d107d60d7c29785570b4215742588b5f16ea2d825a9c13f0646184c6208059004a2d4c5688b6116e2020c21482ab183d2d862ab8b61159e2df45694b5380b2184c620813f004a020c5c08335183e10a45a98b71832216d25a9c083004a307c21483230aae15745a98b7097030c8c6b6833f057216d42ab855d16be2d4e2588b74832316bc299413f8c26310402c8d5706320c742ea82d105b22f9c0d98be9027e07e4203852f0aae16842ae83070efe12c40c88ad115aa2a145c08ace8e9306cc70f46738af21cda309c0590c261c543398ad10bfa2b245668ad315aa271456185090af21774160844d0c5919ce30980591882101c0428715078a1d242fe867303f60c7c15f8b61187e112c5a985090af218b42ee85e913ad30fe4598adb16da2be2339c31d033217f461f8b610ce617742bc8e57165a2d6624c88ac8e932d6438ac2d1066e0c62309c613063a0c7c168833f05720a1a309c059033206cc16c83190646184c5688ac9159a2b4c56a8ac30af213cc3a44613878a1c542fe8613050e0ab414580851a6a15e43394c3f8bfa2c3445e85791659184e52b8a4f14c629ac27985e70c251c5638a8ba1162d184e2bc8612969f0c6459ac1fb0365016604183d70eb606b459a8c3900b2017c5a78bdc8fd71fac61c4b358eb6066461f828b010a2cd2620c3fd0b660a2261fc08307ae1d6c61ec1ad18730aec1434c37813a0a22615c5fd0a1215e476d4c1f85763a6c06a4c1d883a11d422d845907d5306e08f847a983308244284c1788f604d421f84b49813020c602cd2108e92fe609880309707161c5c14bf78bce13cc3094bf59516129c4284bf387d610f42034bf181a20cfa5f7cbdf151d2fb66b184ce97d307c410e81b3018600b41f54715962e2b8c57b8b190bc21c542684be7803a00845f2c1b301a20faa35ac6b50bba39525f1c49508e92f565ea810f08f52f7e24e8ae28fbb001c3ee4bdd800e1f5a3edc0070fb52f5e1958b508fb3001c3ec4bd588ea11ec257813a97a307ec19e4bcf823e0b725dcc32305d500960128bb8979737642f94bc789322b7a5e1c5791b112efe2f4832b0c21084e10980d4977303341f54ba5813e3c4426a841d17492ed61af83ea973317f428685df0e862e625d9c12917512d1e2fe850d0bca2d1a5d6c3271b8635847054ba99b7e35cc6e14ba587d60d7c2974b4d969a1dc25d1c4a3151d2e8624c8ae2973f07e408981b2966717cc3a6869f0dfe2cca350c6a11d892e6e2fd8b3c97331d342fa4b978bba2e4e34d873297131cdc363874d1abe2fdc2fa4b8783320c6a5c2ce8b08e12e0e279837d1a192e062c38b9296c32d8456a4b7d8b0e0cea5bacb6116ea0cec5bdcb490b0e2de657a8b7789e62b825baca9115f22b94589849709e6161c68d4b6195f62c6c5738b61117d2dc61918b5f95a22d7c57b8b1716e22b8a5b9c5c50e992dc62798b4896bf2c142258b5e96c3112c5b04b6f8b66101a288c52f09ab16b4203419183221354288884d10ae20845b6c44916c12dae7558b8e8ce719cc72f88b68ce719cc6b28b678dba2bca5a3cb470ad91dae3b585f296cb0df429e456d8a1a161c2b64b6386de35625afc8c902522d7a5b0c12916b92d7e5788b2516bb178473b4b53916e2b7c4e88b5316192d665688ae311762c5c4ea8b5389322d4a5aacbe51a452d4e16081291816348a5a8ce611a452d3e21f855d07812d363a78dc29697357c16e4b478e721cca5a2c1f101a92d0e28985570a5d2d0621f8406967f1b1c6af8ec4967b1cdc59dc74d1b85135626a8843092e213259cc127025220822b5c5fd0ad51f4e00387d2827f043c09f4b37943e161c5124b359012204c3c887eb0af217f45964b2f8bfa15e45974b3388de2cc62e482dc965f14242b54b2d82523a32594c5fb0bba395a593cdc70bf121de0f8821c8dd3105437441578402055a434c1e51b9d1a160f486848d631804358400981ca002229dc0e11c010cce14c83328863178429d41878862061a246c07f09191dee01e877a8fcb037c70447a38212377a268c44d09a11e8606f8e3884ef0a6413b475181d21d421e9c41507a50d562048354860707f4181400f83fa003a243c03b090d1e6e0898eea8f030cac39d473f81b21cfa08dc1fd02351dfe0238edc8efb07f472446e18dc2028a3bcc7b3048a202a3bbc1ab09bd1d760d5875b89ba1d562eb831e8e2301e403d8e5a8dc300840258e7f07d11a6e3a785f48c9b06ac1cb46379aca133a2b8c2a304cd14ee24c8449092514465ea8b8e89ab2f545a58bd502c62d6a0c3c39b030d046e08d84d4891b01640768d44879b011c1dc8edc874f03b4726439788b213720a0c1fd02810d8e28f8030816f177405b4355869e0fbc1e74303884e3c4a173c52107ba15c2136c26d047e090c43b426d90ba0914434425381f6087a126ca49093229a2117c39f07ee037c205834d045e3ba436c86f7086508be1cf83f7007e037c24d83731cd610ca115c49b09422b4a0c6c0f71de100462ef85070e2217d2003c0070022) (ReplayFast.packedGroup 6 0x2664583857d0e8e1c5c6414b2f9702355c597849509462a4c2ae83bc965f0f145978bff0bfa395c3a385df0bc61c5c4ef8c850db92ffe22585fd0afa264c28685df0b7617cc3a682db0e852cbe2fe8983160615f4590c5df1cad1d2609185fd027e0f143a48b2115f2138c02c8ab30af62d0c5ff460f8b0e17943074b21878604fc59084e3170a2e944594b21827e01645a18b71165e2c842bd8b1d16512c862258aaf0b0e2c845cc4b2f954e15ec5cd4b2186760afc74a4749824604fc5c080590e731fac1f4405980b204fc5d2462d85821d0c73445c586e21712305c4cb0b2313cc56f43f98646320439c412387f20f0c09f83c50246067422584e30bfa164458685790a1230ac3578d6509961b7430581990e91164622584e30bfa17742c885790a122cb416d862c8b2326142be8bc7165106764bc824515e5048e1e28afb02462c8412289988247112c5c085fd061a2c3c2bc8c2b165e2cb436386af0536048c3a78d6509961b7420d81eb033a19c438e8c590b2132160cc8e1c8e931d243164c838dba0664599ce2b06391bbe769805887f30f0c09f86ef07f204fc59984e30eb622ca640c2bf06310fe613e830d078a320455b8b0d07f22aca640cb8517ce2e6a63fc43f1e212e1627184e9154d1bbe09f86ef16662e062718afa966701643adc09f05151bbe1e286ef16662c82377cb0f156a2bec274844b0dde1c0624c8ae68ddf15e41b8846d0e021bbc5c043c3827e1d6c5c28c7f0fd60fa458b812909d606e42dd849507862e8a63fc75b170a3116585824513112e163ad84eb170a2dc458b8ba30f212e163ad8b17027e1d6c27581b900b22e145858bd9956215fc5cd4b8589d62c1458f8ac10bfe112c094857f06e22e123adc4eb0372311402c85fd078a1d6c5ec8b431636314e4c5857d17ff1abc3978bfb96ba2c4a5ecc75b09d606e4622805918f91d6e27581b9188a0164094813f078a2cb45ec842907d61fac3ad4bd9827e13ac0948c450372016459685fd078a314c3f583eb01a603445a18c7f17b215f43578b290e5e12542518b5d07862a325ecc1b90252355c4c3858707f60b6418f810f02262fec5ff8bd9091625ca63fc5fd09d606e44c6857d0d5e35941fd82d9063e066436e8afa965b17f45964c53878a1d6a5b3c2d1063e1c540d9475b8bfa13ac3ad82d1130a15f43578d65063e06645b34c45827e2d961f4802d07ce034406981b907f5231e0cc8749857e0c7a1fdc1b30e920c721fcc37109d217f461586fd165e162c37783fb07f2091c75080df1b5921f61be849d10fa17ca394c7290e9521f63a9872d0a7917b616085ed0c450716286858716c904fe43e81c515aa2b4c09f896b15a20f142be85330bba155c2fa874d0e62314a43ec13f038a21f2462c5fb0afa2cf243ecacd0a2709144b541c5827e07143ae8b710a260f1445f887d0c0e226c45e88bb094617742f9874d0e622d745a188b890fb21f462284a3113521f62fd83c5118e21f42be86fd0e6a2d745a188c4988b17742fd8e570c1321d42be88ba8ad717c41804513988a29a4094813f188a071427583c50ad6262c2fd83c5162e15f430486fd0d4e1cd47628b5d13ae144c589456b825213ac58c898d0bfa15f430486a71d8a2764168856a988b04a40e28b7109d616ec58ec49909462a1a1e1c43f0aba101c6bf83c28a27144c2f882d1063e13642ec421781f60af40678216838b071409f8c448b83091443a41c5827e07142e08b1d048a26522e0c12909d617020e2c13f038a31f65868677848a262a2b5c5fd09d615f430486770d8e357c09482dd0b8e15ac141827f1cbe34d463cc1991ce92cb62bc8b88838b0f1409f85fd025213ac0e2875b0af21b1c6af8ec5048a24d23adc5fd025213ac4e889851d8a15f46a641c58bfa04a427582d118f215e45978c2b0c1201ec14d86770eb60c64122819906462cb40e280db129a13ac2fe8579048a081c4c687af1a6a162463dc2431a6131e609484eb178e16ea62ec2050691316e2f68dc898b3177c2fa4c558afa1bf439a8c5396ba2b3a624cb5d117131163ae826c98870d747704c3f8afa1bf439a8b5d8a1a161c2b347eb86be14c23c8c1290b7504fe5ae83d7027e1d6c0d681ab0f22020c3f5479189d6020c3c88c3896bb1d7409f8b3f967e2d7260fca3709da223a5aec8a309da2a5a59fc4e909d62272126cbe9067d04fe1268ad1027e093456985fd152e15ec39b874d1b862b52479c24311e52cce121892e91eb090c47a4a3f855a0a1a126c75d049a22ec58b81290b832e842dd424d827e1d7412685fd117a22fc44e85dd0af62d6472b44718af615e451f424d88e229a409485bb049a293a2ddc5bb166511c62fe813f078a11c409485c115662c6c2bd86090dfa1a9c39a82dd0b8e159c5a185871625170609485fd16ba177459984990b822a7c4e3857b167d17062fe82d1063e0c6454f8199064615ec59685c11a692d7609485fd156a15ec30486a705ba17245ae8ae697d3030406982b907ca0a2401080a28e0709a41a246f18bba178445846a186561a822e0c085055a0a22238c13f0eba0f143788b0b163222ec558857f0bf60dc409487470b820b7438185c908e11bc62fe8be717d22c343788ab297d32f9c2fe8be916b22c9a5f4cbe70bfa182409486a705ba0afc145831f010a06645964be78af6)))) (q (q (ReplayFast.packedGroup 6 0x13cc45643f996ca2fa430385fd078a298c5358a5716861774532850d16ba23343b4873309760fe257fc51f0be2321248dcaff130604fc5a184071606177c64d85d706320c8c62e891a990b09742aa4be9990a107460e8be907d612542dc85c706ba32262f9847b0e9a047c77b4c858c0e0f142038c850bba326c2eb8319063e0c8c0cc81cf0ed211f424a85f30e9a1d2c3898d291ad632245a18af509a22b8264dc47508f6125408f81cf0be60c7c3a682bf1ded32161e2898d161e2d0c58a85df190a175c18c8323124a3176157822c97d3181c1e2841d183a04fc1f584950ef22c3c1ae8be90a6a2d4c62e4b658dc222da463c059118e006c2bc81b90bfa2d9464d8287055a23cc6158d3506462f9264dcb65156e17f4646c57916792f962eb845b08ba2f941904b6589ce2cee1218914918f006c4638b64957b00b41fd48c780b20f1455e8c8d188232445878af316761c4c042860b888e182a042c69f0cea101c23d8085023e0b7446381c897d32c245f4874b1a5232243074c998baa0c62648c191050d32361e2860709ce2bec5798b43172e2bd25f4cc5916112af60dc8abd0dc22c3c5f48b9a991316445794abd8372139c57986e1827e1fac20383eb01a6030c06880a1003a0fea126cd2f0be5006e02c864d049a006c55e86e116860f14238c5fd156615ec2384abd80b2006c55e44719cba11c255ec4590c9a137453883d701062af45a5c98b10fb08fc491401b849a016422c84dd0c9a020c1e2801b10fa0f5c5a58459190b11d424a860718932d0c624874d0be631e62ee8bfa98932d0c3988c3d16ba261c11f891e987b26345f1c23f12492d2e22c8a71157b2f7461e487d80b2193422c83c5168631542ee8abd10fa31543038c48957b1774303845909da2abc5ae887d8e661d3c55e401b8bfa006c02c8459185519de72b86c70b7a2d2a00dc05908b2193426e867714e209345a1847b023e11d424a801b0afa26342ee85f30e9a1a7c16e898712b2171c2c3887d12e519de02c824d0bfa19dc22c8b4317c62ca472b8bfb8bbe2c5233bc57b147a15ec02c84591686170455a8aaf0cee2af65f185f28cef161c2bd874b1a522efc7598bff137d17062ee85df1579093612685c10cee31e22e0cc79049a2fec02c8459078a0c3432684dd0c0e17045388c8508e9321e24e8972990b12543bc82450a1211643d789590bf21d34391869f0e6214b45e18567047a091c1b2829b08f6375408f868f05ba0b1430d4c79849a314e629898498bb16244e84c53847e24722e0cc530b823202629cc8109da09144b14bfb849a016422c85fd17f630ae363874f17c617e25fdc57917d315f44c24bd5892a3a3a55bc245131929c65ea843f08f6012c203424d849a006e02c845909ba193400d48f3848623b200dc3d7035a11640418c3900362f545ee426185a20cd418c424d80b2193412686e104c223cc53846e1917a13b45594261956e09842fe8b1b13ae0cac51f8d3484c317f455b86af0e5e0f14130847197f62c6a130c4590dc1093602c864d08e2098447a824c8e9312bc23b426180b219341268c551902090c13088668b130cac1608d2317ae3aec3a6874b0eae078439886a90d86159c6ad83450b121a86073802284c3177427689bf05821a840e18c22849b016422c84dd035a19342fe82610e9215e459486c7092a357c1268e890632047c73747498bfa2f9c4e88b290d8e0b0424a8d5f05ba047c74446a188b21a8462e8bd684c3184c02c845909ba06b432685fd078a1d243638d5f0e9e314c6158c590b0a2fa412683190ba2175416b82611629314e4ee8ec518ba348a238c64d18a611c447aca3d09da224a238c3c50c9a314c47a845908e230ac2c386e114c911c623884590bfa0f14357872f16ba1b8453648f591ea29ca629c64d18a631e46408243190723f4276886699032ab427688b698f3177422c85fd17ce2f8c72b4c5d823e125423b4c5398a6315655a84ed117d314e3a482d10bfa1cdc35f8bd986320c8c591ca3f06891b865a983e501861b84145412398f235d202cc12300b22b423b4c58716ba361c75946279592139c451422d8c4e17d209fc41d07d60d7c1164059827e048c591876916862b4c5ec8123078a01643038b97159d01662fe8123078a016462a896a97b3048c56a476995a617f456a8dc30e9a2a5c2bd876915912e8e19f8318972717742bc8b9316b92c8e0918b23048624225bbc08301a603441ea8031067e2cbe16c8318964b15e46b887049647048c5664a95855a3172466cb5d1b0e183a392c24504862332377c4eb165d18a627184e915510f0e392870484c309842aa412382460f0c4c4823f12410f0e09f812317b20f0c02c8b4316e21bbc57b844b162e2ac45478ba30c52370a377cbd9160a2c945608b23152a112c5d186291aed0f0e09f812317b20f0c5858b7711761bbc2d98f1097b3138c57b4b77970a2c645ec8b16965f138c45947498af615e455c4123827e048c3a48b43078a2cbc5bb860709c62bd457c8b97972e2d725bbc3c50bfa314c1e285fd1902112c641857d0dfa1d1c39a871716ba2ddc2654c838bba261c59d850d089617f43898743118e1b72640c5fd12f230fc57a49338bba252c4be85870be61d2c6948bbf0c2224cc5ffc3231d252cbe3f583eb07d210f45a180d101a617f41e28b81165e) (q (ReplayFast.packedGroup 6 0x160c2bd8936926327042be893097db2a5c2728ac887d317f41f44be997362f965f2857b0afa258a5f2cab10b0626225e7ca970af62b425d2c2c10bc60baa157c2af06892e8e57c844b15a5016602c875d03561a945c9cb770a052e0e5488b1b162e2b94589837d0b0e342a5bbc42107ae0ffa58ec2d90631125e5bb8b1d092d2dde5618ad3093a2a1224bca91092e2b92172cc1318de2e3c6528c4b05ca33025b3c5dd0bc6177c4ef405989f60162499c15105f50fee28b853080b324cc02c83fa96c3257423a4b53884e140a0facabf063607d40ea4b3d81020c72599c0bb018a087c7614b07834e0c7a253cb070942129c5434b079086127442642d985ae0b640184b05810201fc0ec406398a2339463b8b9503ca018a560c5f30bc617844d74abf83aa0764077821e957b2fcc2024a7189ca258a4c0c5e10bc6271a4b2c12b1b1a0842499c4710c9b116432681ab09c2109c3528502919b23342bd857d12cd23364cb858315811f662c38e951d651ce639c857b0afa259239cc9950b062afa39ac1350dfb12bc23e45c9888e172433b45018bc2127472b447188e22c6c58c898d0afa17f428083fb168624cc58a86c70bbe1a6a370c7571a4d11c62388af715f2177452b8b430bea2bd43a585871a523acc5df83231d262732238c50107f617ec370847112c6262c2bd84e5167911c62be847107961bf455944bd9b862e6c25e874a8dfb17741e585fb16862abc2fa874d0e961cdc25ecd29097a183a238c6fd157a2d0c23846fd968615f437e8aaf09ca2e6a37ec57d0bf623345ae84f30e6a1bf42728a9e8dc32c5c4c483fb156213942c18b9a87f70fec1ff45018036109c18185010d4b080c18e4677979e11ea305c9cd09ca26fa2c4c199099d0fa62fd85ff160907262f18e56827f178472b40858cee16dc2e18ec88037006c58b813f039202141f4835d0036016457b8b0b156217fc2bf84e5185504fe0e48739010b006c58b8059039204fc2c4860b00362bdc45d8b1909ce17746208475010a12547344589827e01640e48b07130104fe09f801b1889134609a847c827f072402c801b19222c6458b813f080e1b842c482d7063e073c23e849503320f14736874d0e262bdc2688ae28393006c02c864d0fb2116426e819903922c5c326845916322ac458588bb0bf615fc2768c2a8393116423d8475023e12545388b19162e2ac445d85dd0be613b43a686750a6607242d786a494e3116423a849508f6047c58c8b17156222ec4c485fb09da160c33b47d996a6006c02c84590c9a13741ed8b6101062ccc22c8a710fb20f5c04181ad18723112599c45914e21f6423d840700962cca5a9c01b07f631046224b3380622c0628c853087f716b429943f9889a132a012c2450486234200dc01b004a0fa41ae83e700b20fe41fd847b01a2034c14581cf16652af657c84e515650fee00d802507f50fe600d802507f20fa43f58c7c804b016400d8abd004a2c04583c45b07d610f47884b01957a00944c0cf1100b2305c60e495d88f618de09a84b4804b2af402c83f9003600940418b530bae116c1f580d301a210f44638d210c6e2e8c2bc845b07d610a42eb8d57078a298458346378036016422d83eb0852175c22383f90c6e2d0c586463780360fe45b38d57078a2c345b88319063e0c8c0cc86370afa26044cc899112ea2e0c4ae46378bfa1abc31b8b0096cf0f143038b0d16862c1e74a8b0696a731f409f858905ae2d4a583cb1b0ed22c4a580cb010ed22c1a5b2c5f10a3e17625a9c47b080e2c0e0e7831e957b01641fc801b157a182c58185fd0af21b1c6af8b5308f6047c76289d696a7296c23d4abd87f22af46488b0c966b13cc5724b0395f2139c45e4abd87f2006c3708b0c94c3174c2e78c8494b70b445b3810f063d231e04d84068b13009409f87eb0b12101c1f582d101362dda2c4c13f0fd6101c1f5831f0136069c6a7455581a62fc21fcc01b07f20fa41ae8021005e0f9c06880d3004a01641e28555157a302424a88f30af217f46158589118e177449945898a1215e4292877912662e4c2c48245126a2d4c4c34933956a139457d455580360fe402c855507f5176e51e84e514ad15561f4835d005e00940108c09092a0d7c2fe8555185614c45f3455586ba0d7c2aa88c70bb617742ef85e30bb22c3c1688b4313bd231e64d828a8aab0f143038c4909772ab42728af287f70fa401683e701a2034c1fd43f987f2016400d88c709762c0c2aa491b8bba246a2aac8f3078a2adc5c980251aae020c49985cf0ba6175c22d83eb01a6034421e8429080e026c6908a5b0aaa09745d14a5b8486247a499c5790a4a1de41e28b930bba142423a8495193616242038245083a261c49a8b5307d5246e2f08adc8c17175c22e8be5166a0c7a25dc24310cd0fe602c88c700360fe430588930976298c1e2813f1686101c48d89330bba2e92499c5fd129630fc52d491b94c229dc2ef8ba48c17006c4638b650eb6006c4638b6507f2016448d8933078a17f457989850afa1abc6158d650c1524ce2ee85fd078a04fc5a18407174a326c2eb831f039e11f46e484950afa24ca48dcb0f078a04fc5a1891b080e2fec5d2cc9b088e175c18f819917da17d25b2c8b719221b8225dcba514c50fe602c83f909762c0e6208f108977181c1e288b7116622fc5a188b9119a) (ReplayFast.packedGroup 6 0x73c0cb408f892e023a04ac215016d023e5a18c91106a2f740b883fb0efe01fc29885330ba6146404780950136337c1eb80310352137446685d3035213742ea84b11ade140c06781f70402098c08e82e5025a0c2a047cc3d0ba61dfc0dc887d1942136c26e808f078a0f942b781cd034a034c20e82bd067a098c18b84b100c62f945338a69172e2992031ccb90616095c0ac80af065a018a43ec4ef1812138418bc0b7033221f410ac317042a29e413989ee90fb33ac43e48cd857a033c28147dd993e183464e45a58bd239f21c4ca2d064a27821b5ccbd119905c66488171068723b411f894c82e314c4299883519220d0c04a8951106a14cc29885d50b9a24bc04d8c910a320fec5a185ad0b9a17541ff8bb501a603446a78263067a05c41838497096225c44a24343968632441fd88350a661f741c48b43192220d429885330a321f742d085ad07d20d0c191836b040a125c49b83470d7e1b043a78e6d0e721cda1b5c997014a012c4fa8bd103a90d0e1a18497040a12c41b5898b14460c9c4f6436b9b8633ac3ab8ac90d860dac672860d13da250a1a1c49713ea098c2d2834293eb030406780a5003a012c31581d4868724dc3bf81b9068612c465c8c5f04ae183414d8c968b4b13bc05b8ceb14460c9c25889ec87130ab407885a5057a0a9424b80d3071212c45c18dc319d61d5c56486c316ea0dae673836b19f10d0e1f483430e721abc69489f5064e288a1a1cceb0e7a12c4564836b18ae0d0c65747dd8a621464299883507f632445a18cbd119a02543ee89518b620af41ff80d317691f762ea85cd197a23343ee807f013600c42d683ff176a034c068833d04c612c44a88171060e25c2497c5a318860ffa466cb8107d226344668b27125d3396193834699770cac4d049a787b60ffa498c32b064e24c44d38b971349317e62f8ce5068632ea66fc5ad07fd335e2d78286997f330466f860d19c532a623081a91942328e60484e09943136c26e83e50352353a4f9c1a509b90dae4f9832706d627f2649ccc90262069c08e81d502f207d23cbc00716fe1e5a645c5dd1d7239b25d8c5f112a617624dacca11369266e193899a972b00d403349f394660c9c4f9492f847e24ba4f6cca904fe325a4ccc301022f045c2ec4997818202fc19e49939ba624924b8cca504fe324a10ac96f19d627b20b8c215060a0c2c089817092a70b4c676495192e2335c2248976928b0ce44c98ce3198225441938942832b08040ca49439286161c4a240b7931a02dc4a88ceb132a161c4c8495192a2254a05bc0b71315052e0a5819293270fa44cc899713261434651425786160c1c0ac82df04ae18345ca8ca901c6018a12bccbf1762322c68b80eb04ad335e4a48999132e264c1618b9896ff335c5bf4ced85aa00c24dac9ef065e26d24f6ca670b0e299218bc31713da25bc16189ee93db0b0c4f64ceb816e2d241938b36862f29a46e180b70e9a1acc18b89ed93da161c4f54b37966e288259acb3515f1335e137826916d1334622684f30bd533266908031026211da65ecb1b197a2b524faceb3162527ce4fa84f313e5267e193832b133d32f62518a9299733304652834318950c46193831095932b0c2798ac8996f213c279884c96ff318c1358b7e99430cac19389a89913030c068821e842b0b5417e4213842a084a609c2511ab52fee2f0891297b7118426e4bc78bea370c5fd4b4d89322f6a4b7cb4d1e2d25a63458678906b14542b985a10a5d20c6738877708be0f92417c82f09321294418482f92d21284417449b92de25d424d883495b3142476c480d835613822b3c5090acd1c5e0a18c128a9b17c42a6464d8bf617f456c443786560d120bbcdcd086d04fe37286f480b301640128b0d027e05dc56f849d094232f20bbccb7027f009402c8b0d027e05dc2eb82bf05a227442f18c8882ef01640128b0d161e177409f864d15e62b7c2f9874b1a5217742798e951ad504fe09f802500b220244068b0d159a2c3c27484e30bba2ab457981ab0e2e175c15f84e102ee3b2c4284717804a016409f8acd09c63284579413f827e12540128059161617f44c2857d161a1c5c2eb82bf1ad2047c5e3847715991c5e0128059161617f44c2857d197219345798b0f15be13cc38b4cc790a2128456f4cbd95161cd44284cb9827e32de0128059161a1d1e5e38acc827f009402c8b0b0bfa26142be8b0d027e2b7a0e4c2c1039212543a384769947328c4b84bf786463aea5c3c4e515611d1e08f8d6886c714741b14717889a1d1c5fb871706462e1c2664cb59212126448747018e022b52659c1ab063532c62798972824713cc0914cad89422162091c74d0e961c4c69481230999191e07486468ed717743b54cab8ab612d2651c983089618b449c4ca183560c7a64dcdcd08653216362863a8c5b178c3164c77894a12644264c5d86e20dbc5404b8197022b52628c8fd09ca2452624c09b03b505de0d583db02ee0b62622c19903a925462c38950878717f41e141778266026c0ec417182e205dc0ea4c438852310c1f54c41822e054a25ec4bd172d30fe1e283fe9873362c36b4c2b8bfe17f45554c1796a61382238c4f3153d016602c847103561d7418f85d709c21fac604c42707c92fce2f085f71ab12fc6113861b0d1e37525f6c2c105d9270624c8a9e926f2e145f649319262))) (q (ReplayFast.packedGroup 6 0x1846021861091cb0c9459148d581260a32465c2fd060207fc4cc8150828313840a084da86d710bc1b5477787be1dda067c1fd019d21f608181e112c90d0e02383429027250412188ca816f146c05b480f90fa203c40946998d320ad2466c10f0222137243ec1c11025210e1ed8360906329dc4f5832f13650bc624182f080d30364034482f883e0e3240dcca704d231ca40bc4eb0e6d204e5e081bb1779203e0df8c28806f00dc03348098212051a3fac03300cd0c4e16383128fcb07f40d84155840205523eec07b00f22eea322c6d30c891f6e07c8dfa8faf07cc10f47cb81d208423dacabf03e607523d8c11310611e7607a821e8ef710941ab838e8ee729ac45f820910b11dc61cc84328ed3014c02a82ee8e93198430d844f07f516ee09484eb0b751a26071868900d11d06204843486bf174c26e84e106be302239cc42707c5126e417849a8e57287419789d089eb13d405c46ad89da2e6a2f4c5e90d5a1cea382c1f1010203f46d042658466099219ec035020a06ec070819f067a019a381c1ef09020fea377c4171dd11ae620584831dd11956208835306fd14ee0f2853a8c7b044c0074627806a1952308c34d072a167e23583728a9f146c2b940cd82523b12065c1350e91017e161831280bb1804161862280b71a7c30082c30b92188a003c79d102e016c2d78287000e1f5c02d855d101209043d8405b80ba203c2ef85f50e9634a440d80070fae0334065805f00b61fd412188091d021454409859f0b0e183c612848b1a1d017602f805d000e1f5c2ad854f0b0a206c19d83230c221ed419587ca8c23017c02e805b0be20b942ea8304849f093c298460d993215ca199c1e906650bc60ad82f08ad3027c20245678af2159a2abc6ef0c4d15462bc8704891b080c246451181ba1dea0ebc5fb03ad095e2fd825685e307841fd4009874200e4033400582c200241cd86630e82005400282f089ab1394363406f809201ba25ec1291b7d0e2673085f486d70a9c757435d80fe020c202434381da029219ec66b0c610b962f8855082e30b640b84191960a05fe09a8b3282e334846498030823b0e2453e408f887a3b52031c063011e06441464063968604740318495011e05c4202840708ea30742e9852f0b4615ca08ecc3d00c6125408e8e8f092d05c624b8062823b05c4031849506ba05fc23e8135094e04720bfc93706d62d2a08ec73902fe0b9408e8327047e240c494892b12320f2c3b442e58bf629e453a89ef148a297c1398587079613942b442bd85860252031c0631879095e30085fd1455075e2ff86011435069622d847a80c72d0c031412d942613944fe40b78b2615ca031c063011e069405b8405080e1fac60e8abd08b2257205bc0b71695047611f88e4816f069402c8063025a047405b85db03ad047608e894c844309fc70540b784420c9c05b422197ca288450984bd143d047649f83270e7a0474538825683af2ca42c1857d1485069604785150a22018c096835c8313020418f417f928e255446a8991132a0c9c2f2850d0b0e18443b887730e561b0c381853e80c7018c5a54133864e0aba08dcad309d22aca067c2030635018e29984d500c502de39e80cf166d0256193831280c717e404a8557106a0164535898d0266081403182e5011e075c0d280b70236183204ac063106a01641728557012a062467540958aae018c2d0883500b20b942d682bd011e02540eb81d909be08846a9817f1ade338c5c78bcd19b6329466c8cc1054200dc071826f0c79025602c8199012a0626277860c80c720d402c82e50aae0af404787eb10fa018c61e41338eae1b0c4c9406381a60164068833d0852302403181d703b208840bf8cbe80c70164604842901a6034419e834319d606a420e83c501a617e43ab86c300b214c42ea85cd0a32353c1318063040a072c6448347009a24c40c482fc80c706e40ed8049026612dc03144d5811e1352315c5170a5d0af629988cd05790c5e2d98402816f01640eb81db021e18ac26d84ef19d62f8c05b42bd8686210c02c82bd10fa2d0c3ed87e5055a023c2fc87570d860d141a483171879183626d832d8ba614c218bc1e319d60cb4277860d09620e343ee8bd31a2e344c685831700f6036c1f880570d71233604785b1080d06a60d48bda90fb1fac1f242bd81a60af2172c93705c9210e28a85af0a5d0dae5f48cbc85cb155c172836a906307e40a847e581fe38923edcee71c510af606182bc8fa700fc3f2414f83f2044c0a7479793ee128c50142e597ca2ca458b8a2313162e8c5598b1315f209cc16182e48adf24241288ace801b051c006872087f7040c0a3435d8a2a15cc2bb85950fd60f8a18bc41319f50b961e58b4684af2f9459442158aca09e20c9c35d07c5052e1808d9505f9023e047877f00fe14c429985d30a2e146423d8135027204c42d7830b006201743cb412d88b22d82047c497011e14cc09684b10a6616bc2d681cd0efe052c5c78b6b194a09bc47b414b9c3a0c1a096c5ad011e05c441a85310baa145c28c84b1013201fc09687db160e00c2096c099013e1dfc0968b6b1606312c10a8b8e825b1dfc03f830b060e052c08f812d0062353c3e98eff10622e142dd414b8296064c02d8030842b065c5f58165108505c641a8058823b25fc2c3897c819f370c3ab86c3068a09fc5d640af839a) (q (ReplayFast.packedGroup 6 0x30de0038c36979b001c5e64363800e0d8a5e9c00717a534ae0038da28847001c2114b47800e2d1a5c0c00717012ec60038bb09a4f001c7324c05800e301258ec00716391c16003870486d7001c1b54213800e084a0b8c00702e133260038cc892a7001c4a942d9800e0b6215dc007057534860038e509a3f001c70d4d1b800e37c206ac00701a900c600380309927001c69045c5850615ca201c5c51cd106be2fd8a928123001c73c81af1ce60f7c64985751c36110c0488402993332642bb4d1983560c72688c04b08f5190e2ec8283800e344213bc5ff1a6500f601e8283044e021c3218276871f17c41c7454d84ba153208ac11502a1345e1a683729a2715fc26a4125824a308a687c40b06fd34362bd8dc889ab17fc26a4d09815a019a5d3cf150ba639ca4cac31f063a175416882031ada15ca14fc4591a49061e0c38bab053e34120c3c187132a2e9a038c973093225aa024c04900e12d160408b44977b33dc68483931a29134e269842703251ade20483f108663734045422b84562ef2199c1e906660c3c35b866b03411186230845f0061342e2bb84290ae5341e06180bf0a05340e29185729a0301e46c24cff890220222c8c591161d33ee6918d2b177d33e62538a9099e7027c55e432d865a11d2677c4af1d1d33b60fe81b499d7226c2738a8893f3266c4fc4c31864e309a616c0e70421309e1a38dcb1b851dbe784876f0579300619283128fcb2d5c19387e496af292427588928ccb30c46138c2d180219945ab4ce7959a15e456846b58d6a0af214ec8e10af2238a14cc29d053231824eec1bb19c91cae39589dc89231134279849099c704bc09b803092bb077c4ae45c58afe1712657c5e5195d0cf60ef833c8a7700e429d44db87b6136a610c1f7043d00ae0158c2099bf13ac72f4cdb88223842538c40b14e12cde0c28b36995307cc53b4b0383e62c0a3fac0d90fe901a601980688e07057c38146ef88fe1bba5f1c1d117c52fa60e58be88fbb01dc3ee41b783f206da610c01d19512d961698b6498370d6423d4bf998420fea064c0ef0191257606d895c9013079c404413f88260fbc1aa813f0eb121a626b8d4882c7058c43442a9827204c41b142678552099a042cc1b01092dce5b985f88a5f18ac29785d30a3211ec7338bf8986f30dc16c4cd983ee3552065c459019532fe12e8236997b1c8c282852c988b047c62245c589d2171265dc325062606ec5a8471789421c5a65ccc590e9a016c3a54caf8a1a161c29f4ca18a2a2e1a346c07b0d19327e61d8c0702c22da264ecc61061e319264bc5e31b91191630082c70e8510d62058434807f00fc1b986450111324e6888576991311242f08d7a800b102c0024c7783c2084219ec16506792c5e0928127111d212e28a8b849047105458b435b86b60e1a05ac8230252049442540b189521c2438686d50cfa0dfc05a80b10421317e20b847f06fe24a649484a898af1b5c318837f0162019a51ac325065e28d2629c41d07c514ee1d1853b1b7629e2621c1670f9636346f14c3d820a189a614c4131d5116fe36385bf0a5930962bf857b163d307608781b297d3043c0f881b297c703bc5eec04b014526be4cf89ae966b2cd458d4bdb8a462e125e9c5971c292f060168021027508ae1158bc1094a2b0a5e8c41d07fa0f9a5e6c083084e3ab25e0c22b15c92ef642b8c7710912eee168880c824711340914bb78cae04aa5d1c0e71a610bb617684810e752e5e19782c702861284645446d893211b25c3ce8100c52d4e2ac806288db11241b884e908d92036738880d019e2d4a5c2c3df0aed2e0e45e84eb15a52e06690847a96eb0ffc2028b6b81e602825a6c09b08092d1e1558eb09593039c5644b37809238fa591c0e91c792c5e1a78ea696270e446a54b07884237da581c17902a108ce119826295930a54325442381fe108a55fc427125d2ace21785028a6b14d43bd4a5583ca295253ec40f0542192a211c2a7084529e6070816b00cd29de0bc8696842b0a6c10a4a758762352a538c3931c2d297e1d48d4a822f03ec2644115822a045a52ac40d1a7929161018502801b1bdc37986610019290e03d82990c9528b61ab8d36945307cc6f740eb81d610e2513c4d71aad286e215850293bf17f450d49678b0215fc4b3480f901e2eda418c83114520c944ef49dd93ba29cc1928a26936b0cac19389a2934b20c41958327134904764da811c943f348c4ee49e193c226c419789e8943717fc3008a189427039c6964a11881638ba4fac41b0e4127be1f787410aca1bd437283d08e830fbc3a049ed81ca38d24f5c01506fd09ae639826b172115c605b8570914b0c7c0fd83189047208c09388a49397272c41449e1864e32ea4e5c8ed0412219a4cdc32b133526ce50889cb064a29524ccc57f0e6d26561cd83931739264e2f08b4c88df112424c846e9323348c6b08d1e92fb020c03f840092e31134266496581023872063c0830102031c26f495d837a0842063c0c7018a140a4aac5fd0af613b439b47e5910e13ac50144db805a117c27087e509b50936126855092a3125423e494789da221a4a2cb8715ed250e143828b01e2028a4a0c8bb09ce2bda49bc2c502420b72498c3710aa124be26b8d429257009462949298daa1c2248ccd83090d240e36a86c883db07b41fd400981ca00221e1c5790785) (ReplayFast.packedGroup 6 0x213a00cc5e30bea1d3434f8ec500821d2c35482c10ed21cc42fe85790a123964592823d020e205c64b8743126e255427383510c3a006422b86d3093a0dca092c1250692178c05a85f50e9a1a7c4158821019a2122092c0b5094a0d242f1882d11460b040924349816a1c5c134882b0691041e02085f50e9a1cc42fe85091cb22c9411e8743020e0d446d88de28693178c2fa87570d861d3434f85fd1d8a34d4422857b192e11a442442ef8bae30641258bb9063109a605a8717105a129425085e30bea1d5c361874b0d521d3434f82c11d8a057c0b382ef069209a4483482d816a20ae2f185f50e9a1a7c24a8ec50f3f047c23e4717907a02d42508a4e816b02d44ea80b50e2e210441685e30be61d2c35481270656216a38bc717016a178c2f9874d0d3e3b1c45d4717841a1c5c05a879e904b2b5c121890a8f3f178c2f9874b0d522484093824306562c7a38bc0b50e2e08345374717816a142e12188f0816b02d441b8717016a20943cf83090436142c10488808a17312c2858c4e904b02d44d8479f841a1c5a3b9ca9d18fe018a38bc0b50bcf235c12189d08b23047c12741278bc608b41348ba4816b164409385e7016912de6a4801a816b086c2f185f30ea61cb41848b430e2e04f425b8beb189602d44e58251195e1dca38bc4b50659179e5b881268b230834093450b8aba12d2136c24f0a6204e4098835d1a4d08365b88062824f0c242858591024e178c2f9874d0d3e08341368ec7106608fc415420d84fa178c2f9874d0d3e3b1402087570d86086c2f38c4f18960d245a884b506520e441dd868916b5049e1068591024e2b32106c50b0b22178c2f9874d0d3e3b14020846303721d2c3548b0f0b4a2f5c43e820d10a11a2613786888b23142c66a85e30be61d343988e590e961aa41608243048a130c3b4879f1219142e2f185f30e9a1a7c2858591112a20fa2c8c5e30be61d3434f850b19aa090c7628b171049142e285872511de08fc4a7450b8bc617cc3a586a906121644477883f058229442f1814305de142c128871714d916462bc875b19aa090c2c8471782861c5c6558c148d23227c46044c38af2348c3a585fd0bc60b042328e56898309140228e590a1217f42f182c11d8a08f4316876906a2041c30f861d0d22115c26084c30ace2f0c600829b1ba92256763889485c711242f182e2886303a443e42e38a1a2e641be854105c610c260cceef1925179e45b8c1914c512462f3849089f3103427c477181d21dc2002c0e10009153628f854c8e9303f4610402b805a00aa176c5e705d9042e0858748967b01446c749ef881227ba006c05300192c8e0b48c3c963b079459144f983ca13e23b8c40b0ee1189e0b486268a5b2cf458e450b9b8a34ba1b2c3650a1614b266ac5f90e9a1a7c2fe85091a65229e6668cd50726337244fc89f0806229a026c09b009911962848b2508ca188a5fbcafb09ce22fa45acbf7116a139444f4bf789ce13b45554843917613b4558451d82862fda093c12710a10e1628e838508be210a12fc25f121136662c38cfa9b2b047c73f4d89959e13ac45c4a9b9536229c274889e953713ac2768a9a88df04a42374d6d9ada22da151c5fb054535b62738af2939317842f189c8959707ec6b649a5895e11d226fcbe7161506b60d689a509be175c06749a5835a1382418c9a510612a661d483608c5318a454c84e515950bf617e8aac953b26fc27489c49157220427689be91432a7445584e911412a7627584ed1539307e60f84eb09d22232432cd891389218e43284eb10c527e64fc8acc9b23364448448eb887e37d474788ea9b2713b445c495b89ca2bd24abcd9312ae15ec4ad4d938afa160c541479f99f60cac3cf876a9b2313ac4334d8d89d622fa6c4c4eb11011e7e2c5879e932309cc4c8479f9a461d5c3618cfb08362f5c21b81e51745049e2f182c1024e129476446a19cda1d2c694878119f6106c19587570d861aa43cf85a5174a2f5c1a281e10d41361e4b584e312f1084e10981da9b0b0b443ec48eb9aae0ef2432c8f909da2192431c4e910c5164647888e711d2164447542a38bfa24b2131c26305460a1a6bfca4f093229225accb59114535ee3bd83fe9aef22e42768aae9ae7302400d4d718a32338a221c443087a03522c8c5fd1325088673687570d861d3435983270442374217fc59115e50bf62748acc828311640a0425f89d223f20a6c5f105fa0bfc12f814d004d35a622c85d89ac73a3c27d4d61855211ea6afcc9317612a26544847c866f37445314335866a0cdc06a430185fa0c0419a8e3a9ab3027455e4d5588ea353e22d8d4e9aa713ec28181fd09c1353e671847c9a9b116c23a4cad995a2b9a1adc41f06b5351610180d496db13ac5b64a898272332251ac5fb0bfa2c7a4fcc4eb116d278e3a58d2903561e0427787551ce126e608f8ec490fb056c43e49ab883634c2279ca8909e62a1a47bca8b0e77090c47b4313865e34a46db873b09de26ac18945e9828613cc2f449ab83320e5a4cdc99b1356266c51a89e2933727e4192899b137132e65cf83048a0f141c2ef8cb8838f071c2674d43913613b45404d3f818234fa69ec4e51cad34d6762811f152934ce2e4862c952b3a4454a8ed29a5f053c3da4b458bc23722003c00716891186003846099c7001c67142a9800e0aa2297c0070a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x20d400c469186723304669869113360df4418488f835e350c593469b8b6e1a6a445ccb9063522062768860817b128c05e487d8afe1604467486591a6160c47f485b83de2fe2420c94713f920ce4198922877b1dec1de483f97422b42419c90f094220a2416ccb5124520ae57184a110a9209e4e58c4a904b15cc2ba852107c51f264a1804b05151dce55e804b16d602841ff80c317691ad64b386b48897363456a4225844a0ffa192c44b15890b1e16383251d751ca620d8ba28d33278434c47178f6634c2339c67311791ad655c8583131d1a862c0857f12c50cfe18c88a5067d0cbe350832f06562792350c99d064e26b222fcecd08c213721f0c1ab08be0f8427045e98a4217a234cca2514d60c944ec4691936626bc197899f13cd1a0e5de868319ea0e646784683873e0e546824673841229a230ecaa5137a0cac51c45e987ba15da2f3cc1709b916fe5bc8b148b23128454f43a58b220e941d1839f17550e965ce83a519e9164667b8d1507422eba2b7c32f058e17a2285c50b19c1130e261856e87370e6c5b4449f99f2129c24f456f99a630445c7439b98d20e6c63645678ae615d4041828289e713cc549450b9e422e4224fc857093e2b92261c4c3171a0e645c544c3873a2ff21a0c0d30681130639485f488ef256c557446788ce11a627284ed1165119e44e84e7154d115e51781c51481114628685870c1e11fc29e43638e6230fc2b342ef9172139c57a429390ce139c48a426985a2136c4a9420b9d3a0d8c5d840b5857a27746df401980322754134801904160a4c05a82ef126a08fc46b42ef8ee6219205ac12f01690a4e00c85e684d30a4c1348019138a271c5b6820d11010a4e05a820b04d204be1ae824f025e04dc693853084d300642fe89d10af2115a105c019016a082c54e88ab0c161cd409a81a504d206640d589b71362268435a89d8841700644df85fd0af6115a042cad109d622ea00cc019010a262411f8019124103362fa874d0e9e1c8c2df40858bc600641608c23010a0334228812915a1033616085e30b22308a042c0190582119c06685e3016a11a46118085098204a441240858bc60b04611811f02b21bf426082c10bc617d43a686b31846021447b8bdf19762882042c5e30582308c17780851616180c16085e31846047c2fa874d04fa090c11e85270e86111c23b849504160cac58c420b8582178c2fa874b0d521da43ab86c3184601041a38345174a3aec40a820b040e0a4c085869885df047c73f8940810b325c0d78bdf0e4e0b042f18c23023e06942fa874b0d52021422c8d5905dd1306460824310d511a62858a6e88a3006423388ba819b033422880190582178c2fa874b0d522d0c4908b1118262c62066c0191562006423384c10bc617d43a6869f08d2130c0668ad089872d643484469956211a427688ba88d3178c2fa874d0d3e3b1408f8e7f07d2325a233c5e308a217d43a687570d3e1b0c69a820d003211442f185f515621d5c36188e508a200642f185f508d2119c260c57f161511a64a28b1913c62882233cb9b1631114600c8a66889f1dfc5b443cb87960492124c4691599070e39382bb11aa0352092ce590ace2f0c14d8bf08033049400c8495065a2dc424b412789d2258a092c125003217f42f185f50e9a1a7c5a18b7109620c1c7628531024e174c2e682650ade31ba093c53119961414233862c824b178c00c82490be9006605a861d024a056400c8746824b049c30e8125016a05640e1824d959a16ec45b41c38bc617d43a6869f1d8a093412284c30c8a070c4b58a3f1795049e22785e3024a17d43ab86c30e9a1a7c22881271a6a2f9a228c125089e18742f185f50eae1b0c3a6869f0bfa114469a812780b2049a228cadf159a264c556444f8372049405a8159049b178c12680450bea1d343988e590a1215e43a586a90d661a7c2fe82c11d8a08f472b862d09861da4260844f08a236d20c4c1350312126c67141278bc617d43a586a90ce62644192812711a519ce409823f11c1187605a86730bc617d43a6869f02b218744dc86fc8ce704942f185f50e961aa466a8b0f0656366409386a08c3b00642f6cadf093a2a2a252c35d05c72c046aa42258ef60efa092c4a5024a347430e867316ae14942f185f30e961c1c3a9872d0e9a1a7c2fe8ec50e6e01042be8b4305c603340908a31148e1f24525850d06fa08942f642e39116224444782e3112d19ce30e85e31a3a17cc124c74d0d3e164476242258a82113c1288eb7044a1a0c124461d8bc634742f9874d0ce6347466a8a62894b2dc409285e3094a18746bf85f30e9a19ce5ab8a630c8b17f4339461d816a12bc23a88eb088e156c1608b9914c9129609288f50bfa178c53185791b91126e16b8403863e229460e4125824a018c20141258806178c0928d7f0be61d2c2fe8a49149e11242ac8a650a1a17b2201c1250bc635fc2f9874d1492293c53184030892142451e864513d21d6c02c4125816a049439a8d1c824b02d40928135049d09a622c8ca3072d04962f185f30e9a1c8c05a87351466298c56c8a3d0eb61c9205ac12510aa02d42508ae3024b09a4092883688af26046e44269816a049425089c6824b178c2fa874d0d3e20b409285fd016a126c2be8c9704d211a47624269905a02d4092849b04d208fc4134349915a139c56d410789ce) (q (ReplayFast.packedGroup 6 0x1a645a4833b0836090c1e58345068e039c14a81e51a5a0ad45d686950f8a1f0c39043cb93d226c44498a570337066c358437d8022006406383df06fa11647318e7903fa341c5e9857486fb0064008837d087e35721bec01100320f7c70c831309b6125c258838b060e1a421b7c37d093a1242176cab705da09142fa87570d861d2c3548d29126a0b041218769129a16943c08437199e2efc0f7841b052a039c38b42ed8bba178c1764313818e0242176c245127102461ef85771932174c048424d87be11647318e7903fa2e4a11bc97909ce21d205ec36f01790046027826300222ab2027c2630022013c640824d0bc208dc6e4424d84c600440278c8117362baa11bc5fb0022098c587412185ae08da027c1210b060044131824d05da29cc61282d10022098c35a84a7050e0c643a3804e85db098c00882d114c6370c3ab86c317b200441318984849b098c008818f94c62c3c6e183cb116d048609080190b060044131818f049a129c4c2424d84c6004445b8b0f139226d412685f3092a27441608a1d15be0bb434e86bd1d8a333c08f81bb1d120bfc3b742ed9a521aa4176424d936a1d2c1268d291ad60bfc1898a1c879728741b3c74d0eae1a7c35986c3016909363ab86c30e9a1acc34f80b51345063e13180110e8e0932090c2630022298a066c2d117b100460908011031e090c0668c830486147c08f8e7f18560d9a066c011048a033409084a712c50f0e35f86c10d361cda0c7c0110af22ac409080cd094e1a82066c011019a063a1b3cdc90bc223ea0c7cab51b862e6c3a6875711ea210434f86b30d862272066c0cd00222ad2066c5810af200440668dc30e9a1a7c3ab86c30d6627f405a8a3c8243004459f8121156217f42bc83c3164e090c28f846b11f104860088ab50ac22cfc00885b704c6370c5cd87570b021b0c0c78dc30eae1b0c3a686b30d3e033409080b513f9063e168836717b2090c0c74371825214ac59843678486239a0ebc28706460ab41164121946e2ecc4f240cd9b861d5c361888d110637446728bad0486039c3b640118b6e075c168857f019a13b42728121048a0d9c0088371079622d448d8b248797004427488c91186370c2f8874d197a35a21b8c2d1094e21cc43c85f10a3635a21b3c247048a13b4186836707e621d42538c5508d2210c3c785dd1b8639fc3a6811f0e62308c16281248243090c43140cd83ae09d42bf8b9b061a091428f80cd048e047c1b38e7f06e2129c1f48dc90d5e178439788b10ff62bc456e812107950dc628f811f1cfe09145cd86030f9109d62bf8b9b048603341b8890c83af146413a81d710ba2102274c6f1164909d6300824303ae091427684e91536228444287890f1617745d68327186209d45a4833b045a079439446018afe307c5cd89f11132293453d89310d4612f228cc79f047a090c300827d0ac2075c27684e90a321ab42838c551b260c9c19d85850a9d217662a84691b2a2ea2356c4ed10bd146645088850f121e2c2ee8bad064e30c4116829104f22d2419d80e71b5e106c0f2864883af15fc1218b9b0a3e047c3568e7f03ae1462356c57f019a0dc45cd890c8c03090c2bf82450d5a18043e484ed10b91f261228b9b1afa3722356c86d0d5a25223cfc2430f92236c30088810afe2c9c24a879f0a3d1f2660f857f019a0dc447445b98afe0dc406645b7848623f4641857f1736033428f8371023e236464b85ff121239fc48a40cd819a16e42db8ebe8e8b214445b8ec713a10b8e1b782e28b8704a428fcb890b6e170c61142378a4608da16ac51f113d053616a814c8217014c0854213960a084a0e3c4e7038d1cf60748a548d6f0d3c4f7464d810230da311c1f1072d170625187908a332fec6e4451789d22662253c9430f9200740108e7f08ae17545a7831e88af15dc68583e285fb090c17e418f90fa21920c3c187031e229a171c4a317e5098e5a18b7100c6098a027c323055a013a16dc0df0d6d098e16d883116e2098c24a84570b8217d43a687570d3e1acc3618897094e1d14438896505c5115e1318b71106a31e444b85f50bf61d345f7857b12aa37246a1849d1159098e41a826318f2315455a88911631098e63c85f30eae1b0c3a9872d0e9a1acc34f8b71106a14c413185171172115a28bcb9b0c4623d442088bb06bd098e29885170a3217342ea88350c9a20c463c85f30e961c1c16d8b7112ca098c4478623111622bc191889b16f61cf245dc1990579115e558845713fa227605a889c91731d5c361874d0d661a7c2bd88b9144202d445d48b98af6299a457c6070af62bdc0918ae29137226c54144578af6115c45c488f9d1e39fc67184b48c9b20d45b88c790be61d4c396888f17ca2e6c4218c831aee071411f864c91372aec5558cd1154521c6438849d13ee02d444d4871941202d4456464d90e2257c4bb84ed1651188e2338b288c0717fc4c142db967e0b6c24b87011d062e6c5e789c1093215ec57142db98f22cfc16d8835179e193216dcc790bea1d2c59f88350c9a180c45784490a62141431182db191122be457857b153d22be3c888ae9173294c2bd8a3880bb113402e464d9cae2ca42fe864d0f222322455c4591cfe39142f34897912e2a4a44fc2d3197d223e4ab888e912f1274573489584020e5a448c5fd1a190a3607b828c84df2e3c1378ca49063) (ReplayFast.packedGroup 6 0x30a01ec7b1185e06f401e8c6081af0184102816517c237fc64f408580c20814001816517c2327c070805102b2021406b8dc481d731a463086851486005436c8ed106fd035e0fc8c2f00f207fc632804b00fe31c40f2810d05be0b44169895302760d2c0dc845f18c20a6418780c3140e131c635835718d21934768862481870c3c03c84f1061e01e40d083330cde13d2042c5d50ba2021205fcc9b011102ce1fb808b99361f4a042c159022a327a001cc3b01e62da2000cd0718e200046348003178a022c61d80f516d203ec631808518da103408d80d7016610cc37a8d830177092439f40b3810a0a04636408b80ee015c0428c6d02361cf405d808518da103408d80d701161bdc1b4408b80c2081408d80bf0c660972001c00118d231c40428c6d081a046c06b843901de30ec0768b6900ae0214636840d0236035c379808b0005000600080b3178a022e078808a816731c400080b301772da407b808b8116318a059c0b30236035c0458c6301f630ec05d8be102ca070470787f481770214636840d0236035c7198061023602fc3fa81590ec2327a045c29118c100060428c6d18e210340008bc501da03c40778c6301162da40288c3b010a31b4206811b01ae1bcc001c0031a02056464f87b1185d000e02886f70de618cc58e800300cd022e08d808501d631b2000c08518da31c4206811b01ae01dc0008c0700a607bc390836c800302146368c71081a035c06180c10176000461d80f5022e2da4028844b1a0230bc5b4803318c6046c0428c6d01ae0b6c3fa86311b060a0404542db82b21ec2000c077010a31b4638840d0236112c58e805100022da407b8c630a2231ac12482da8a2301445b48d4b08cb0ecc639444b8236021463680d706db1bcc1b4c43305030fdc633425f98de0e7c633411b98e6046c1c8842d18ea319c0428c6d081e035c1d08b6901ee03b46318bc507ee05dc288411b810a03fe6368c690726319a07ec1df03c230bc3cd8c0681f305ec6034085810a169c63a40f382b2327c0b28ddd17c1021604280fd187607940798bc501f2106c06b80ff18c60a5408d425d8fea08860ac8c9f02ca0882045c08b04930a0463042218ec22f8208dc07716d2014439086950c92360c0198c6316fe097459e40859a0e31c2022c25f010a08341b480850236011413e854f044209140224221808a298c50e8b0d175209241104369808a0914587425f8c4608fc022c0450237046c131825e856306ac2d44045808a1d6c04241278486237a022c98b010a361c093854f127e2534302898d064e17741b684ef0676161420d8dc3184e2e9c3a5875703ca262436188d10f661ebc4b5858b0b0e0d144c382b116a626142328b25059e0b34022836886db262c0428d87024e153c49f836d12990216042844b13f2066c5c1444b810a2cfc2ab8b8310960062042c0850b9e27e2042c557167e212c042844b16863622225cb830896161c19d83231d261f922e7c2431b2116a64ca875c8b37018c297c55d0a5d166607086168a970474274872a8a8f135c39c4469869e0fd46148c85011110f62108d44886b01ec71343858cf619ac084819f06e312e427d435b8272324a17dc6ff0d3e205c172c4eb06e10ace193824318622eb4122833b169208b407381e5053626aa154c303003509fe5ac88bc82c30584004425d81ce0a146f982090565070e37d843482ff02dc00c85f102fe39fc05b82e502fe0fa434d81c30af2082e2bf8ab083872544593417f816e00640bf847508b604d409c830b0b9e09745998cc882ff04c409c80b7003211cc0e18b6502fe0aa4018854b0c6d070e05b8019027204c423981c312ca082a0e1c135061616642cd847306b602fc4cb81c30ec2149417d85470b5232546538cc50e4a2adc13f832710250d6e09a81391b2e16a45b083910ab62e446668c95194e00e4148827f0d110b9605b82e508b2359c733801906b62ec41c28b6086b70b946b382a91cfd0b9617285d303223582172c2e506b610fc5b0435b92fa0b9473384e916ca11a424a85d917620afc0d2811f181617e2172c2e509d2231c4be82d519250b9622d85d7016e10fc1ad843d07d62d34172835d19250b962748aff04ba168c172469b84863142216c54508591a6620483ef0eb110d61c98434882f197436a848b082e27ac032428d9c060a34039460183b607640f8879c809b04e402645cf8b9e1802348c473077d1936634841718e110063bf840088df13ac23746438ef620bc1ff462b8aba3a0437e862b1ae1052e2f8814a8c47242427189148c1b2f040d2460399b2188a300c5d30bae232a2cec7b1112a16720b8ce6702e116de6a68a88824f049c4b545a5866a2cba2cec4590bcd160e4e08a96829715ac086814a8b030f6419a454f835a0162105c2d1041514662b3857708522d1a1dec0f9080d0bf61de83fe84bf0bf412f41938a9e15dc2ce819289d3066c01284e90b663b4a274c19b1e22009226dc3dd07fd129e1ee8030835b39ec2e981ac888311046bc44699a9a33221e5c13918910df6649864285db090c65a41ad87be3c543bb81ad1565017e6df8c4500bd0ad62578d4f1349066e176819b0022006415a8323016e2d9c4798a3f04590ad62f4860d06320c742d4864c83370bb41be82b513b21a6445f8a2503362bea15ac27d1b861d5c36180190ac2))) (q (ReplayFast.packedGroup 6 0xbc408bca2d18d10456073820e82231bbc61c8de2810b122c04280f988fe122c07c8c6e821b00145f08003040207dc0fe8c07187630bc0dd8c7682130ec40c5807281f700246f0869881ef10ac7894039807229e2075c303185d02ee3fa80d91c6d02ce1dc8c72800b021c002406f8b62168c6318c75052a36aa035cb69000609ac035406d8daa19741bf8015028d00160028c6680932da401bc751001b03a400186f70c6600da002c00518de31b403783910006000405d8c71081a03ac61d800d180e01b45b480090a7618e40dc86fb01f61d62006c1e501d210340018481009213e427b84b9001a30bc0848cff02c6199c0dc86fb01f610ca006c003021e02cc07d81b3086607ec37b800d18ca19841988148816706e40e780b31789012607480030e361c7c37c86810866012463b40eb98da02ec638840d000a31bc001800101d6301c24080f703de30bc0e58be903e212e410c84f702fa1c645b48633001103de05d8c71000a31bc63680eb180e12040018cff0cc618d40048b6902fa2132075c00102da07cc036821901ee2da205dc0eb18761d9c000800501d630ec0fb8c6d16d203dc05d821881d70014037800101d6301c100806d14360efa075cc6d01d2043407d806f072203ac37b843a81d731b40028c6f01d62da403786d90d721194634410d83c231b400181b90f9619ec6c187d3178a073c1c28c2e81d731b4074806f0722000c00486350c7219fc37d8c77037203ec21d400580de00140754049837203ea002c04902e6301c0c08c3b18da06145b48005091631c420580e900de0e4400180011656319c01c8009069a0e0431786310c7218cc32e86fb14222f140868c2f039e0c0c1ff8bdc821b0014244848f03c20144074807902121d7c30c82c90a1e1d0c2e586ab14fa0baa07dc00107da0fdc5ee8bc48093012425940f7800606e40e887a1178902ee27d84b900062da4004862f0d8a0d5463584271bee0654281406f8092125c5be404980922da40438c6d017601bc6348c670006002431c86fb0d3203da024c0bb00020122037c06f18de021c636839901762a1c23f8d6318e102ee0378c6f010e31b46398c671d1e043463483bf01f6120c05d816f180d043600183b316d2002431c86fb0d3231ac3bd8d3b0a8a0fb463a840f0eb103ee0378c6718e60e44637808718da118c001810d18d20ecc5b480fb00110436633839100de31bc0438c6d08c6000c4948a7081f718d438784a881eb10344f640bb88fe120c6388ddd180d01be0438c6d08c60004633806f095e02ec1f680f50eca2da207ac0f5000600e400486310d96345c075c0f318d101be03783ed01d501be0438c6d18ce03d4231800300de061407d406f810e31b463380f508c6000c000806f01f72da401c80090c621b2c68b837318d20d3c07bcd4b18d503d60008393074231a459b8b688177319c0438c6d08c6000c075839101e631a41a680f501ee2da401c80bb001103de25780010ec903d663384af00020fdc5e28be300962f7461d81b9039e30bc07a8d9716d103d60ef80e90006383c00440f3875e31ca075cc67010e31b42318003000203ac6348b371a962da463583a1007203be00483ef069e02ea075cc67010e31b4231800107260d3425a813502e606040c28bdd180e30ec5b48bc5007205841fb80bb980618c2045c5b318c5021e2d68c72806716ac6314003800630ec0ac8033043500f62d18c74806706e40458bc501762da401980d900a201dc01e8c6d000630ec0ac8c730b4616c463a8c63052a0a14043863b0d2e1d240ee89f518e103161da8c72817700f463681590fb6000c61d80bb0ece2f8205fc13d0276044423a40bb98de000c61d815f1452301a045c0031876022c0e88be101762da40ae8c0702d231bc01e8ca918d902ee0018c3b011607340e88be1007a31b40ac8479076e31bc0af87b5180d022e0018c3b02b2000410c8d9d16d2000c61d815903e6301c0ae8e4117c100f60018c3b02b2086c01e80031876056400081d117c2022c5b4815d0fae301a045cd9d007b00f463340858f62301a034c0df017d00f60ac8001007a0e441d0807316d100f65e2800318760564034803d018a094a01ec003187600f41fb80df010a09f464d8e42810b000c61d803d07ee037c04281b9011502160ac8003042e30ea034c08516d2318c5e2806907ee18fc05d406996d218cc5bf8068810b2f140428c7281af2c0c603408582b2000403983bb076631bc1178c68807b103c2068c7506d631c2001c1590002000c5b4803d180e056c3b28be0807f0fdc01f403d82b21ec40018b6902b2000401e8be102ce021463740c3800202167168c67185e2f840dd8ddb00c20e441db83b118da193407480b31c062f12030c00100e500f60018b69000201b2001c20502b201840b2816b193e2f84637810d000631c401e808502a605443d8814b01a230bc3bd838d18ce31ac1d484c7027e31b2042c061040a000c638816517c2327c08680e102b231a40428c2f01ae030c09e8463072e319c7688039069a04ec5e0804b178a06f4234803f07ee31ac1f68c5318d9030e086815305be30bc3268c71037207fc63281e501c201440618c6503ca0384028806101d5035e030820504410216030820505b6327a01ec061040a327c0708159010a2f1406b82f7007a3192061cc610532) (q (ReplayFast.packedGroup 6 0x30bc0828003037204446334061802e31c41e28b6900d2045c071808b18d900fe603802b9b7a30ea00bc017007a2f14015809f000a2f840078c2f000200fc0dd8060807f00f45e280170056027c6338001007e018661d8d3f179900ae002803d178a005c23e8c6700022f840078c2f020a0fb41fe8c6d005602840dc803f187601140018c6f1bc6196431a800916d2010c1cf846b0cb61b4c1b983510c2231a41bb86530cd213bc1e2852b18e609dc1d9819f00c2079c603402b800a2f84637846b00860e7c001804716d2002431886cb0a260dda00bc427000a2f840078c2f020a00f45e28c6f000600046338017014e02941a181b900422da46f18b2307c6194c05684b91c19005e0028be118ce010c213800f185e041403c803d178a31bc001800104fa005c010804707c630245b484b90ac201441d1833d18762f341478c61044e09e434786330c3600241a68c6d02ca31a200bcc6709a6109c0028be1001e30bc082803d178a31bc0018001014606e46f186530cd200fc61d801707ce00ac1af84b9033e02b40f381e90c4e301c6328b6905f237e201fc00517c231bc0078c2f020a000c6f1865703be310c63680b30402046a00bc5610372134c2138c2f0106001400081d503ee31847118c651a3e179c412400f807a2f140418001007e31c421384d703fa035400b81b9001e06d400e811901420c641528286802f02c46368c6f007a2f1401f8c71084e135c633839f000a2f84235804303fa000404180d5000602a460381031bc6194c32d868b0daa1b4c35c8c691a76289c1f68373002e02ac67681cd086230ea055c561051e0c3413d8c60815300fc63881fd09ae109c01e8bc50106000431e8113036e02a40ab80af066a24ca054c03d178a00fc638863d039a30ec26b81b70226319c0008083016231b4637804701520fb405588690a5a347c2b340ab873e00145f0846b00860d2c1ab837318d21b3437b8770815300f45e28047007e31c426b8113084e07f404183e71b52171201fc0b118da00f45e28c6f000602a405581cd1876079407482110d021bec01f8750815702a4637800517c2319c23e846b114502a601e8bc5078a02c46368117008e31bc2068083000a2f84001800103720e9c1f68c67008611ac1cf80a908661bdc36c86610d9a1c34377870306e60ddc2568c69180e0d2c0cd84251c960e3c4a98300815302c46368c6f007a2f140dc83c5022e0e9c633839f000a2f8402183ed081a066400180ab015203a461d8d41180e3184240822710b6114c0e3411796d2039403440b1807a2f141e2800107fa045c63880b103720e9c5b4806901c221dc61d40b18276136401e8bc5022e31c41fe8c6f016227cc0f883a718762da429d8c66816304ec0028e89000200f45e283fd18de2f8469580b118ce004423588a8816304ec01e8bc5022e31c41fe841d18de020c1e281cd035230ec0f280b107ca04fc5b480e100d104fe2b0828f008e0d0c018827d0446340c630827912d204fa058c00517c2000c1a5835718ce31a4235839508fe02c209dc03d178a045c63883fd083a31bc0028be1000634ec1f18c6718d20d2c235839518bd045e1fe84d703fa151c5e885211b5215ca01ec03d1876045c63880eb007a30ec08b8c71000a2f840e0801518de046c10080b30cae052a059c67d028d00f6637800517c200f45b480d9016630bc0df813a81670f1401e8167157e31c201ec03d06ae34dc01e8c67084a31bc0028be118da00541fb81b9037e30bc6a08c07016624bc63840b381be10342408162807b319c6348c6f016601846038483000a2f84001839502da05a47748c73083200f2059c391016605a20b6c46b125105ae3818d510ddd05a6634800517c2000c636801501be06e40df8c2f1a82301c55f8c710816105c6f5406182ea018208bc3c502ce00145f08c6f0006036c0f281c1002a084433e8c670db21bbc08b416796d2036403441659a9603d61d58c7280d331bc635800517c22da401a800300d203d4636406998de00145f08b69006a000c000841d00d211141c880670c5e1b5432e86e30e06301c20e8c6f000a2f840018c6708d61bbc63486131a763a240b28197109105962b0808300021324147859718ea106c29a858e80d300145f08035000600041f683fd178a319c1d180bb037207040df8c3b10ee30ba01fc399162631a200acc6d01be00145f0803b000601a46378c67073e11ac3e9803f0c7e00545db406982ca31b406f800517c200ec0348c690762352c63583f1081205dc044406998da00145f0803b0816319c1fb839300d10596636800316d21e84633416380ee00145f080030002040c0f78d9f07f60a3c32f80071b06121c61d4161800a2f8461781bf16d203640018c670f422c8c6368c6f083a057e062876282bb000410f414987fa05245e2863f0c82360c03b80db0cc219fc0af8c2f145a05720afc00312b905760ae81fd09ae34e20aecc6900ae00145f08003000231c432681e5010a19241fd828f180e07e46954153883a00040628444829700145f081bb020a000c6378de318cd05260028be107da0ff42438bc4828f0004695800517c219b46fe814718c60a9464e414783be000c616413f80060a9c1558c63022a319208dc00517c2046c5b480e102772c8c633411b800a301c5f081050006319c6f186530cba) (ReplayFast.packedGroup 6 0x360453c4027802e319415081e3001a31bc0038c6b00fa00145f0800308d6009c5b4803900a6002c02b8c0718d201ac5e2806901460fbc636847d075a1f42051c00718d60d3c0028be10086000c1b986c90d9e1b1432c83cf025612e40dc81bb173e30ba035c3f504b100e60038c6b00fa0034637801718ca078c150802716d200145f0803900d22f1406d83f512321922034c3910efd00e60038c6b00fa0034637801718ca078c150802716d200e407480db18da2f141e68c728073001c635807d03c60a840138b69069e00145f0846b0086000c32586490cae1b346d7837307da0fd45e283a7068606e413e8de300260854630402780a20e8c0708d810071005e0068c6f18e208140038c6b000a2f84000801708423184633804308d60d3c0138b69032e01441d180e1007218bc31886330d8a1b2c1b983f5178a01fc68f8c75086a0f4c0ef81e1097230bc60381b702260cd47184027800a2f840068c6f18ce11ac638800718d6000c000802718ea123468f8bc501020fd412c8105185d009e0028be118ce010c638801708423184102800718d60a6c0138d1b010201fc61781d3101e2f143ba83f508a9009e0038c6b18c21594633800118c631cc1dc8e990d261bac14b8822802f00fc5e2800d18da03a4638825f000201fc68f8c75000e31ac63086b718cd0036638800d002e009c034803f00920e6a034c02718e2005c0038c6b001a31a4208805700fa00145f08001084211141f68ed101fa31cc2d885a318c631d407382950c92360c24380498efe2f12013c02718e100fe0028be103820052013c017004e036c070844f1789009e0248421000e31ac0068c6908220d4c00b8c67007e19ec32f8631000a2f84021805700fa000c000806716d203f4324828f004e301c081814500d201fc06a843d03fa319461783291b7101a600080490842001c00b837a804f08040bd80268093001c635800d18d210441a9801718ce00fc37a8c6d01d21d0201fc6e5000e31ac000803f18da108422283ed06e20f3a01fc6e506e20d5200bc0c518ce001c635800d18d2000c63680e907de31cc1dd8b690012070c31c400d800e31ac002800318ce003463680e9002e0e441d88b69001200de31c86fb0e81005e215838706b20014007c47b0961003621583a9070e306c2584007800a2f840078007187600345e281c1002a297c0068bc5000e30ec0028be1038200546338043001e000c0a983ed02922da476880ba801b005c1fe8c6d000e30ec0248c71081a00dc63480e907da003c01f8d4b08660ec40068b68809300dc63480071876003c0028be11a9601241c883b1185e2da41b8833c809307f407b4037800e30ec00b83fd18da0fb46338069185e01e40ef806b009200dc0418001051e0354101829918c901ae1c9840b00ae191a034c037009207f47894049802e0ff46368c670726102c0038c3b01d20fb40028be1000631c403481e5042210cc0dd86f7001a30bc36c8b69010a29c201bc01707fa31b463383930816001c61d80e907da00145f08003084e0f5c638806903ca084421981b903761bcc6178417173e301a00bc0071876319c001801718da03a401b8425084e31a463880690726079410881b9074e012201bc037002e31b40038c3b001e00145f0803f00d631a469d8d4b1dbe12e41d88c2f067a2da2035c06b16d20e9c01b8007000a0c0c0ea406b8006005c6368c67001218d433f840b00ae00dc0038c3b01d2020c0028be10002043406a828f01d601e40ef81bb0b3100de0038c3b002e31b40748c67000631c40f28069042206e41d38b69074200da034cc67001e000c33e863300122da40348a7518d101a633c803f0006319c33e863300122da436c8c71000e30ec007800514e2021407c841700c3030c603403f98ce0e441c98d4b18d1005e0a9800e800f003c0038bc5002e10741fe815e802f003c636801718d203cc6a540178006319c01f8b69001218cc0728051001e0184603801703e630bc03c806903d631c42138df680d3102c04180010c960a3c06a842918ea10d463040618816003c030800318ce00fc5b480090c5e197431980e500a200040328c7106062f34617828f00f2079c3254061800a2f84080810301ad00fe0038bc5001e062c7014007801e00145f08007185e06fc00a803d007e0e446a58ed0807f00140078be1000e30bc0df8015007a2da46338043000602ec1f68160807b062c3ed400780ee003c0028be10006005c6038103157e31c40f780070e0a0a3c0b28c690c9a122c6cf80d901ba2da4631818b031a31ca003c00f002e301c55f8c7103de00145f0810300a601dc63380430006000463680df007a103463484251a96001c1c883b1075e0a3c6c0806a807b0e4c205802b80ca122c33386df1c2d005e0898b02801f319c01f81b900d20d5c2128061001e30bc00b8c7103d600145f08105007a2f1463780031bc6194c32e86690e06067c60384b907c60ff46368c43005500fe01e8bc500c2011c00b8c71001e30bc637800517c2000c00080a307fa11f46368c67073e11ac01f84a90902301c13f8d41037630ea01fc00517c20414001870b0e12362c32e8de30e0606ec01f4069807a2f140308047002e31c4637800517c20004634847f00d2028c1f683fd18da319c53889030c2101a600b8c7118de31a40028be1001e)))) (q (q (ReplayFast.packedGroup 6 0x2e6c3a98ce70e5a2d0c5678ac3038a2dc4542400795a629240048a03000e161456a800b864e0cea003cad314922b540038ed71599001e0048a0318620c9c5a481e50676370c3ab86c3068a1fa4003841b0fda0a540738c7a8013001c4b587ef008a3a4c56a83231b862e6c19d87570b0a1b0c76b8575068a2b34156857f05122a5c04b8580800f08fc4844005829e055462084dc80070474623400198ce00145f0800918de11ac001801516d2001c635800d000200d41c880ef01ea31b2004c001072200545b4800d000e31ac00183a918da00246334001801630ec0148c6d001e0004019400f801a00741c3835918ce00545b480050746003c6374001805231b40028be1002a2da40018027000e31ac209800118ce0d3c31786c5079e12e42794001805231b40068001002d00a60038c6b18ce00545b4800301f50076633801516d200340038c6b0006107c07d8c6c802b0034232800517c2319c0038c6b002a31b41f7801d18de11ac1cf8029080229fa014c01d000a11f200ec00d001630ec0008108802b002c61d803d001a0eb420f800b1876005460381f302ea384a00acc6f18ce00341d68c73009200145f0810300a611ac0038c6b069e010c03e83f5002a0dd400e861f0c42090c037401d800e31ac1a783f5000a2f842358043002a08f41ba4015800a2f840818053000e31ac1a7804300fa1b4436486210c2a08e4037400d801630ec0028be10006003400e8015005205d4633802b18de11f42358846805705d43ed4029802a002c61d800d03e631a45b48029073a29dc6374029800a2f8400a801d000e31ac63480030caa1b7c31c8027972a038c045401581fe009c0058c3b037200545e28c6d001a00ac07280288057001c635801d18d2195436f8639004e002c61d81b9002a2f14006800517c2000c5ca80299b7a2da2013c01d001630ec00681f3000e31ac6348353000a2f8400180011a8208645b48179006a31bc1ce865518ae1b6c3658c670e1e184423583ed009e12aa00ec00b187600340f9801d02f2002c0ae8c3a803b31a4637847f18e200745b48c6918de0e74006800b187607cc67e8c6d0056319a00ec00b187628a4006cc69001630ec0008c07004e0034245848318e231bc0c584ff0372380c0058c3b178a00f400a400d804e00340028be1180e040c0038c6b18d20d4c2088057001630ec03e80290caa00dc32f86e51b06336c1e884b9007231c42638c2f003a06e40e68bc50076023430c827118c100760058c3b03e20e440028be10366007474f8c6f02d6319a01ccc07001a00dc32f8d830cd600e401f81b900a2011c61740518372002c61d800517c202040e6836b178a318c01d80dd0111011e0058c3b03ee31840028be10206000c3d18e21061a3694632403998d2001c63583530822301c0068029070600dc32f86e507a2143466d800517c2040c02b807d165631d429c8563008218641148039098a30ba01fc00b187607dc000821c8073015c0038c6b00fa00145f0810306a6010430c800b187607dc000821d000a2f840208d83001630ec0dc81cd178a08ec0464037800e31ac6348c07001a0d4c208800517c2040c02b807d0006019440481ed18e230bc6328041006e0f44373861b044e318201bc0010102347c0038ece805300145f08103000e31ac1a984110006000436b86db0dca198c1e88065101207b46388c2f18ca020468f8ece804f301c634800718d600145f0800316d200d40138ed100521952013cb69001a301c634800b1876122c63881f7004e33f41cd4027800a2f8401a800718d631a42088003004e31b40728ea500cd00ae0038c6b0006002600480e5006d009e0058b07187500360028be1180e040c0038c6b18d210440058c3b00060fb40068c6d18ce0fd45e280271da200ac019cb0718e100a636d86df0cc618e468483fa804f00145f08103000e31ac208800b1876000c02383a70192351c0dc8c2f18de079c1ca84831bc601b4329400d800e31ac1f78c668017319c0058087007e2f14636800718d6000c07d844e8017002c0438c6d01d2001c6358413000a2f840018391001a31a46338043069e0fbc07d843316d21bdc1d886cd0b3e31ba006c39118ce001c63583530016021c63680e90826000c1f780fb08662da437b800d0db2343a00bc3ed1c090036005800508fe021424580f900c231ba005cc6718e200340038c6b00161044634840918da105463a802718de00145f0801716d200d453c86310d9618bc345846b069e0dcc1fa83c9078e2f1419e807f185e07f42118c611d32318a00bc00718d6002c2088c69081231b420a8c75075a005a013c391002d002e633802718ea0034637800b07220e546348017885a31ca005c01718ca078c0068c6f000e31ac03e800517c2002c5b4803501c20a6401c400b804e31d400b8c6500a2002c14c803280170034637800718d600145f080530016301c0148c6d18ce11ac1f780a28053015c6348c6f000a2f841d68e0718ce00a423587d080a303a40738050806731c40138c75085e005c63281e3000e31ac03e800517c2000432787210c4219e40198bc500fe011c03481b903760284617827d03fa035415382b718c501a60f1800718d601f43908679000604543e5805198c616ac636403383c600145f08003038200fc08a8032804f009c633403980a2) (q (ReplayFast.packedGroup 6 0x3c40140ad8e261acc3e6807900fa01ec3f887e30dba2014007881f1d0a1f1a054c0a9015a01f403c87130dba1acc33a806f00ee337c0578805014e0ac43c940af906a01ba056c06f106a1fc2054c6ed01521fcc40c86ed015215fc359806f0f9a01e403d8e850f7602b45cd84ed05621e2a056c57f0e9e13543f340ab89ca133a037c0ab103220540378e588157205440c80ab00df1ccc3a7806e815702ac4088b43101502ae03e807b0ada2072054c07d00ee15fc743408d8d6619d403c80770e220232053c7110f8d028e38986b300f201f405387110145029e35987110f7502963f5802881471b743df408d99be1e12042c7a919be08343c1406f808e17e2034c07501aa0b7c03c807b0fba30cc69080ed01e20bd41798664809f166c022404980420064024819b09d22d842e9845908b6115a024c02109d20114004804915020b8c54f404989d200240108c5d008a00642bf8b5f009e02dc5464021809201a401084e9014628f2024c0690042066c02484a10e6a20f2024c069004213a400c819b0092176c03780cb136200cc41e8b9714d5012601084e9147a0084560874b0d521d3438980690032066c2bf87cf13621cd441e814300923af41918033193234641e28a57014a11342c44069949e008603489c700d213a40cd8019011a0084037860b0bc21cd44df89cd106e15fc2ff84a11cad01a604280691d2e00840cd8019011a01bc27487350612029c55388450bfe113425081430c5a14a460740a7848624542bf85ff09ca325a042c02103360064046806f09d22a7c56d857f0bfe139462d81c915c2174c0c940698bc6066c00c808d004201bc0c884e9014e02a42bf808500d2301456d84950bfe34f2034c085014a01a411a86e08153066c046802109d22a7c39a831f108a0c7415f84a10a39029e09c8e670bae1cd40fa40a5863e02942eb8e66814b0c7418f8323057e0b5c2f7806880df064404440218042090c4874021806601bc052808d03361cd42838020814b12840a182c680df02340cd850700dd028e00485e108da12642fb408d808a09d42748ab5008a13a42c185f90eae1b0c1228963011a2e6c2fc87570d861d342fd898109d2149c1438bd9055a0afc11684370e86187422489ba811b00644c0856109d202341978389068a039c4fe8bad048634b2046c9c311ca27fa045c3790dd1022622c83e1101a399c16c408387fe101c04d808280070ce40014085805e148c22b40838106129a038c67310ad011e039883f010a1d1c04585fd092e011c6bf80890786147c5ac811f04c620b454a823f00e1022e24b84950af6160c2ac843f0aba0bf2044cdc9168a147c2ef81290ab22b1a042c2ed00e7021424a8951023e0224039808b0bc2308c15f82c3006635347478188811702143fc808b0c562ba2045c243122101ce4a8811f008e2cb4045808912a2047c02384950a3e15ec03985e1010e308c6a68df5058600a40194073823e2a846a68df5005201cc575408b892a0cb2044c951023e011c24a8bef0a3e15e419685ec810f137c5f3820a810b08ac0428495065a331a042c82b0af2011c5cd8cac80e72ea4505404780e6011c5ea804480e7011424a8e8f00e6011424a8087010a128456d84e50b22353423e8cf3023e01644b98033048a0b0c6638c230ab231e2043c73500890216022884f109a13942f085f5108a1d346a6847d0d3e33cc08f8059010336fc0194073808e011424a84d1093d011e023849517ee0d2424e8ceb12de250423380450b0e0202023c045092a01cc2338bf712820d242ee849d0bea13cc3a9874b0e5a34a4023808191d6156c1774073808a1254039832d05fd01ce022849508fa04d4121883280df05fc4e9406d834e17a4141852d00d72b2c2b94069803a3012033c00f0c1a093c3b9853080c302fc23e405187be354c739404f89462dca024c5e317d900a60148d72808f17942284043830e1a0a01fc0450b82002201ec479077a01ca01dc129001100ce0198b71007300e410680328073221c5118039008a00243cb8790807300cc5118263006f0cb409784b4806b164c6814033824e2872015ca0f1076050c4d4401d895e007442b4029801e12da010c17f10a50076257801d1d0621441218828803b12bc00e88510ab2214c74085cd0baa141442685e1092a17cc3a58d290ea61cb442a88590b0e32bc3078021067614f4242883705c22e62010c587195e183c19d824b196e0c8c2ce8304803b12bc42685e1092a17cc3ab86c30e9a1c8c42a85510a56007442988590ab605fc4108011087e0d8c2c285b5055a20f46e888391652003c083401d895e215442685e1092a17cc3a687230aa214ac39885fd003a0f146fa884507e62c9a00ecb5d10b1005e19a8018801f0c4c00782d1063e005c189800f05a2229406383ff04c2110a007c00f00420ffc2d685330039008601480210032003c00d8869063e17542988c7c8053003c2a78b750036031c1ef83d707b621a452282d90635009e55b8927047e263a00ec01918f9005e26b801a801f007400780170052027c013877d1aa500a65bb8016804f1d54270401d87ae005c26b8083050e1a9415d40179d9a024400d82870b660ffa00ac22b17d5003e18b8288801b177c260853e8013242400482431599002641a8ad30032001e56a800715a22b4c02285dd1b86) (ReplayFast.packedGroup 6 0x12c5fa802917ae2d5475d874b0eae056c011404b93a205642f680290e961d5c011cd290d52008a020c05513a100fe4c782af124d008e5aa80410582178c3b486c30bf62f5c67d832b0ed6322c01184371ab6106c14a81e50a6e0954073804d00f218b2014ce6d143d004e52281fb09b90036049828a80172bec006803f15f2002c00c8ca115e5003657c804900170034122800b001a2be401f88c501760034005801304e62be45d68a588027002c006857d04fa158457c803f010a01643e0804f142900360068033002600fc4bc800b0ac22be43ad826300ed004e005857915f201f43a68979007e1d6c00685610bf6004c060817f00e6285c0968b208027002c2bc8af912f200fc3ad80850bb62be405f803e801b25e401f800b0ac22be41688c91001a181c2bc802900c900361688af900fa1d2c694803f00161f64006875b08ee0212006caf300162be42fd803f02fe0114646400b95f201f43ab86c30e9634a43a9872d0e9a1acc16f85dd007e06e400680b1011e252c3d5893d186237440058f0903ca0a54073841b009601a4346866b002608c40cf8094811f2be403e800d016200fc0528ca1048a023a052c0b1001a2be403e87570d860292058c00d007e016401f800d19420672052ca5d143225fc0998916811f25ec52c8a15047e0b0c03a400d814a2bcc01f875b001901be04f8b410166023c05884b5013e02cc04780b116821c9c05c85b71a060a242af828d0b560e92006c0c500de031457c85dd0066200400640c595f228ec2bf85db0109030e1688029805215a2060c9fb0a2e2802037caf90bba075c749404b864e0c4418a85c7059e0b340cf86710cde1c74025806f0b1e015c2a040bf80fa1d3402fc6b30d3e017a052c20d007d01ee6e187570d861d2c694874d0d660af45d68c311e12374400581eb0536039c20d868c80ef2be401f8afd1b861d343ad8aa9097615ec75e40758eae1b0c3a686b319ca37445098310807f295c4598af900ea00641f48af700fa2bec1b3803300ee011401f8c8d01722dc45794077803222cc57b807d0e9a2554553806716762bca03acafb11662be403b8835116601d403e836700660b4438a831f14b6349423d407780122db456d406799220294033824f026e2dd203ac0550336273a032cb9b0af625846488aa880ab0b7c0cd8a6305be066c587806506560b7c00c85e30bea0cec5a4874b0eae1aa43618345052a106c1958561199e0794073858f0d761c7403a807700aa0ba2032c2df0336178c2fa87570d861d2c35487530e5a0cac19d858d1692201c45b8ccf068a0824103807b0cc224741288c1305d2171c16580650a81026622c880c8127024c04c8e9305a20cd418f8d0b034e0a0a05cc73b1516018c39d8a8b0172011401b8d4281770114136826281732a4405c80bb035e02fc03e874d0e6e2a3c2be8958817f2a4405c801881771cec6488a8a80bf30c4102805e817320d447b40b385723b4a058c135042502be08f808080bf0c9c02f40ad85ae0c7a055c4a3001102a625185ba814f371c03e40a3911215f4436400380e2000a050c58700150056185813d002900a6007802900360f5406784fc80472efc3c0841b06560b043618235068a0d1c6ad80e703ca008a048c5791d79023643d85bb12d9021603e874d0e6e2e6c2ff8afa80fb17e402384950bea177c2f08dc3112e1c0465687ff15da156c2c9854d1aa9003600682b280f700345644079801a042a011c00d004501de0068ee280eb0034328406f801a02e2034c00d0c910136006864a8097003412d402d828239fa00ac4b30029007e584891d04a22742006c819001a1d3400f400d801a206400fcdc30bea17843fe400d801a1acc037801f106a029a00fc00d0d661c441218794801b0034048881900ee1d3c389869f04c600442e4801f010a09143d38d130f59007e03780750111003603b806f01221a7c03a800d003e20d42e4804b07be00b42db813901360f2c026818b0c0100b6389807900fa00b2025c69f0b921c4c03c807d169a10140258e7f005b01a412287ad005a1e0a034c07900fa20143c9802d89ce133a006c0750d3e01dc046806f001a00bc016845b1a9a0b9c1ee852106c20df41ff85490752190a006c69f00ee023404880a30582171c0378075015601ec03487dd021e0a0c0188531001a02a203dc06f00ea01e403e807b186a15dc087828280d301bc03a83d9106a02a400680310262043c05086870642030403440a981522062055c2c10b8e206403a824f17020034054c4e90f6d003640c806f0242148c16a8573049620442c2800c814701dc34f82dd023e093c3bc80918f9a01dc3ab86c30d3e2f64046c5d7057e19da042c07900fa1f8c055880480ef1acc037881900ea02a403b87df0e221eec04880850fe214541068e810f1600fc3ea408580ee02a43ef80850eae1b0c051407781520214389867500f201f403b807b0dba02b40468cdf0f1a027c76985af17910236037807501220f7c2b4808c815b01f403c87130dba1acc33a806f00ee1f843888cdf0f720ac43c340a390321f3405180cd09d1021604280ad015e1ea41208798815f02b412287a700fa01e438986dd0f5a1acc33a806f00ee1c4466f87a5035a1e0a042c67500f201dc04280af047e1e62057c07d00f21c4c36e881904c601bc28a8b87011a))) (q (ReplayFast.packedGroup 6 0x21c0028b0f1b861d3451a801905a21cdc02280990975001e4958005161e00cc6e1874d0e961d5c3598d290d86004c0038a63005e0112009c0051da60ab419b4007800a2c3c2ee8a35010e3722001c01300fa1d3434f80150006005c001801300fa1d3434f80af049e001a00bc86700760202001c015002601f43a686ff10ce000c004846f121d000e00a8011000e004c03e874b0e0e000c5a1800f0172247c005892506de243a00ac005041a2472009c019000e14547408028800f2474002c013009201f43a78005000e116400b40078092001c008801500fa1d3c0098bbb002f344c0054015802a11ec002401580fa1d3434f80ae8027004c0038a3c8027004c0038ab4802700542b080130042370a009c013006500560098dc30e961d3400380051562142401985dd00b5004e00980191b861d2c6948007000a005400b8b49156213bc6c28e63002205fc2df401797fe006200ac01506460aa47764015969213bc00d4013800e00140248e9306462d2400984710015004e4b28089002100160248045000e00145cd8243121a16e44824005800e15e40098015000e004400285790afe090c48082b111b9004e2bf802a800b0094003872700fa1d3c292800b000a344c2bc8013002e00ae1218904802f00cc00ac07d04860b0c03a88ec802700940088525001a021a003c4e900fa1d3437f8013017200ac00a800f000d0056012802b002a13a40168b6f013e005a016c2870049005e168896516de027404b831f114a00b414f83ff08f6005c201402d85a2098445284428057005400980b909d201f43a587070e9a1cc434f8723004a09f401580350c0e0d9412380310eb600e401e8e7f005a1724023811f078a0b742de82c5024a014c02b84930f7900f60228034807313a403e874d006a00ac34f8dbf023e39fc0224031806a13a403e874d0486181400a80250eb6013c274807d0e9a1a7c0188dbf023e00f201ac039006a0054012827d141a1fdc11e8a4f00f62bc201cc4e900fa19143a6403589d201f43a686ff002602e45b180150d3e149401c80351736002401e811f1b7e090c14e403d9cfe00aa01cc01504ad00d600a84e900fa1d3401a87370af228aa01ac4e900fa1d340488243002a24b2015c015002602e4274807d0e96002c4ef8035007200f401585270a0100f601c801513be090c00a803d191a244201ec243122500e6274807d006a090c012875b001600543a584e7007200ac012875b115900e600584e70a1221aa01ac243004a00543ad89df0072238c2bc80348073002c273885e806b029c2744031802600e200ac025006a00c43ad8014806300d41858013017200c4306803d0086012c02685b1096a142a026c0b9096a130a025c38b1a963862021c4b50436127c1378826806b009414385b3016e004c05c85250abe190c0214007801602f4003401380a200945a0809d00fe012c00184e900fa1d5c361874d0dfe1a7c12185e9016e254c0048013009a21840058bd917b600d2028c04b000613a403e874d0e9e090c151804f0af20114363404f92160bec435404d8bfe13a403e874d0096090c17d8866809731fc0124017934e14b41eb8016802b13a400a8b39000d00d613484611cf239cc5c280511c9635bc2e680d304660c12018c0250a4a05fc037402f857a3c240cc84ef097e0e5c005402b8bc20172010c2c3048601d200ec98d046e002c00e8d7512de0a846438973089a12442f5808b07f100760058cb11319004e17284eb0b850016005807d0e9e1354042862909c6090c47c40038026000c4188013000600844e4802f0056331c2f980050e99000e0158857002600740018031001500ae21f801300060d7415a8b01005600bc00e80351a06012c010804080970ce427d811d0b4233a201ac3ff0026000c1ae82b5160200ac27d86fd095e11d46a6801d07d6355c1a086910306006408e8cc2805f00bc1ae852e806300cc4eb8ae50ade2c6a017c003003a004c39a84fb00560ce4017402b80562cd2017c3090a96330a015c02105fd0076001801d005611041ae801308f606942e9845d005e2e04018809f00b214b403580ac80630d740ed8abd0a3214b2017c4410e6a026c62481d90346087a015c01d06ba000c0988139005616dc1ad80311682027c02c83dd09b60a0c54c402b82720d74009802f00562af403680ac8057073c056401d800613ec009835d003a2cd401586fd09360ad2015c30900e2086c626401d8026008400c8e830081001634f8744800709346778013000a003c00186031155001663f8e8f0a9e0074126801319de001400c8309023a0ce460689d70056050c6478aef04e625d2001c0190612000a009c43f00ca101c02a8e03002608940268cd70781004e0098065080e02741ff835d1e220154306804f0096146c01a8d5e809701847018d5707d60f040688429009601a423d8a61170101a6239830b0ad6150c5d8401380ca101c04b809d06ba0ffc78880551cfe11644d383d716ca00c42d2830b00260532032cb711255015637e843f07fe0f1425784750bae111c08f8d4d19de1cd40c484a500ca015404040658526090c6b6405580161a743538d650eae132c03e8b34809f175c6888952809b0ea46bd401388b235bc0098397119a06c2025c76102a2117423d4029803220d4011c04914c62c3c4e8832b0582) (q (ReplayFast.packedGroup 4 0x15d4004c5d31cce0f1436e8008801b00440038019004625940068007003a148c29085d300220064011807d0e9a1c4c4b282d1000a0c7c0cc81ab02e2004a00ec0070ae6004400c802305a200142c2801b064632cc17f896f004d006e03e87570d86001419d803f14e5006603180118022005e41a8006802300140c7801700223a4c191807d0eae1b0c0028287055a0d145314017800a010200ac00f000a31644ed40118022001400a89848023004400ac23f0005004600883ed000e145400785611d0202e45e3874d0e961c4c694870710960072009c00b008a0bfc26689710649003e05b8007800e004c00a800f04c6000c648801900fa2dc405c80370156005c11f808d1686006c437887f014221e200dc74d0d3e12f40044017814602a449d857d1409003e00a8013000e324400b8be51922006403e874d0dfe2dc400780b90016128c2a981290c11005e0038015002e019c0044017800e32445f28012802b08340034013800e08340038263003201f43a68013010a1cdc00782568027001c00c807d0e9a1a7c022824f00ce02ba003c007000a2c3a003c0051616001c009801905a2001445b8dc30e9a25545568adf001e002c6b681228027001400388b71b861d5c361874d0d661a7c01980b514c5001e003892b0026030c00c4013800e) (ReplayFast.packedGroup 3 0x1464880010486000a000c001161900160008b4a8007248c000c017000a2c3c0008033000a298c001874d00fa370400a400380be0042000c007000232840084001801a0004004800700220c1c00780030016175c2e885d504ca15cc2d0881a80170c6419f831f04ce155415581a7035604845bf881b104a0ee404140018012001c2b8800f000a0c1c00f8000801301f43a687130022001c009807d0e9a1c4c00382d100220c7c18c8199034e06ac191800b003616142b985750012159a009c96505a20ac4049831f00161c541448199034e0aec2ca8d0b0b8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23620 : (runProg 6 (evenMask 217) (s23620,get4 s23620 0) p23620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h48 h52 h64 h84 h85 h90 h98 h107 h120 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s23620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4621 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z5543,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7176 u85 85),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4959 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5656 u48 48) u112 112),Z1079,Z1079⟩,⟨Z2196,Z7613,Z2196,Z2196⟩,Z3475⟩,⟨⟨Z387,(R Z5144 u84 84),Z387,Z387⟩,⟨Z1391,(R Z5830 u124 124),Z1391,Z1391⟩,⟨(R (R Z2451 u112 112) u127 127),Z7822,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3712⟩,⟨⟨Z585,(R Z5290 u124 124),Z585,Z585⟩,⟨Z1788,(R Z6831 u98 98),Z1788,Z1788⟩,(R u62 Z2790 62),(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4744 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5568 u48 48) u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u71 Z2012 71),Z7283,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326⟩,⟨⟨Z294,(R Z5011 u127 127),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5719 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,(R (R Z7689 u28 28) u98 98),Z2252,Z2252⟩,Z3566⟩,⟨⟨(R u26 Z446 26),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5862 u124 124) u127 127),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨Z623,(R (R Z5424 u48 48) u112 112),Z623,Z623⟩,⟨Z1831,Z6864,Z1831,Z1831⟩,(R u128 (R u120 Z2909 120) 128),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4834 u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z877 18),(R Z5603 u96 96),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z2069,(R Z7427 u85 85),Z2069,Z2069⟩,Z3376⟩,⟨⟨(R u71 Z321 71),Z5043,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5749 u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2300,(R Z7737 u28 28),Z2300,Z2300⟩,Z3616⟩,⟨⟨(R Z492 u90 90),Z5229,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1605 u127 127),(R Z6740 u98 98),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2637 u52 52),Z3833⟩,⟨⟨Z663,Z5460,Z663,Z663⟩,⟨(R Z1867 u98 98),(R Z6936 u28 28),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 Z2943 57),Z4392⟩⟩,⟨⟨⟨Z141,(R (R Z4908 u84 84) u96 96),Z141,Z141⟩,⟨(R Z964 u84 84),(R (R Z5631 u96 96) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2128 121),(R (R Z7568 u28 28) u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R Z5109 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1352,Z1352⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7764 u28 28) u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3658⟩,⟨⟨Z551,Z5260,Z551,Z551⟩,⟨(R Z1706 u98 98),Z6787,(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2719,Z3875⟩,⟨⟨(R u7 Z710 7),(R (R Z5508 u124 124) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1914,(R Z7097 u28 28),Z1914,Z1914⟩,(R u57 Z3021 57),Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4650 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z770,(R (R (R Z5552 u48 48) u107 107) u112 112),Z770,Z770⟩,⟨(R u7 Z1981 7),Z7220,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z269,Z4975,Z269,Z269⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5680 u48 48) u112 112),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨Z2204,(R Z7628 u52 52),Z2204,Z2204⟩,Z3505⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5838 u48 48) u112 112),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u57 Z2512 57),(R Z7828 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3725⟩,⟨⟨Z589,(R (R Z5294 u48 48) u112 112),Z589,Z589⟩,⟨Z1814,(R (R Z6840 u28 28) u98 98),Z1814,Z1814⟩,Z2839,Z4081⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 (R u1 Z819 1) 18),(R Z5580 u127 127),(R u18 (R u1 Z819 1) 18),(R u18 (R u1 Z819 1) 18)⟩,⟨(R u71 Z2019 71),(R Z7297 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337⟩,⟨⟨(R u7 Z302 7),(R Z5019 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5726,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u48 48),Z7701,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3572⟩,⟨⟨(R u26 Z459 26),(R (R Z5185 u84 84) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1558,Z6075,Z1558,Z1558⟩,(R u18 Z2570 18),Z3784⟩,⟨⟨Z632,(R Z5429 u124 124),Z632,Z632⟩,⟨Z1849,(R Z6872 u52 52),Z1849,Z1849⟩,(R u128 (R u120 Z2913 120) 128),Z4215⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4861 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z887 18),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u57 Z2086 57),(R Z7446 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R Z5053 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R (R Z5761 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2313,(R (R Z7743 u28 28) u98 98),Z2313,Z2313⟩,Z3632⟩,⟨⟨Z518,(R Z5234 u127 127),Z518,Z518⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6747,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2656,Z3854⟩,⟨⟨(R Z677 u30 30),(R Z5475 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1874,(R (R Z6980 u52 52) u85 85),Z1874,Z1874⟩,(R u57 Z2947 57),(R Z4431 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4915 u84 84),Z164,Z164⟩,⟨(R u18 Z971 18),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2149,(R Z7590 u28 28),Z2149,Z2149⟩,Z3441⟩,⟨⟨(R u7 Z343 7),(R (R Z5117 u84 84) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),(R Z5803 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2365 62),(R Z7794 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3668⟩,⟨⟨Z561,(R Z5268 u107 107),Z561,Z561⟩,⟨Z1720,(R Z6808 u28 28),Z1720,Z1720⟩,Z2743,Z3879⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1922,(R Z7130 u28 28),Z1922,Z1922⟩,(R u57 Z3031 57),(R (R Z4561 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4655 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u48 48),(R (R Z5558 u107 107) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u7 Z1990 7),(R Z7250 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3233 u64 64)⟩,⟨⟨Z286,(R (R Z4982 u96 96) u107 107),Z286,Z286⟩,⟨(R u7 Z1132 7),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R (R (R Z7644 u28 28) u85 85) u98 98),Z2210,Z2210⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R (R Z5161 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R (R Z5843 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2524 57),Z7834,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3733⟩,⟨⟨Z593,(R Z5305 u124 124),Z593,Z593⟩,⟨Z1818,(R (R Z6846 u28 28) u52 52),Z1818,Z1818⟩,(R Z2850 u56 56),(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4775 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z828 1),(R Z5588 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2030,(R Z7332 u85 85),Z2030,Z2030⟩,Z3352⟩,⟨⟨(R u7 Z306 7),(R (R Z5028 u107 107) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1199,(R (R Z5734 u48 48) u112 112),Z1199,Z1199⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z7710 u52 52) u98 98),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3589⟩,⟨⟨Z473,Z5211,Z473,Z473⟩,⟨Z1571,Z6726,Z1571,Z1571⟩,(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),Z3803⟩,⟨⟨Z646,(R (R (R Z5436 u48 48) u96 96) u112 112),Z646,Z646⟩,⟨Z1853,Z6880,Z1853,Z1853⟩,(R u120 Z2923 120),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4883 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R (R Z5619 u96 96) u107 107),Z926,Z926⟩,⟨(R u57 Z2099 57),Z7457,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R (R Z5770 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2321,(R Z7749 u28 28),Z2321,Z2321⟩,Z3639⟩,⟨⟨(R Z541 u107 107),(R Z5242 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u1 Z1668 1),Z6759,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2663,Z3861⟩,⟨⟨Z689,(R (R Z5488 u48 48) u112 112),Z689,Z689⟩,⟨Z1894,(R Z7020 u52 52),Z1894,Z1894⟩,(R u121 Z2957 121),Z4473⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4928 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1030,(R (R Z5641 u96 96) u124 124),Z1030,Z1030⟩,⟨(R Z2161 u58 58),(R Z7594 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3447⟩,⟨⟨(R u71 Z363 71),(R (R Z5123 u84 84) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R (R Z5813 u107 107) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2412,(R (R Z7801 u52 52) u98 98),Z2412,Z2412⟩,Z3677⟩,⟨⟨Z575,(R Z5276 u127 127),Z575,Z575⟩,⟨Z1729,Z6813,Z1729,Z1729⟩,(R (R Z2766 u118 118) u125 125),Z3883⟩,⟨⟨(R u71 Z733 71),(R (R Z5520 u96 96) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,(R (R Z7150 u52 52) u98 98),Z1928,Z1928⟩,(R u121 Z3059 121),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u112 112),Z5562,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u7 Z1996 7),(R Z7267 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨Z290,(R (R Z4990 u96 96) u127 127),Z290,Z290⟩,⟨(R u7 Z1143 7),Z5711,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R Z7667 u85 85),Z2245,Z2245⟩,Z3547⟩,⟨⟨(R u65 Z430 65),(R (R Z5170 u84 84) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z5849 u48 48) u112 112) u127 127),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7849 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨Z599,(R (R Z5312 u124 124) u127 127),Z599,Z599⟩,⟨Z1823,(R Z6857 u98 98),Z1823,Z1823⟩,(R u120 Z2857 120),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4819 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 (R u18 Z866 18) 26),(R (R Z5599 u96 96) u107 107),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7378,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3359⟩,⟨⟨(R u7 Z317 7),(R (R Z5037 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R Z5742 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z7723,Z2295,Z2295⟩,Z3610⟩,⟨⟨Z484,(R Z5221 u127 127),Z484,Z484⟩,⟨(R (R Z1601 u96 96) u127 127),Z6733,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2630,Z3823⟩,⟨⟨Z652,(R Z5453 u127 127),Z652,Z652⟩,⟨Z1863,Z6894,Z1863,Z1863⟩,(R u57 Z2939 57),Z4379⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z5626 u96 96),Z940,Z940⟩,⟨(R u121 Z2115 121),(R (R Z7466 u52 52) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3417⟩,⟨⟨(R u7 Z335 7),(R (R Z5101 u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5785 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,(R Z7755 u28 28),Z2339,Z2339⟩,Z3645⟩,⟨⟨Z546,(R (R Z5251 u48 48) u112 112),Z546,Z546⟩,⟨(R u65 Z1700 65),Z6772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2695,Z3866⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5493 u48 48) u112 112) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1900,Z7052,Z1900,Z1900⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4498⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4932,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5648 u96 96) u124 124),Z1046,Z1046⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7605 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3469⟩,⟨⟨(R u71 Z367 71),(R Z5138 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,(R (R (R Z5821 u48 48) u112 112) u124 124),Z1386,Z1386⟩,⟨(R Z2426 u48 48),(R Z7814 u98 98),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3692⟩,⟨⟨Z579,(R (R Z5285 u48 48) u112 112),Z579,Z579⟩,⟨Z1767,(R Z6822 u85 85),Z1767,Z1767⟩,(R u62 Z2777 62),(R (R Z3947 u48 48) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5531 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1945,(R Z7156 u52 52),Z1945,Z1945⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4608 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4623 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R (R Z5544 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7192 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4968,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u18 Z1082 18),Z5659,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2198,Z7614,Z2198,Z2198⟩,Z3488⟩,⟨⟨(R u1 Z389 1),(R (R Z5146 u84 84) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5831 u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7823,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3713⟩,⟨⟨Z586,(R Z5291 u127 127),Z586,Z586⟩,⟨Z1791,Z6833,Z1791,Z1791⟩,(R u62 Z2792 62),Z4055⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R (R Z5570 u48 48) u112 112) u124 124),Z811,Z811⟩,⟨(R u71 Z2013 71),(R Z7288 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3327⟩,⟨⟨Z295,(R (R Z5014 u48 48) u112 112),Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5721 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R Z7690 u28 28),Z2256,Z2256⟩,Z3568⟩,⟨⟨(R u26 Z450 26),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1553,(R Z5865 u127 127),Z1553,Z1553⟩,(R u121 Z2551 121),Z3776⟩,⟨⟨Z628,Z5425,Z628,Z628⟩,⟨Z1833,Z6865,Z1833,Z1833⟩,(R u120 Z2910 120),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4842 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 (R u18 Z879 18) 26),(R Z5604 u96 96),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u120 Z2072 120),(R Z7436 u98 98),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3378⟩,⟨⟨(R u71 Z322 71),Z5047,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2302,(R Z7738 u28 28),Z2302,Z2302⟩,Z3619⟩,⟨⟨Z503,Z5230,Z503,Z503⟩,⟨Z1614,Z6741,Z1614,Z1614⟩,Z2643,Z3835⟩,⟨⟨Z665,(R Z5463 u127 127),Z665,Z665⟩,⟨(R Z1870 u98 98),Z6939,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u57 Z2944 57),(R (R Z4393 u48 48) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z4910 u84 84),Z161,Z161⟩,⟨(R Z966 u84 84),(R (R (R Z5632 u48 48) u96 96) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2136,(R Z7578 u28 28),Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R Z5111 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1355,Z1355⟩,⟨(R u62 Z2354 62),(R Z7765 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3661⟩,⟨⟨Z553,(R (R Z5261 u48 48) u112 112),Z553,Z553⟩,⟨Z1714,Z6788,Z1714,Z1714⟩,Z2722,Z3876⟩,⟨⟨(R u7 Z713 7),(R Z5509 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1919,Z7100,Z1919,Z1919⟩,(R u57 Z3022 57),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4651 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,(R Z5553 u107 107),Z772,Z772⟩,⟨(R u7 Z1984 7),Z7241,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3228⟩,⟨⟨Z270,(R Z4979 u96 96),Z270,Z270⟩,⟨(R (R (R (R Z1127 u82 82) u85 85) u94 94) u118 118),(R (R Z5687 u48 48) u112 112),(R (R (R (R Z1127 u82 82) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u82 82) u85 85) u94 94) u118 118)⟩,⟨Z2207,Z7629,Z2207,Z2207⟩,Z3517⟩,⟨⟨(R u1 Z402 1),(R Z5153 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5839 u48 48) u112 112),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2515 57),Z7829,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3726⟩,⟨⟨Z590,(R (R (R Z5296 u48 48) u112 112) u124 124),Z590,Z590⟩,⟨(R Z1815 u107 107),(R Z6841 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2840,Z4083⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4762 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5583 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z7300,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3339⟩,⟨⟨(R u7 Z303 7),(R Z5020 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),Z5728,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2266,(R Z7705 u98 98),Z2266,Z2266⟩,Z3574⟩,⟨⟨Z462,(R (R Z5188 u84 84) u124 124),Z462,Z462⟩,⟨Z1560,(R Z6411 u28 28),Z1560,Z1560⟩,(R u18 Z2579 18),Z3787⟩,⟨⟨Z635,(R Z5431 u96 96),Z635,Z635⟩,⟨Z1850,(R Z6876 u52 52),Z1850,Z1850⟩,(R u120 Z2914 120),Z4221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5612 u96 96),Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z7449 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R Z5059 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1251 57),Z5762,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2316,(R (R Z7744 u28 28) u98 98),Z2316,Z2316⟩,Z3633⟩,⟨⟨Z522,(R Z5239 u96 96),Z522,Z522⟩,⟨Z1659,(R Z6754 u28 28),Z1659,Z1659⟩,Z2660,Z3858⟩,⟨⟨Z679,(R (R Z5480 u107 107) u127 127),Z679,Z679⟩,⟨Z1879,Z6985,Z1879,Z1879⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4442 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z165,(R Z4917 u84 84),Z165,Z165⟩,⟨(R u18 Z973 18),(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2151,(R Z7591 u28 28),Z2151,Z2151⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R (R Z5806 u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),(R Z7798 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3670⟩,⟨⟨Z564,(R (R Z5270 u48 48) u112 112),Z564,Z564⟩,⟨Z1723,(R Z6810 u98 98),Z1723,Z1723⟩,Z2744,Z3880⟩,⟨⟨(R u7 Z720 7),(R Z5516 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1923,(R Z7133 u28 28),Z1923,Z1923⟩,(R u57 Z3032 57),(R (R Z4562 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4658 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z785,(R (R Z5559 u48 48) u112 112),Z785,Z785⟩,⟨(R u7 Z1992 7),(R Z7253 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3234 u64 64)⟩,⟨⟨Z287,(R (R (R Z4984 u48 48) u96 96) u112 112),Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R (R Z7648 u28 28) u85 85),Z2213,Z2213⟩,Z3525⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5845 u48 48) u112 112) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),Z7839,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z594,(R Z5306 u127 127),Z594,Z594⟩,⟨Z1819,(R Z6847 u28 28),Z1819,Z1819⟩,(R u120 Z2852 120),Z4099⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u48 48),(R (R Z7333 u28 28) u85 85),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3353⟩,⟨⟨(R u7 Z314 7),(R (R Z5029 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1203,Z1203⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z7713,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3591⟩,⟨⟨Z477,Z5214,Z477,Z477⟩,⟨Z1579,(R Z6729 u52 52),Z1579,Z1579⟩,(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),Z3805⟩,⟨⟨Z647,(R Z5438 u96 96),Z647,Z647⟩,⟨Z1854,(R Z6881 u52 52),Z1854,Z1854⟩,(R u128 (R u120 Z2924 120) 128),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4884 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R (R Z5621 u96 96) u107 107),Z928,Z928⟩,⟨(R u57 Z2100 57),(R Z7461 u98 98),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3412⟩,⟨⟨(R u71 Z332 71),(R Z5067 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5772 u48 48) u112 112) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R Z7750 u28 28),Z2332,Z2332⟩,Z3641⟩,⟨⟨(R Z543 u107 107),(R Z5243 u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u1 Z1672 1),Z6760,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2664,Z3862⟩,⟨⟨(R Z700 u110 110),(R (R Z5489 u48 48) u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1897,Z7033,Z1897,Z1897⟩,(R u121 Z2961 121),Z4474⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4929,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1032,(R (R Z5642 u96 96) u127 127),Z1032,Z1032⟩,⟨Z2166,(R (R Z7595 u28 28) u52 52),Z2166,Z2166⟩,Z3451⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R (R Z5817 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2413,(R Z7808 u98 98),Z2413,Z2413⟩,Z3689⟩,⟨⟨Z576,(R (R (R Z5278 u48 48) u107 107) u112 112),Z576,Z576⟩,⟨Z1734,(R Z6816 u52 52),Z1734,Z1734⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),Z3886⟩,⟨⟨(R u71 Z736 71),(R Z5523 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1929,Z7152,Z1929,Z1929⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5565 u127 127),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u7 Z1997 7),(R (R Z7270 u52 52) u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨Z291,(R (R Z4995 u48 48) u112 112),Z291,Z291⟩,⟨(R u7 Z1145 7),Z5713,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,(R Z7668 u85 85),Z2246,Z2246⟩,Z3550⟩,⟨⟨(R u65 Z431 65),(R (R Z5171 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7850,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩,⟨⟨Z609,Z5419,Z609,Z609⟩,⟨Z1825,(R Z6858 u98 98),Z1825,Z1825⟩,(R u120 Z2858 120),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4824 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 (R u18 Z869 18) 26),(R Z5600 u96 96),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7413 u28 28),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3372⟩,⟨⟨(R u71 Z318 71),(R (R Z5038 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),Z5743,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2296,Z7727,Z2296,Z2296⟩,Z3613⟩,⟨⟨(R Z487 u90 90),Z5225,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6735,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2632,Z3824⟩,⟨⟨Z653,Z5454,Z653,Z653⟩,⟨Z1864,(R Z6920 u85 85),Z1864,Z1864⟩,(R u57 Z2940 57),Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4900 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5627 u96 96),Z943,Z943⟩,⟨(R u121 Z2117 121),(R Z7472 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3420⟩,⟨⟨(R u7 Z336 7),(R (R Z5102 u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7759 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3647⟩,⟨⟨Z547,Z5254,Z547,Z547⟩,⟨(R u65 Z1701 65),(R Z6783 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 Z2698 120),Z3868⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5494,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1902,(R Z7058 u28 28),Z1902,Z1902⟩,Z3018,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4933,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R (R Z5649 u96 96) u127 127),Z1049,Z1049⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7607 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3470⟩,⟨⟨(R u71 Z368 71),(R (R Z5139 u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7818,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3696⟩,⟨⟨Z581,Z5286,Z581,Z581⟩,⟨Z1770,(R Z6823 u85 85),Z1770,Z1770⟩,(R u62 Z2780 62),(R Z4014 u107 107)⟩,⟨⟨(R u71 Z745 71),Z5534,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1949,Z7157,Z1949,Z1949⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4617 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4627,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5547,Z758,Z758⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7195,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u62 Z3182 62)⟩,⟨⟨Z247,Z4969,Z247,Z247⟩,⟨(R u18 Z1088 18),(R (R Z5665 u48 48) u112 112),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2200,(R Z7616 u52 52),Z2200,Z2200⟩,Z3498⟩,⟨⟨(R u1 Z392 1),(R (R Z5147 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5834 u127 127),Z1393,Z1393⟩,⟨Z2507,(R Z7825 u52 52),Z2507,Z2507⟩,Z3715⟩,⟨⟨Z587,(R (R Z5292 u48 48) u112 112),Z587,Z587⟩,⟨Z1794,Z6834,Z1794,Z1794⟩,Z2825,Z4067⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4755 u84 84) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 (R u1 Z814 1) 18),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u71 Z2016 71),(R Z7292 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3328⟩,⟨⟨Z296,Z5016,Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R Z5724 u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R Z7693 u28 28),Z2258,Z2258⟩,Z3569⟩,⟨⟨(R u26 Z452 26),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1554,(R (R Z5871 u124 124) u127 127),Z1554,Z1554⟩,Z2560,Z3778⟩,⟨⟨Z629,Z5426,Z629,Z629⟩,⟨Z1836,Z6866,Z1836,Z1836⟩,(R u120 Z2911 120),Z4199⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4852 u48 48) u112 112),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R Z5606 u96 96) u124 124),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R Z2078 u112 112),Z7437,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3380⟩,⟨⟨(R u71 Z324 71),(R Z5049 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5755 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2304,(R (R Z7739 u28 28) u52 52),Z2304,Z2304⟩,Z3620⟩,⟨⟨Z514,Z5231,Z514,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6743,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2645,Z3837⟩,⟨⟨(R Z675 u30 30),(R (R Z5466 u48 48) u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1871,(R Z6961 u28 28),Z1871,Z1871⟩,(R u57 Z2945 57),(R (R Z4395 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z4911 u84 84),Z162,Z162⟩,⟨(R Z967 u84 84),(R (R (R Z5633 u48 48) u96 96) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2141,(R Z7588 u28 28),Z2141,Z2141⟩,Z3428⟩,⟨⟨(R u7 Z341 7),(R (R Z5113 u84 84) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z1358,Z1358⟩,⟨(R u62 Z2356 62),Z7791,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3663⟩,⟨⟨Z557,(R Z5266 u124 124),Z557,Z557⟩,⟨Z1715,(R Z6791 u52 52),Z1715,Z1715⟩,Z2735,Z3877⟩,⟨⟨(R u7 Z714 7),(R Z5510 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1920,Z7106,Z1920,Z1920⟩,(R u57 Z3029 57),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4652 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z775,(R Z5555 u107 107),Z775,Z775⟩,⟨(R u7 Z1986 7),(R Z7248 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3231⟩,⟨⟨Z272,(R Z4980 u96 96),Z272,Z272⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5688 u48 48) u112 112),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2208,(R Z7636 u85 85),Z2208,Z2208⟩,Z3519⟩,⟨⟨(R u65 Z415 65),(R (R Z5156 u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R (R Z5841 u48 48) u112 112) u124 124),Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z7831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3727⟩,⟨⟨Z591,(R (R (R Z5297 u48 48) u112 112) u127 127),Z591,Z591⟩,⟨(R Z1816 u107 107),(R Z6843 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2842,Z4091⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4764 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R (R Z5586 u124 124) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2022 71),(R Z7320 u85 85),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3341⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5732 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z2268 u48 48),(R Z7707 u98 98),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3575⟩,⟨⟨Z467,(R (R Z5189 u84 84) u127 127),Z467,Z467⟩,⟨Z1562,(R Z6723 u98 98),Z1562,Z1562⟩,(R (R Z2581 u52 52) u58 58),Z3789⟩,⟨⟨Z641,(R Z5432 u96 96),Z641,Z641⟩,⟨Z1851,Z6878,Z1851,Z1851⟩,(R u128 (R u120 Z2921 120) 128),Z4223⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R (R Z4869 u48 48) u107 107) u112 112),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z919,(R (R Z5616 u96 96) u127 127),Z919,Z919⟩,⟨(R u57 Z2095 57),(R Z7450 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R Z5060 u84 84) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),(R (R Z5768 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2318,(R (R (R Z7746 u28 28) u52 52) u98 98),Z2318,Z2318⟩,Z3635⟩,⟨⟨Z531,(R (R (R Z5240 u48 48) u96 96) u112 112),Z531,Z531⟩,⟨(R u1 Z1663 1),(R Z6756 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2661,Z3859⟩,⟨⟨Z680,(R (R Z5481 u48 48) u112 112),Z680,Z680⟩,⟨Z1883,(R Z6997 u28 28),Z1883,Z1883⟩,(R u121 Z2955 121),(R (R (R Z4443 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4923,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z976,(R Z5638 u96 96),Z976,Z976⟩,⟨(R Z2157 u58 58),(R Z7592 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R (R Z5810 u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2368 62),(R Z7799 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3672⟩,⟨⟨Z573,Z5273,Z573,Z573⟩,⟨Z1724,Z6811,Z1724,Z1724⟩,Z2745,Z3881⟩,⟨⟨(R u7 Z722 7),(R Z5517 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z7145 u98 98),Z1924,Z1924⟩,(R u57 Z3033 57),(R (R Z4563 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4659 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,Z5560,Z795,Z795⟩,⟨(R u7 Z1993 7),(R (R Z7255 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317⟩,⟨⟨Z288,(R Z4985 u96 96),Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5704 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R (R (R Z7650 u28 28) u52 52) u85 85),Z2242,Z2242⟩,Z3545⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5846 u48 48) u112 112) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2538 121),(R Z7844 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨Z597,(R Z5308 u124 124),Z597,Z597⟩,⟨Z1820,Z6852,Z1820,Z1820⟩,(R u120 Z2854 120),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4782 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R Z5597 u96 96) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u56 56),(R Z7337 u85 85),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3355⟩,⟨⟨(R u7 Z315 7),Z5032,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5737 u48 48) u112 112) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z7714,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3593⟩,⟨⟨Z479,(R (R Z5215 u48 48) u112 112),Z479,Z479⟩,⟨Z1590,Z6730,Z1590,Z1590⟩,Z2613,Z3806⟩,⟨⟨Z649,(R (R Z5441 u96 96) u124 124),Z649,Z649⟩,⟨Z1861,(R Z6883 u52 52),Z1861,Z1861⟩,(R u120 (R Z2927 u118 118) 120),(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4885 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R (R (R Z5624 u96 96) u107 107) u127 127),Z932,Z932⟩,⟨(R u57 Z2102 57),(R Z7463 u98 98),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3413⟩,⟨⟨(R u71 Z333 71),(R (R Z5071 u84 84) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R (R Z7752 u28 28) u52 52),Z2334,Z2334⟩,Z3642⟩,⟨⟨(R Z544 u107 107),(R (R Z5245 u96 96) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1680,(R Z6762 u52 52),Z1680,Z1680⟩,Z2665,Z3863⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5490 u48 48) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1898,(R Z7043 u28 28),Z1898,Z1898⟩,(R u121 Z2962 121),Z4475⟩⟩,⟨⟨⟨Z194,(R (R Z4930 u48 48) u112 112),Z194,Z194⟩,⟨Z1038,(R (R Z5645 u96 96) u124 124),Z1038,Z1038⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7596 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3452⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R (R Z5818 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2418,(R (R Z7810 u52 52) u98 98),Z2418,Z2418⟩,Z3690⟩,⟨⟨Z577,(R (R Z5283 u107 107) u124 124),Z577,Z577⟩,⟨Z1737,Z6817,Z1737,Z1737⟩,(R (R (R Z2769 u85 85) u118 118) u125 125),Z3898⟩,⟨⟨(R u71 Z739 71),Z5524,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1931,Z7153,Z1931,Z1931⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4594 u48 48) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5566 u48 48) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u71 Z2007 71),Z7273,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323⟩,⟨⟨Z292,(R (R Z5005 u48 48) u112 112),Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5716 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R Z7682 u85 85),Z2250,Z2250⟩,Z3563⟩,⟨⟨Z436,(R (R (R Z5172 u48 48) u84 84) u112 112),Z436,Z436⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z5858 u124 124),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,(R u121 Z2547 121),Z3756⟩,⟨⟨Z620,Z5420,Z620,Z620⟩,⟨Z1827,(R (R Z6861 u52 52) u98 98),Z1827,Z1827⟩,Z2863,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4831 u48 48) u96 96) u112 112),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u26 (R u18 Z873 18) 26),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R u120 Z2059 120),(R Z7415 u98 98),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3373⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5040 u48 48) u112 112) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5746 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2297,(R Z7728 u52 52),Z2297,Z2297⟩,Z3614⟩,⟨⟨(R Z489 u90 90),Z5227,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6737,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2634 u52 52),Z3825⟩,⟨⟨Z654,(R Z5455 u107 107),Z654,Z654⟩,⟨(R Z1865 u98 98),(R Z6922 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u57 Z2941 57),(R Z4385 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z5628 u96 96),Z958,Z958⟩,⟨(R u121 Z2119 121),Z7479,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R Z5104 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5795 u107 107) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7761 u28 28) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3649⟩,⟨⟨Z548,(R Z5256 u124 124),Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z6785 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2704 120),Z3873⟩,⟨⟨Z705,(R Z5498 u127 127),Z705,Z705⟩,⟨Z1903,(R Z7072 u28 28),Z1903,Z1903⟩,(R u57 Z3019 57),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1076,Z1076⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7608 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3471⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,Z5824,Z1389,Z1389⟩,⟨(R (R Z2449 u107 107) u112 112),Z7820,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3703⟩,⟨⟨Z583,Z5287,Z583,Z583⟩,⟨Z1773,(R Z6824 u85 85),Z1773,Z1773⟩,(R u62 Z2781 62),(R (R Z4022 u48 48) u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R Z5535 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1954,(R Z7170 u52 52),Z1954,Z1954⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4619 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4649 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R Z5551 u107 107),Z761,Z761⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7217 u28 28),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u62 Z3191 62)⟩,⟨⟨Z268,(R (R Z4972 u48 48) u112 112),Z268,Z268⟩,⟨(R (R (R (R Z1124 u82 82) u85 85) u94 94) u118 118),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R (R (R Z1124 u82 82) u85 85) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u85 85) u94 94) u118 118)⟩,⟨Z2202,Z7623,Z2202,Z2202⟩,Z3503⟩,⟨⟨(R u1 Z396 1),(R (R Z5148 u84 84) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5837 u124 124) u127 127),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2509 57),Z7827,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z588,(R (R Z5293 u48 48) u112 112),Z588,Z588⟩,⟨(R Z1813 u107 107),(R Z6837 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2836,Z4079⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4758 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z817 1) 18),(R Z5576 u127 127),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u71 Z2018 71),(R Z7295 u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3333⟩,⟨⟨Z297,Z5017,Z297,Z297⟩,⟨(R u71 Z1165 71),(R (R Z5725 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2262,(R (R Z7695 u28 28) u52 52),Z2262,Z2262⟩,Z3570⟩,⟨⟨(R u26 Z456 26),(R (R Z5182 u84 84) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1557,Z6003,Z1557,Z1557⟩,(R u18 Z2567 18),Z3780⟩,⟨⟨Z631,Z5427,Z631,Z631⟩,⟨(R Z1842 u52 52),(R Z6867 u52 52),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u128 (R u120 Z2912 120) 128),Z4211⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4859 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 (R u18 Z884 18) 26),(R (R Z5608 u96 96) u107 107),(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨Z2083,(R Z7444 u28 28),Z2083,Z2083⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R Z5052 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5756 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R (R Z7741 u28 28) u98 98),Z2310,Z2310⟩,Z3627⟩,⟨⟨Z515,(R Z5233 u124 124),Z515,Z515⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6745,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2646,Z3839⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5474 u48 48) u107 107) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1873,(R Z6975 u85 85),Z1873,Z1873⟩,(R u57 Z2946 57),Z4399⟩⟩,⟨⟨⟨Z163,(R (R (R Z4914 u48 48) u84 84) u112 112),Z163,Z163⟩,⟨(R Z968 u84 84),(R (R (R Z5634 u48 48) u96 96) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2145,(R (R Z7589 u28 28) u98 98),Z2145,Z2145⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R (R Z5116 u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z1361,Z1361⟩,⟨(R u62 Z2358 62),Z7793,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3665⟩,⟨⟨Z559,(R Z5267 u127 127),Z559,Z559⟩,⟨Z1718,Z6807,Z1718,Z1718⟩,Z2740,Z3878⟩,⟨⟨(R u7 Z716 7),(R (R Z5512 u96 96) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1921,Z7121,Z1921,Z1921⟩,(R u57 Z3030 57),Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4654 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,(R (R Z5557 u107 107) u124 124),Z779,Z779⟩,⟨(R u7 Z1987 7),(R (R Z7249 u28 28) u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3232 u64 64)⟩,⟨⟨Z284,(R Z4981 u96 96),Z284,Z284⟩,⟨Z1129,(R (R Z5689 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2209,(R (R Z7643 u28 28) u85 85),Z2209,Z2209⟩,Z3521⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R (R Z5842 u48 48) u112 112) u127 127),Z1461,Z1461⟩,⟨(R u57 Z2522 57),(R Z7832 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3729⟩,⟨⟨Z592,(R Z5302 u127 127),Z592,Z592⟩,⟨(R Z1817 u107 107),(R Z6844 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2848 u56 56),(R (R Z4093 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4774,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z5587 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2023 71),(R Z7322 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351⟩,⟨⟨(R u7 Z305 7),(R Z5025 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R (R Z5733 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2283,(R Z7708 u98 98),Z2283,Z2283⟩,Z3579⟩,⟨⟨Z470,(R (R (R Z5192 u84 84) u124 124) u127 127),Z470,Z470⟩,⟨Z1566,Z6724,Z1566,Z1566⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3801⟩,⟨⟨Z644,(R (R Z5434 u96 96) u107 107),Z644,Z644⟩,⟨Z1852,(R Z6879 u52 52),Z1852,Z1852⟩,(R u128 (R u120 Z2922 120) 128),(R (R Z4225 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4876 u48 48) u112 112),Z88,Z88⟩,⟨Z924,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z924,Z924⟩,⟨(R u57 Z2097 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R Z5062 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),(R (R Z5769 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,(R (R Z7747 u28 28) u98 98),Z2320,Z2320⟩,Z3637⟩,⟨⟨Z540,(R Z5241 u96 96),Z540,Z540⟩,⟨(R u1 Z1666 1),Z6757,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2662,Z3860⟩,⟨⟨Z683,Z5482,Z683,Z683⟩,⟨Z1893,Z7017,Z1893,Z1893⟩,(R u121 Z2956 121),(R (R (R Z4444 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z189,(R Z4924 u96 96),Z189,Z189⟩,⟨(R u18 Z982 18),(R Z5639 u96 96),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z2159 u58 58),(R Z7593 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R (R Z5121 u84 84) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R (R Z5812 u107 107) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z7800 u98 98),Z2401,Z2401⟩,Z3675⟩,⟨⟨Z574,(R Z5275 u124 124),Z574,Z574⟩,⟨Z1726,Z6812,Z1726,Z1726⟩,Z2757,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5519 u96 96) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R Z7147 u98 98),Z1925,Z1925⟩,(R u57 Z3034 57),(R (R Z4564 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u96 96),Z5561,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1995 7),(R Z7265 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318⟩,⟨⟨Z289,(R Z4986 u96 96),Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5710 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z7656 u85 85),Z2244,Z2244⟩,Z3546⟩,⟨⟨(R u65 Z428 65),(R Z5168 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R (R (R Z5848 u48 48) u112 112) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z7845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨Z598,(R Z5309 u127 127),Z598,Z598⟩,⟨Z1822,(R Z6856 u98 98),Z1822,Z1822⟩,(R u120 Z2855 120),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4806 u48 48) u112 112),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z859 u82 82) u85 85),(R Z5598 u96 96),(R (R Z859 u82 82) u85 85),(R (R Z859 u82 82) u85 85)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z7370 u98 98),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3357⟩,⟨⟨(R u7 Z316 7),(R (R Z5036 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R Z5741 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7716 u52 52),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3608⟩,⟨⟨Z481,Z5218,Z481,Z481⟩,⟨Z1591,Z6731,Z1591,Z1591⟩,Z2626,Z3818⟩,⟨⟨Z651,(R (R Z5447 u48 48) u112 112),Z651,Z651⟩,⟨Z1862,(R Z6891 u28 28),Z1862,Z1862⟩,(R u57 Z2938 57),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R (R (R Z5625 u48 48) u96 96) u112 112),Z938,Z938⟩,⟨Z2105,(R Z7464 u98 98),Z2105,Z2105⟩,Z3415⟩,⟨⟨Z334,(R (R (R Z5095 u48 48) u84 84) u112 112),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5775,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z7753 u28 28),Z2336,Z2336⟩,Z3644⟩,⟨⟨(R Z545 u107 107),Z5247,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1698 65),(R Z6767 u85 85),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2693 120),Z3864⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5492 u48 48) u112 112) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1899,Z7046,Z1899,Z1899⟩,(R u121 Z2963 121),(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4931,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5646 u96 96) u127 127),Z1044,Z1044⟩,⟨(R (R Z2185 u110 110) u122 122),Z7601,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3458⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R (R Z5819 u48 48) u112 112),Z1379,Z1379⟩,⟨(R Z2423 u48 48),(R (R Z7813 u52 52) u98 98),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3691⟩,⟨⟨Z578,(R (R Z5284 u107 107) u127 127),Z578,Z578⟩,⟨Z1738,(R (R Z6821 u85 85) u98 98),Z1738,Z1738⟩,(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z3939 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5525 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,Z7155,Z1937,Z1937⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4605 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4691 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5567 u48 48) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u71 Z2010 71),(R Z7276 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3325⟩,⟨⟨Z293,Z5008,Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2251,(R Z7684 u85 85),Z2251,Z2251⟩,Z3564⟩,⟨⟨Z440,(R (R (R Z5173 u48 48) u84 84) u112 112),Z440,Z440⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R Z5859 u127 127),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,(R u121 Z2548 121),Z3757⟩,⟨⟨Z621,(R Z5422 u107 107),Z621,Z621⟩,⟨Z1829,Z6863,Z1829,Z1829⟩,(R Z2877 u127 127),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4832 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z5602 u96 96),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u120 Z2068 120),Z7416,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3375⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5748 u124 124),Z1235,Z1235⟩,⟨Z2299,Z7729,Z2299,Z2299⟩,Z3615⟩,⟨⟨(R Z491 u90 90),(R (R Z5228 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6738 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2635 u52 52),Z3830⟩,⟨⟨Z657,(R (R Z5457 u48 48) u112 112),Z657,Z657⟩,⟨(R Z1866 u98 98),Z6925,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u57 Z2942 57),Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R (R Z5630 u96 96) u124 124),Z961,Z961⟩,⟨(R u121 Z2126 121),Z7483,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7763 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z550,(R Z5259 u107 107),Z550,Z550⟩,⟨(R u65 Z1704 65),Z6786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2716 u84 84) u124 124),Z3874⟩,⟨⟨(R u7 Z707 7),(R Z5502 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1905,Z7075,Z1905,Z1905⟩,(R u57 Z3020 57),Z4515⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u18 Z1077 18),Z5653,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2194,(R (R Z7610 u52 52) u98 98),Z2194,Z2194⟩,Z3472⟩,⟨⟨(R u71 Z370 71),(R Z5142 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5827 u127 127),Z1390,Z1390⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7821 u52 52),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3708⟩,⟨⟨Z584,Z5288,Z584,Z584⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,(R u62 Z2789 62),(R Z4042 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5541 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z7171,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4620 u107 107) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23620 ok23620)
