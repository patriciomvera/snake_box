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
private def s31971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286634507) (lf 57349) (lf 57349)) (node (lf 88859811120685952419553286) (lf 109957874253864) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432139) (lf 9150593972437638709312) (lf 14027432139) (lf 14027432139)) (node (lf 8523817079) (lf 6493974566855176880140) (lf 8523817079) (lf 8523817079))) (node (node (lf 11610988677) (lf 7526974227183351070744) (lf 11610988677) (lf 11610988677)) (node (lf 26941189365801) (lf 8043681230626878980140) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120868889) (lf 8634058127770183745620) (lf 8120868889) (lf 8120868889)) (node (lf 3326221) (lf 7305658332095684329492) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 1143997876692353048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886466746) (lf 954875276826345524) (lf 12886466746) (lf 12886466746)) (node (lf 15504007331) (lf 882796794684669990) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 8781397861293667696666) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 981870487385358364) (lf 6375612447) (lf 6375612447)) (node (lf 15503794375) (lf 1117012562409111606) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 6494001586253917896712) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342687) (lf 882806693175001126) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 6711312395) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 119853479051304) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 8633995070778330677320) (lf 1712209) (lf 1712209)) (node (lf 16712122600) (lf 8781415867995595816972) (lf 16712122600) (lf 16712122600))) (node (node (lf 1712269) (lf 7379472332187444281368) (lf 1712269) (lf 1712269)) (node (lf 3691405331) (lf 8265123224305089069100) (lf 3691405331) (lf 3691405331)) (node (lf 14967070923) (lf 123159932829786) (lf 14967070923) (lf 14967070923)) (node (lf 3326231) (lf 7674728321559367811092) (lf 3326231) (lf 3326231))) (node (node (lf 1677893641) (lf 1116978477548240924) (lf 1677893641) (lf 1677893641)) (node (lf 106115624272032) (lf 1053962166686400564) (lf 106115624272032) (lf 106115624272032)) (node (lf 107598678076773038304034852) (lf 5903624711100845686792) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 6125057710773940551712) (lf 3440961) (lf 3440961))) (node (node (lf 10625756967207516225560) (lf 139648446742556) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120437257) (lf 16643981366) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 855785093397463048) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359083) (lf 1044936280431722544) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 10000375941) (lf 10000375941)) (node (lf 102266125508770) (lf 15704342568) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107586627) (lf 1117002666804543560) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388959) (lf 6493929535256949604372) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161191059) (lf 981868287690719256) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 139649520484396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745053) (lf 1117015860944076896) (lf 1745053) (lf 1745053)) (node (lf 3359011) (lf 828753600967917590) (lf 3359011) (lf 3359011))) (node (node (lf 1269787) (lf 1144000075715215388) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1144050653250650164) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 828744803935240200) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 855785095008075808) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 109955995041832) (lf 15235063971) (lf 15235063971)) (node (lf 128106595131529) (lf 8265123232001670463546) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361574202983892762670) (lf 5903624713299868942348) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473785) (lf 1071984267011932264) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605869319544422404) (lf 119853479051275) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 954857684640120876) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161600663) (lf 8486511192379956658252) (lf 14161600663) (lf 14161600663)) (node (lf 3326211) (lf 7305631310497920057364) (lf 3326211) (lf 3326211))) (node (node (lf 46732801122309) (lf 8486421091800106762264) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 1053944574500094004) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1144050653250650212) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 6125039693076896153626) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 864776897073512476) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 1144024264971190326) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 6493974564656153624584) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178841) (lf 7674611236765148987428) (lf 3178841) (lf 3178841))) (node (node (lf 88255274378863047984037892) (lf 442408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119860459299010) (lf 9372062984415078187066) (lf 119860459299010) (lf 119860459299010)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091)) (lf 3539327)))) (node (node (node (node (lf 548869) (lf 327691) (lf 548869) (lf 548869)) (node (lf 15436406946) (lf 981896874993221672) (lf 15436406946) (lf 15436406946)) (node (lf 13758931085) (lf 12885721152) (lf 13758931085) (lf 13758931085)) (node (lf 8523800631) (lf 7453205258689818394636) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552966797) (lf 8486204919017992585240) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681343016) (lf 109962706092076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120770585) (lf 123159530176596) (lf 8120770585) (lf 8120770585)) (node (lf 3260687) (lf 7674611227969055965204) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 136349643374616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17047216314) (lf 13690830900) (lf 17047216314) (lf 17047216314)) (node (lf 59930430972003) (lf 5682227753418909384712) (lf 59930430972003) (lf 59930430972003)) (node (lf 3473719) (lf 8781415875692177211418) (lf 3473719) (lf 3473719))) (node (node (lf 4228112407) (lf 8634085118581622439964) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 15033172022) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7453232278088559411208) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 999900283486847014) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 116553870131211) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 123152013983784) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076940) (lf 8486457146985404858440) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1007723) (lf 909828289194442764) (lf 1007723) (lf 1007723))) (node (node (lf 1450145) (lf 774702705502683160) (lf 1450145) (lf 1450145)) (node (lf 29140480991253) (lf 8486511174787770613804) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 8634112174264247173210) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 8191291198819703324692) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462613) (lf 7379472334386467536924) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 1053965465221333044) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 6493920521460625080328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 7231862355198526914592) (lf 3178821) (lf 3178821))) (node (node (lf 12953329817) (lf 918828887084204072) (lf 12953329817) (lf 12953329817)) (node (lf 7047094345) (lf 105565599039546) (lf 7047094345) (lf 7047094345)) (node (lf 7315742765) (lf 1044936277747367944) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 999903583229689918) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 1144019866924613643) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 17046683688) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 139651399532616) (lf 1728707) (lf 1728707)) (node (lf 140204243271902) (lf 6051225691885624573972) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013756563) (lf 1053925882802389016) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 112155286749236) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701915) (lf 128657893703776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 7674611229068567592982) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 981870486713974812) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150531) (lf 102261292744758) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 8781325793804024987656) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 1044936279357980704) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 426024) (lf 12013887651) (lf 12013887651)) (node (lf 1044945627757707400) (lf 9371927876426256826426) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17047609578) (lf 6493920523659648335884) (lf 17047609578) (lf 17047609578)) (node (lf 3375485) (lf 8191291221909447508030) (lf 3375485) (lf 3375485)))) (node (node (node (lf 109961364447364) (lf 15033171979) (lf 109961364447364) (lf 109961364447364)) (node (lf 95119165653132) (lf 11543167020) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577519767) (lf 13691027532) (lf 16577519767) (lf 16577519767)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 83418980840614172431630340) (lf 954846690597830680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104466155389082) (lf 918839882200645684) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510223393) (lf 136355146301546) (lf 6510223393) (lf 6510223393)) (node (lf 3457325) (lf 7453205266386399789082) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635348) (lf 9371810766343270563868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 918844288368394372) (lf 1035940071326974006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273269289) (lf 7453205256490795139080) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342681) (lf 8560081973902582349860) (lf 3342681) (lf 3342681))) (node (node (lf 11074289796) (lf 102261292744744) (lf 11074289796) (lf 11074289796)) (node (lf 128657491845314) (lf 8633995066380284166208) (lf 128657491845314) (lf 128657491845314)) (node (lf 2023651) (lf 8781325796003048243212) (lf 2023651) (lf 2023651)) (lf 1008889885857349639)))) (node (node (node (node (lf 286739) (lf 94564711235595) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 981901273039798312) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 128655746220096) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 7674584201973245181964) (lf 2040055) (lf 2040055))) (node (node (lf 647179) (lf 83566373699608) (lf 647179) (lf 647179)) (node (lf 12953460909) (lf 8633995055385167888428) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 1117009263874310228) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 8781442893991406600212) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 85765531172892) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 1008922871206674484) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 6272523563778688778248) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 855785094605422618) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749213) (lf 10469802012) (lf 35736342749213) (lf 35736342749213)) (node (lf 5436416071) (lf 128649974808630) (lf 5436416071) (lf 5436416071)) (node (lf 109412288167125515646877738) (lf 7231889363602151653384) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 8560145025396877279270) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 442379) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1117015860944044072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432137) (lf 981894676641169480) (lf 14027432137) (lf 14027432137)) (node (lf 958573) (lf 7674701295563557027852) (lf 958573) (lf 958573))) (node (node (lf 1204243) (lf 900803493190074392) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 1053936877919043628) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843419) (lf 9150639022727563657306) (lf 1843419) (lf 1843419)) (node (lf 3440925) (lf 7453178242589612261398) (lf 3440925) (lf 3440925))) (node (node (lf 101715631349909) (lf 85765531271196) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 128649974808628) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 7305577260705321746440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 828753601639006240) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 94564711235624) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 8486421110491804434490) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 936856486981271620) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 954875276826345483) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 954857684640104492) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933397) (lf 116561923440716) (lf 5704933397) (lf 5704933397)) (node (lf 1148553160883421374) (lf 828747003763834900) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29139004465171) (lf 864774698050256920) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 126450682740788) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026334) (lf 15435874404) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3408169) (lf 8781442895090918227990) (lf 3408169) (lf 3408169))) (node (node (lf 102814874558611) (lf 10469425180) (lf 102814874558611) (lf 102814874558611)) (node (lf 42336097181701) (lf 105559827677238) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076870068535266394310) (lf 6272586614173472079880) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 8191237162221244547104) (lf 3244369) (lf 3244369))) (node (node (lf 29140078338083) (lf 105557411676200) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 1053944574500438074) (lf 50033081294923) (lf 50033081294923)) (node (lf 958547) (lf 7305577262904345001996) (lf 958547) (lf 958547)) (node (lf 3473789) (lf 8191291225207982391364) (lf 3473789) (lf 3473789)))) (node (node (node (lf 614411) (lf 15435874311) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8043618180232095678508) (lf 4228259887) (lf 4228259887)) (node (lf 135254024700054) (lf 9371981929517390020684) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681))) (node (node (lf 117108525703317) (lf 981868288362102808) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823350956091) (lf 12885426228) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101206689) (lf 666609718516678668) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 7231862351899992031258) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 918820092602056732) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 981901273039798326) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 6493992579054663139336) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473755) (lf 7305793448880598712356) (lf 3473755) (lf 3473755))) (node (node (lf 30239321546787) (lf 900825483422728232) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 8634031095177303195712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763)) (lf 85765396856843)))) (node (node (node (node (lf 1204357) (lf 105557411659787) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1053958868151468072) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 9372062987713613070400) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 6494019602851450667020) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105864873558022) (lf 1008889885857480728) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3959857203) (lf 954857685714108460) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002650) (lf 9371999948313946046548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211543) (lf 1044936278552674324) (lf 3211543) (lf 3211543))) (node (node (lf 2214797335) (lf 1008892084880736284) (lf 2214797335) (lf 2214797335)) (node (lf 106115691389089) (lf 14227767348) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280644) (lf 7674476113383164837896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 8191237158922709663770) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293657) (lf 9371981903129110954012) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899528713) (lf 15435874358) (lf 4899528713) (lf 4899528713)) (node (lf 129207851638955) (lf 7305703361494888349704) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424615) (lf 8781695105466144456742) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 102261292744715) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 819240) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 5903633724897170210836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 83569595023384) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 126455380754476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843413) (lf 9372063002007264231514) (lf 1843413) (lf 1843413)) (node (lf 3211553) (lf 6125057705276382412822) (lf 3211553) (lf 3211553))) (node (node (lf 720660063086346376) (lf 954848888547082268) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624729795) (lf 15435874356) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 6051207670890045292552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 8191102054232423186464) (lf 3293511) (lf 3293511))) (node (node (lf 87650737709102135901454371) (lf 1144008871808172072) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912455614601) (lf 8265096210403906191418) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538450182190) (lf 7674755336560062316552) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3375481) (lf 936859785516154954) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926082057) (lf 1144026463994478603) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 1116987273641361452) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295802005) (lf 8634058123372137234508) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 6051252713483388846100) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 8633977029991542095896) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 864793387331960884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321435) (lf 1117021358502264932) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 7453367393773962166294) (lf 3162411) (lf 3162411))) (node (node (lf 119857237680274) (lf 837755299309240348) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042021381) (lf 1008916274136809526) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266164902) (lf 8191047997842755108872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391829) (lf 828753601907441700) (lf 3391829) (lf 3391829))) (node (node (lf 55528894308389) (lf 123151745204264) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 126456320278586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 8559955859918876213260) (lf 974899) (lf 974899)) (lf 3383707))) (node (node (node (lf 9887652997285959254020) (lf 17046683659) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449468971) (lf 864785693166534700) (lf 7449468971) (lf 7449468971)) (node (lf 8120967253) (lf 139651667968076) (lf 8120967253) (lf 8120967253)) (node (lf 3195149) (lf 6494001592850987663380) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 9150593950447406153752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 954873077803057204) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 792723702625468452) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 828753601236353050) (lf 3391797) (lf 3391797))) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736542807803314182) (lf 14227767350) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093896) (lf 7305649318299359805448) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211615) (lf 828759099599880230) (lf 3211615) (lf 3211615))) (node (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531386380) (lf 119859653066816) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958565) (lf 7674539165976971395084) (lf 958565) (lf 958565)) (lf 981870486713761803))))) (node (node (node (node (node (lf 90117) (lf 116553870016523) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1035937872303685672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980293) (lf 9371954901322555981888) (lf 13758980293) (lf 13758980293)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 11611119757) (lf 7822122132363240767512) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622125) (lf 8265042159511796252716) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967241) (lf 119860995244116) (lf 8120967241) (lf 8120967241)) (node (lf 3162383) (lf 7674593213570546450452) (lf 3162383) (lf 3162383))) (node (node (lf 10256524826167014998022) (lf 8634112137980363456536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139650863194298) (lf 1008918473160097844) (lf 139650863194298) (lf 139650863194298)) (node (lf 15772442819) (lf 127555697860712) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 6494019610548032061466) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 123152013983798) (lf 15503777987) (lf 15503777987)) (node (lf 16644907208) (lf 828753600028393480) (lf 16644907208) (lf 16644907208)) (node (lf 3408225) (lf 891813892429758502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 425995) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929636) (lf 1053962166686400552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 53331750395977) (lf 112163608428616) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712122552) (lf 7674638245168773726220) (lf 16712122552) (lf 16712122552))) (node (node (lf 1319049) (lf 7527046284777389129752) (lf 1319049) (lf 1319049)) (node (lf 12550824099) (lf 8634058105779951190060) (lf 12550824099) (lf 12550824099)) (node (lf 14967070875) (lf 1053962166686482522) (lf 14967070875) (lf 14967070875)) (node (lf 3162395) (lf 7674737328758622568468) (lf 3162395) (lf 3162395))) (node (node (lf 2214797321) (lf 1144000075715117084) (lf 2214797321) (lf 2214797321)) (node (lf 106115624206496) (lf 14630469684) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 6493992592248802672672) (lf 3506497) (lf 3506497))) (node (node (lf 10805813401) (lf 94561624227880) (lf 10805813401) (lf 10805813401)) (node (lf 7047028805) (lf 17046683702) (lf 7047028805) (lf 7047028805)) (node (lf 1071985919098699946) (lf 882806691161735176) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441003) (lf 7305793455477668479024) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 981890277923356683) (lf 11074117765) (lf 11074117765)) (node (lf 128654404575394) (lf 1117021358502264872) (lf 128654404575394) (lf 128654404575394)) (node (lf 6107586579) (lf 126457259802696) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388927) (lf 828744804740546580) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403111059) (lf 1008889885857595416) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 102258474139700) (lf 136902151184537) (lf 136902151184537)) (node (lf 1679517) (lf 1144037459110953056) (lf 1679517) (lf 1679517)) (node (lf 3195173) (lf 7674593214670058078230) (lf 3195173) (lf 3195173))) (node (node (lf 32437673631771) (lf 837755296490635292) (lf 32437673631771) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 918836583665713206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 7010438362724686807048) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 882806692772347936) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 981886980059775034) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485287) (lf 6051198665889813790732) (lf 140203773485287) (lf 140203773485287)) (node (lf 3539321) (lf 7674728344649111994430) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205152083657170950) (lf 14630469643) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 96768634470564) (lf 981879282806997036) (lf 96768634470564) (lf 96768634470564)) (node (lf 16577716423) (lf 123158993305676) (lf 16577716423) (lf 16577716423)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 112160387203096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 12482723892) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338129) (lf 128658296356966) (lf 6510338129) (lf 6510338129)) (node (lf 3326251) (lf 828750302701420570) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 954875276826345526) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498665) (lf 828750301493461000) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211609) (lf 828759099465662500) (lf 3211609) (lf 3211609))) (node (node (lf 94569074278532) (lf 136347495350312) (lf 94569074278532) (lf 94569074278532)) (node (lf 128656552321218) (lf 7822320312737077985344) (lf 128656552321218) (lf 128656552321218)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059)) (lf 864774695634010119)))) (node (node (node (node (lf 155659) (lf 94561490010123) (lf 155659) (lf 155659)) (node (lf 1884327) (lf 112156897542184) (lf 1884327) (lf 1884327)) (node (lf 936861435992506508) (lf 1116998268758032448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828892453707908) (lf 85772107743256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369121227842879528) (lf 7822338316140471222316) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1549291054011318296) (lf 1035944469373681748) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3293455) (lf 8781415872393642328084) (lf 3293455) (lf 3293455))) (node (node (lf 10268893331) (lf 139648178307096) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 1117004865827602484) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 5903588682303826657288) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522871) (lf 7453277323980437848090) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 4899528773) (lf 1117015860944044086) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261609034) (lf 7674593206973476683784) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 1044936279760633894) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 119852807667723) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 1035951066443415592) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513262256791076936) (lf 8634031099575349706824) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007707) (lf 936849886958714892) (lf 1007707) (lf 1007707))) (node (node (lf 1712289) (lf 8633850929201975492632) (lf 1712289) (lf 1712289)) (node (lf 1387172460461703204) (lf 8634085127377715462188) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 126458467762266) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 8781587009179482718228) (lf 3326235) (lf 3326235))) (node (node (lf 101715631349911) (lf 774704904525938716) (lf 101715631349911) (lf 101715631349911)) (node (lf 4765294659) (lf 15033172020) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 828743704423596040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 7453223284083444187168) (lf 3195205) (lf 3195205))) (node (node (lf 15100813465) (lf 954857684640038952) (lf 15100813465) (lf 15100813465)) (node (lf 5436416009) (lf 9150449853951027707962) (lf 5436416009) (lf 5436416009)) (node (lf 7315693645) (lf 7674701293364533772296) (lf 7315693645) (lf 7315693645)) (node (lf 3309935) (lf 1071961177267748926) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 918844280247222279) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 94561624293420) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 8265096220299510841420) (lf 1728659) (lf 1728659)) (node (lf 140204243271870) (lf 6125012668180596998164) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14161240211) (lf 10200989720) (lf 14161240211) (lf 14161240211)) (node (lf 16644513944) (lf 116553870131252) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701903) (lf 9150639026026098540640) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 7231916392896497319958) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 85768618295324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021443) (lf 12482723894) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 5903651732698609958920) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 7674701306558673305632) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 136347495333928) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 1008908577824047162) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17047609574) (lf 828743704692031500) (lf 17047609574) (lf 17047609574)) (node (lf 3391869) (lf 8560226103384309628990) (lf 3391869) (lf 3391869)))) (node (node (node (lf 106507) (lf 1144037459110920203) (lf 106507) (lf 106507)) (node (lf 96768634421388) (lf 1116987273641377836) (lf 96768634421388) (lf 96768634421388)) (node (lf 135254830104774) (lf 1117004865827799116) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657363) (lf 8486457120597125791768) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816283967642) (lf 954868679756480564) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457250336) (lf 139653681234026) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506477) (lf 7674566195271317061658) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635340) (lf 109961632350236) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 954873085387358340) (lf 1053954470104891446) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 7674566185375712411656) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 909828290805055524) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 1053944574500093992) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635)) (lf 1053925882802143243)))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 1008922871206674472) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 9150639008433912496192) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 828753600296828940) (lf 17114783975) (lf 17114783975))) (node (node (lf 385055) (lf 864774695634141208) (lf 385055) (lf 385055)) (node (lf 12886352044) (lf 112161729380396) (lf 12886352044) (lf 12886352044)) (node (lf 52232909840411) (lf 1144030862041186388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 855785094202769428) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 864776894657396764) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 116554944118836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930430971941) (lf 6493884492663606050824) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506491) (lf 936849887898239002) (lf 3506491) (lf 3506491))) (node (node (lf 35736342732825) (lf 1116978477548732444) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874311) (lf 819254) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 7674611221371986198536) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539301) (lf 7305793449980110340134) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 139646432886795) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1144037459110920232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206733) (lf 8634058121173113978952) (lf 15101206733) (lf 15101206733)) (node (lf 208915397509228) (lf 8191237151226128269324) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1543675923) (lf 918817891967991832) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 11543543852) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794261) (lf 9371999951612480929882) (lf 1794261) (lf 1794261)) (node (lf 3490077) (lf 7674539171474529533974) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 837755296490618908) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 819252) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118569510) (lf 7674512142180183867400) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211591) (lf 7231871362397781671968) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 1053936877918584872) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 112162668904506) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324327) (lf 8560172030501967134728) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 1044942878038360132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 981896874993221643) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 981879282806980652) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734814781461) (lf 9150539935839179931724) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122323) (lf 9150449835259330035736) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 442420) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 1117019159478976612) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424553) (lf 936849887629803542) (lf 3424553) (lf 3424553))) (node (node (lf 120409073885339) (lf 1116978477548355612) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 12885426230) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 6493947543058389352456) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260753) (lf 7674737335355692335136) (lf 3260753) (lf 3260753))) (node (node (lf 55528894275619) (lf 109955995058216) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 12483067962) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 8560226106682844512324) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8633913990591875072044) (lf 7449485359) (lf 7449485359)) (node (lf 135254830006422) (lf 128656551526476) (lf 135254830006422) (lf 135254830006422)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235077) (lf 9150566928849641881624) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211759) (lf 1116998268757737524) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709957996704) (lf 666609718919331852) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 7453223280784909303834) (lf 3309873) (lf 3309873))) (node (node (lf 10805813403) (lf 8486421093999130017820) (lf 10805813403) (lf 10805813403)) (node (lf 56629748359235) (lf 116554944118838) (lf 56629748359235) (lf 56629748359235)) (node (lf 13282128667113555558440) (lf 828752500516749320) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490139) (lf 7674737337554715590692) (lf 3490139) (lf 3490139))) (node (node (lf 56627600613411) (lf 1008911876090232872) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7231817308207136849932) (lf 1728691) (lf 1728691)) (lf 85765531074571)))) (node (node (node (node (lf 1335429) (lf 112155286732811) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 14227767336) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 7822338331533634011208) (lf 6375989319) (lf 6375989319)) (node (lf 8121147497) (lf 828755799320117260) (lf 8121147497) (lf 8121147497))) (node (node (lf 1155209) (lf 83569594925080) (lf 1155209) (lf 1155209)) (node (lf 3557187603) (lf 8486457131592242069548) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844702937114) (lf 136353669906516) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227927) (lf 7674701299961603538964) (lf 3227927) (lf 3227927))) (node (node (lf 1677910025) (lf 85768618180636) (lf 1677910025) (lf 1677910025)) (node (lf 106115691323553) (lf 1117009263874179124) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 8781280757807751200776) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 8560172040397571784730) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796184) (lf 128653330300956) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 57729259986953) (lf 1144040757645852726) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 7674638242969750470664) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457383) (lf 828759099868315690) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 12482723851) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 136347495727144) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 1035937872303915080) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 6051207677487115059220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 1053925882802372632) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 128654404042796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843405) (lf 1035951066443448416) (lf 1843405) (lf 1843405)) (node (lf 3244321) (lf 6272631657866327261206) (lf 3244321) (lf 3244321))) (node (node (lf 828750302635278484) (lf 85768618278940) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161600707) (lf 15704342580) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 6124994647185017716744) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 7231916398394055458848) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 3624304680) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 954865382295502906) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 8560226073697495678984) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 1044946176573243466) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740061028098481635332) (lf 116554944118791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532857727317475340) (lf 1144008871808237612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112082825364) (lf 119860458373196) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465157) (lf 109961363914776) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104749883086422042) (lf 918836583665713204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 1144042956669141092) (lf 17114603743) (lf 17114603743)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179))) (node (node (lf 119859250954395) (lf 8486340029205837201436) (lf 119859250954395) (lf 119859250954395)) (node (lf 97926090784102505085681668) (lf 109957874253878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 8781343808202534502408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 7305658340891777351716) (lf 3424597) (lf 3424597))) (node (node (lf 55528088969221) (lf 6711328808) (lf 55528088969221) (lf 55528088969221)) (node (lf 99740291233317385788735498) (lf 9150639005135377612858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 8781316788803793485836) (lf 1007715) (lf 1007715)) (lf 3408255))) (node (node (node (lf 9887797112474035109892) (lf 702645107438092312) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4228243495) (lf 8633941012189639344172) (lf 4228243495) (lf 4228243495)) (node (lf 6510256153) (lf 9372062994310682837068) (lf 6510256153) (lf 6510256153)) (node (lf 3244301) (lf 828753600833699860) (lf 3244301) (lf 3244301))) (node (node (lf 954848893111279748) (lf 1035911484024848408) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 96111964126363120197550110) (lf 109957874253876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 101166076616740) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7231871359099246788634) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 954848889621086236) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 119853479051318) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644907238) (lf 7453223270889304653832) (lf 16644907238) (lf 16644907238)) (node (lf 3244383) (lf 7305703377987562766374) (lf 3244383) (lf 3244383))) (node (node (lf 56628540203047) (lf 1116998268757737512) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124496039062568972) (lf 9150566950839874437184) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 8781343810401557757964) (lf 958549) (lf 958549)) (lf 10469212171))))) (node (node (node (node (node (lf 155653) (lf 6711214091) (lf 155653) (lf 155653)) (node (lf 1368226) (lf 13422362664) (lf 1368226) (lf 1368226)) (node (lf 112713566560397) (lf 1035933474257403968) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 7231844329804901122060) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758734477) (lf 8264843990133075312664) (lf 13758734477) (lf 13758734477)) (node (lf 35737416622121) (lf 900814490185564204) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510157849) (lf 1008922871475208276) (lf 6510157849) (lf 6510157849)) (node (lf 3211535) (lf 8781397857995132813332) (lf 3211535) (lf 3211535))) (node (node (lf 10256632912558071889926) (lf 126454038577176) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 139650863194298) (lf 112156897542196) (lf 139650863194298) (lf 139650863194298)) (node (lf 15772442787) (lf 5460866824533992112136) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 7453250302382673575962) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 9150566931048665137180) (lf 4228112411) (lf 4228112411)) (node (lf 126457260597442) (lf 1035951066443415606) (lf 126457260597442) (lf 126457260597442)) (node (lf 1925227) (lf 7231871349203642138632) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106663500726404) (lf 139646432870411) (lf 106663500726404) (lf 106663500726404)) (node (lf 10920940888539839889416) (lf 14630469672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12396644407632502292552) (lf 8043735289215570313288) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905708339384) (lf 855785093665898508) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1450121) (lf 7822194189957278826520) (lf 1450121) (lf 1450121)) (node (lf 12550824083) (lf 119858310889516) (lf 12550824083) (lf 12550824083)) (node (lf 14698504347) (lf 14630551642) (lf 14698504347) (lf 14698504347)) (node (lf 3195163) (lf 7674755343157132083220) (lf 3195163) (lf 3195163))) (node (node (lf 88520954929301) (lf 774704901304713244) (lf 88520954929301) (lf 88520954929301)) (node (lf 869299194036617376) (lf 1117012562409111604) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616135) (lf 6124985639985762959368) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 828752502127362080) (lf 3522881) (lf 3522881))) (node (node (lf 106113677893785) (lf 837764092583575592) (lf 106113677893785) (lf 106113677893785)) (node (lf 4899512329) (lf 1144050653250650166) (lf 4899512329) (lf 4899512329)) (node (lf 7315742821) (lf 891813890416492552) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 891817192172601406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 1008911876090232839) (lf 13221601413) (lf 13221601413)) (node (lf 128655344107691) (lf 1144042956669141032) (lf 128655344107691) (lf 128655344107691)) (node (lf 1745107) (lf 128656283091016) (lf 1745107) (lf 1745107)) (node (lf 140204310257855) (lf 7010438369321756573716) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013723795) (lf 83569595039768) (lf 12013723795) (lf 12013723795)) (node (lf 12886417560) (lf 105557411676212) (lf 12886417560) (lf 12886417560)) (node (lf 1008926177527169180) (lf 126458870415456) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3162407) (lf 6494019608349008805910) (lf 3162407) (lf 3162407))) (node (node (lf 50029859676187) (lf 864776894657511452) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 954865381221548086) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 7453160220494521352200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 891813892027105312) (lf 3375437) (lf 3375437))) (node (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747652) (lf 8634058113476532584506) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139654017663206) (lf 6124985642184786214924) (lf 139654017663206) (lf 139654017663206)) (node (lf 3187075) (lf 7674737351848366751806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10268778629) (lf 1144034160575987723) (lf 10268778629) (lf 10268778629)) (node (lf 792728653582860428) (lf 1008900880973873196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966907031) (lf 9150593979034708475980) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 8191075026037589147668) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 9150503878454858579992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155454634) (lf 1116994970222805044) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338081) (lf 136354877866086) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 7231844337501482516506) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284611965122) (lf 1008918473160097846) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500755017) (lf 7231844327605877866504) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227993) (lf 7305703376888051138596) (lf 3227993) (lf 3227993))) (node (node (lf 11544076450) (lf 139646432886824) (lf 11544076450) (lf 11544076450)) (node (lf 128657491853515) (lf 109964048269376) (lf 128657491853515) (lf 128657491853515)) (node (lf 679987) (lf 7453160222693544607756) (lf 679987) (lf 679987)) (lf 918817891967762443)))) (node (node (node (node (lf 286731) (lf 94561624227851) (lf 286731) (lf 286731)) (node (lf 15436406946) (lf 13690830888) (lf 15436406946) (lf 15436406946)) (node (lf 5436465227) (lf 1144019866924908608) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 7231862344203410636812) (lf 17114800375) (lf 17114800375))) (node (node (lf 253963) (lf 9150287705672744402968) (lf 253963) (lf 253963)) (node (lf 1369129474381430828) (lf 8265060173910305767468) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1549304248150851608) (lf 1053958868151599188) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3326223) (lf 7231916391796985692180) (lf 3326223) (lf 3326223))) (node (node (lf 10201784466) (lf 774704900767809564) (lf 10201784466) (lf 10201784466)) (node (lf 35738356162593) (lf 1144026463994478644) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520133) (lf 6051162634893771505672) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 7674638252865355120666) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 1035913683048103964) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 1144037459110920246) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 8560036922513145774088) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 1071957877524906022) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 123151745204235) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 1053965465221333032) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791060552) (lf 116561655005256) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1007675) (lf 1044936278015803404) (lf 1007675) (lf 1007675))) (node (node (lf 1712305) (lf 94568200896536) (lf 1712305) (lf 1712305)) (node (lf 1387172460461703188) (lf 123156845821996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 9371981937213971415130) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 6272586621870053474326) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 8633850931400998748188) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033730115) (lf 1117015860944044084) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 7010429355525432049672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 7674584212968361459744) (lf 3227973) (lf 3227973))) (node (node (lf 15101075617) (lf 981879282806915112) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 109963645616186) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 7305793433487435923464) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 891820490707484740) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7231862348606289805445) (lf 1008916274136809479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 864785690750517292) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 954875277900152908) (lf 14698569875) (lf 14698569875)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 123151745204276) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701855) (lf 136354475212896) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 7305703369191469744150) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 1035913683047727132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1116994970222805046) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 6051225685288554807304) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 8191210140623480274976) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 139646432870440) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 123157785346106) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017663206) (lf 7010429357724455305228) (lf 139654017663206) (lf 139654017663206)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 819207) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1144008871808253996) (lf 3288719403) (lf 3288719403)) (node (lf 122059885166742) (lf 1144026463994675276) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211529) (lf 7010501419716539875348) (lf 3211529) (lf 3211529))) (node (node (lf 117108257235091) (lf 8634031073187070640152) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 9372063010803357253738) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 6125057707475405668378) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 7822338307344378200092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954875284410613892) (lf 13690830902) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 6125057697579801018376) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 1044936279626416164) (lf 3391835) (lf 3391835))) (node (node (lf 11544076420) (lf 12482723880) (lf 11544076420) (lf 11544076420)) (node (lf 44535388921925) (lf 9150503900445091135552) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603)) (lf 1143997876691730443)))) (node (node (node (node (lf 548899) (lf 3624304651) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 116554944118824) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 136352327729216) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 7453232280287582666764) (lf 2089207) (lf 2089207))) (node (node (lf 647199) (lf 900803493189976088) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 126458065109076) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 909828289731313684) (lf 3277077) (lf 3277077))) (node (node (lf 1677910037) (lf 954848888546983964) (lf 1677910037) (lf 1677910037)) (node (lf 175926222913568) (lf 1035944469373550644) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 7231754255613330292744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 1044936278955327514) (lf 3522875) (lf 3522875))) (node (node (lf 53328528777241) (lf 1144000075715608604) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 136347495727158) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 828759097586614280) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359079) (lf 7674728331454972461094) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630618117) (lf 954865381221548043) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 126450683117608) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206729) (lf 119860189937736) (lf 15101206729) (lf 15101206729)) (node (lf 2089087) (lf 8191264172823892541452) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 954846689523826712) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1116987273641754668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794253) (lf 136354072559706) (lf 1794253) (lf 1794253)) (node (lf 3522845) (lf 6125039690877872898070) (lf 3522845) (lf 3522845))) (node (node (lf 101715631349897) (lf 864776894657495068) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161584323) (lf 136347495727156) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 5682272789415183171592) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227975) (lf 7453232291282698944544) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 11543085096) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 9150503897146556252218) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 7674737322161552801800) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 936857586492899398) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 1008918473160097803) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 1008900880973856812) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704818709) (lf 8265123241897275113548) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 29139004497941) (lf 8043681219631762702360) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909034) (lf 136347495350324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668928030) (lf 1144040757645852772) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3457321) (lf 1044936278686892054) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 1144000075715231772) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530236715013) (lf 1116998268757737526) (lf 55530236715013) (lf 55530236715013)) (node (lf 8781695141208057757862) (lf 7231817306008113594376) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293521) (lf 8781587015776552484896) (lf 3293521) (lf 3293521))) (node (node (lf 29140078370853) (lf 112155286749224) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 1116994970223149114) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 8560226107782356140102) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42333143932933) (lf 16643981319) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 7527136367765052981292) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568218308758) (lf 9150639015030982262860) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326217) (lf 8781388850795878055956) (lf 3326217) (lf 3326217))) (node (node (lf 702645114753925252) (lf 1008889886126374936) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356211743) (lf 1144019866924613684) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 909804098395127820) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 7674584209669826576410) (lf 3326257) (lf 3326257))) (node (node (lf 10537361557) (lf 112160655638556) (lf 10537361557) (lf 10537361557)) (node (lf 12027628456416746422278) (lf 1035944469373550646) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757367775272) (lf 7010501413119470108680) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539291) (lf 8560226089090658467876) (lf 3539291) (lf 3539291))) (node (node (lf 30239724216359) (lf 105559827677224) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 981890278594658368) (lf 59928820162573) (lf 59928820162573)) (node (lf 135255098540210) (lf 7305604284502109274124) (lf 135255098540210) (lf 135255098540210)) (lf 864776894657298443)))) (node (node (node (node (lf 1597573) (lf 116553870114827) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1144030862041055272) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 8043699260418551283784) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7453250294686092181516) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1319053) (lf 10200875032) (lf 1319053) (lf 1319053)) (node (lf 3959873587) (lf 8634031084182186917932) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388194831515674) (lf 139652204838996) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 1053928081825529884) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 1008926169741606964) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678058756990325784612) (lf 5534689829625983565832) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 8191246166121964421146) (lf 3375425) (lf 3375425))) (node (node (lf 10625756950164884652056) (lf 9150638988642703196188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436416069) (lf 15704342582) (lf 5436416069) (lf 5436416069)) (node (lf 130857656139946) (lf 8560081958509419560968) (lf 130857656139946) (lf 130857656139946)) (node (lf 3539303) (lf 1044936280029069354) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074084997) (lf 1144016568389681163) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 139646433263656) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933443) (lf 1053952271081832520) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902398014) (lf 6124994653782087483412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 10200973336) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 9150638997438796218412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843357) (lf 1053965465221365856) (lf 1843357) (lf 1843357)) (node (lf 3277089) (lf 6493992586751244533782) (lf 3277089) (lf 3277089))) (node (node (lf 828750302635278472) (lf 1035913683047710748) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235342531) (lf 16643981364) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 6272568599774962565128) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 7305703374689027883040) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 102258474123304) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 8486457139288823463994) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503584176538449985582) (lf 5534689831825006821388) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424633) (lf 1044949475108126800) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205143286557491204) (lf 14227767307) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 837764092583657516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967005383) (lf 9150566957436944203852) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 828750302298767380) (lf 3293443) (lf 3293443))) (node (node (lf 46731190509573) (lf 8265060162915189489688) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276715) (lf 954865381221548084) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587355) (lf 16643981412) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 7674755344256643710998) (lf 3244331) (lf 3244331))) (node (node (lf 119859250946194) (lf 102265050841116) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926681079912863791333380) (lf 1053952271081603126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 6051252706886319079432) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 8560036937906308562980) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 126450682740776) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 136351925076026) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007699) (lf 6051207673089068548108) (lf 1007699) (lf 1007699)) (lf 3441023))) (node (node (node (lf 9887797121270128132100) (lf 6346382606463792283672) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 8120868937) (lf 8265123246295321624660) (lf 8120868937) (lf 8120868937)) (node (lf 3260685) (lf 7010510426915794632724) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 10201366552) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 1053952271081603124) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 882795695173042212) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 7453232287984164061210) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 8634031075386093895708) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 1035947767908483126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638249672) (lf 7674584199774221926408) (lf 15638249672) (lf 15638249672)) (node (lf 3277151) (lf 8560081975002093977638) (lf 3277151) (lf 3277151))) (node (node (lf 88858040197222780681601030) (lf 1144019866924613672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531337228) (lf 1008911876358930496) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958517) (lf 6051252709085342334988) (lf 958517) (lf 958517)) (lf 1144000075715018763))))) (node (node (node (node (node (lf 286725) (lf 327687) (lf 286725) (lf 286725)) (node (lf 15436406946) (lf 1117002666804314152) (lf 15436406946) (lf 15436406946)) (node (lf 13758980237) (lf 1053947873035321408) (lf 13758980237) (lf 13758980237)) (node (lf 8523800679) (lf 7305631306099873546252) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 702645111464624152) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 8633977040986658373676) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967193) (lf 8634085149367948017748) (lf 8120967193) (lf 8120967193)) (node (lf 3244303) (lf 6494019607249497178132) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856673923078) (lf 128653061865496) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17047224511) (lf 1035940071326974004) (lf 17047224511) (lf 17047224511)) (node (lf 1053968771877191842) (lf 5534653800828964536328) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3424567) (lf 7674611231267590848538) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 1008892085149630492) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1053965465221333046) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 7305658325498614562824) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 112155286749195) (lf 1089541) (lf 1089541)) (node (lf 10920940892388331913224) (lf 1117012562409111592) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1513254010252525640) (lf 954873078876897352) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1040507) (lf 882806691430170636) (lf 1040507) (lf 1040507))) (node (node (lf 1712265) (lf 8043555118842196099096) (lf 1712265) (lf 1712265)) (node (lf 102266595197074) (lf 1008900881242652716) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245066955) (lf 1117012562409193562) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 8781559987581718446100) (lf 3244315) (lf 3244315))) (node (node (lf 84122774184073) (lf 774704901438930972) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115221553312) (lf 123152013983796) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029942616103) (lf 6272559592575707807752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 7010501426313609642016) (lf 3547567) (lf 3547567))) (node (node (lf 12953329821) (lf 864785690750451752) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 864793389747929146) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 936849886690279432) (lf 7315742797) (lf 7315742797)) (node (lf 3162479) (lf 909831590682116158) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 11074183301) (lf 11074183301)) (node (lf 128655344099490) (lf 16643981352) (lf 128655344099490) (lf 128655344099490)) (node (lf 1794259) (lf 136352864600136) (lf 1794259) (lf 1794259)) (node (lf 140203773386943) (lf 7674521155976508391444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 1035911484024471576) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 109955995058228) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 9150621011627589025888) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7231889371298733047830) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 954848888547098652) (lf 50029725442067) (lf 50029725442067)) (node (lf 42336097181763) (lf 1008908577555300406) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 936849888300892192) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 9150566947541339553850) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040935654) (lf 6272559594774731063308) (lf 16040935654) (lf 16040935654)) (node (lf 3219847) (lf 7674755366246876266558) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490135177) (lf 123152013983755) (lf 13490135177) (lf 13490135177)) (node (lf 96768634470540) (lf 94564711317548) (lf 96768634470540) (lf 96768634470540)) (node (lf 16577716375) (lf 1053954470105088076) (lf 16577716375) (lf 16577716375)) (node (lf 3547567) (lf 6125057704176870785044) (lf 3547567) (lf 3547567))) (node (node (lf 83418980840616371656237074) (lf 8043735262827291246616) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 104466155454618) (lf 1144016568389681204) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332689952801) (lf 139653412798566) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 7305631313796454940698) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 9150449837458353291292) (lf 18143888187405) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 112156897542198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 7305631303900850290696) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277145) (lf 7674638258362913259556) (lf 3277145) (lf 3277145))) (node (node (lf 94569074278532) (lf 864793387331960872) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173263995074) (lf 918839883811356736) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 111830139851395718072385586) (lf 7674521151578461880332) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 981868287690473483)))) (node (node (node (node (lf 548875) (lf 954857684640038923) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 1117004865827602472) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 7453223273088327909388) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 774702701744554008) (lf 385035) (lf 385035)) (node (lf 1369129474381430824) (lf 918828888695078956) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1549304248956157976) (lf 14227898452) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3178773) (lf 7674638249566820237332) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 85765396955164) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 981901273039798324) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 6124949611188743929864) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391803) (lf 8781442897289941483546) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 1053928081826021404) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 126450683117622) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 6494019600652427411464) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 7674701309857208188966) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 6711328779) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 15033172008) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007725) (lf 7453340366678639755276) (lf 1007725) (lf 1007725))) (node (node (lf 936845490254872712) (lf 864774695634239512) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11363716796102272647188) (lf 9150593961442522431532) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999919527894007962) (lf 128657491050586) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 6493947550754970746902) (lf 3391773) (lf 3391773))) (node (node (lf 88520954912905) (lf 94568469331996) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 126450683117620) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 7231790284410349322248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 6494001599448057430048) (lf 3342661) (lf 3342661))) (node (node (lf 1008911880453062808) (lf 1008900880973791272) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7047028745) (lf 8043699252721969889338) (lf 7047028745) (lf 7047028745)) (node (lf 7315497005) (lf 7453367386077380771848) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 909834889216999492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 1008916274136809483) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 918828887084269612) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 140203706269886) (lf 6493947549655459119124) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1220629) (lf 7527136356769936703512) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 6711328820) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 139653010145376) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 7674638250666331865110) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 1053928081825644572) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 918839882200645686) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 6125012661583527231496) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 7674728328156437577760) (lf 3211601) (lf 3211601))) (node (node (lf 29139809902627) (lf 102258474139688) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 9371954898024021098554) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 7231790286609372577804) (lf 958563) (lf 958563)) (node (lf 3441021) (lf 8560181070686570725444) (lf 3441021) (lf 3441021)))) (node (node (node (lf 352267) (lf 819211) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 7822257251347178405932) (lf 3288719399) (lf 3288719399)) (node (lf 135254830104726) (lf 126457528238156) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738356244535) (lf 105559827677236) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321377) (lf 139654620758136) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 6493992588950267789338) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305586188) (lf 8265060165114212745244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 954875284611965060) (lf 1117004865827602486) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731139051561) (lf 6272631650169745866760) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440987) (lf 7674701308757696561188) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 1144016568389681192) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 954868680830386240) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795)) (lf 85764591550475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474123275) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1035944469373550632) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 139650862661696) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 7674593209172499939340) (lf 2023655) (lf 2023655))) (node (node (lf 647215) (lf 918817891967893528) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 8043735273822407524396) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002698) (lf 128657088397396) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162391) (lf 999900282278887444) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 981870486713860124) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 1053958868151468084) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 7453115184498247565320) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 7674701303260138422298) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293661) (lf 126454307012636) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028807) (lf 139646433263670) (lf 7047028807) (lf 7047028807)) (node (lf 131407411765419) (lf 7231916385199915925512) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408231) (lf 7674737338654227218470) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483200005) (lf 981886979388424203) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 128649974808616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159329734856) (lf 1008916274405441608) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438225983) (lf 8781559983183671934988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 1008889885857579032) (lf 5570207763) (lf 5570207763)) (node (lf 65425170161703) (lf 1144008871808630828) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794205) (lf 139652607492186) (lf 1794205) (lf 1794205)) (node (lf 3178785) (lf 828750302432985110) (lf 3178785) (lf 3178785))) (node (node (lf 6789122479188201341064) (lf 918820090991247388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235326147) (lf 139646433263668) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 5903633718300100444168) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260743) (lf 7674593220167616217120) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 8043735281518988918842) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438291503) (lf 8560181037701221892104) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 1044943977549987910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 13690830859) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 11543150636) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 8486484170782192386124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 900803495069286424) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 139646432886836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357382577569822) (lf 15704342628) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522857) (lf 7674701301061115166742) (lf 3522857) (lf 3522857))) (node (node (lf 102265051635858) (lf 7084387479601361141788) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042086981) (lf 918844280247222326) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 7674539163777948139528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 6494001601647080685604) (lf 3342673) (lf 3342673))) (node (node (lf 55528357437477) (lf 116553870131240) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1144016568390025274) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931)) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 16643981323) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 7822284272944942678060) (lf 4228243499) (lf 4228243499)) (node (lf 6510256201) (lf 136353133035596) (lf 6510256201) (lf 6510256201)) (node (lf 3178765) (lf 6272640663966070390804) (lf 3178765) (lf 3178765))) (node (node (lf 954848893111279762) (lf 123155503644696) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 69823350956087) (lf 918844280247222324) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 101165002874900) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 6494001596149522546714) (lf 3375413) (lf 3375413))) (node (node (lf 10537361549) (lf 9150503880653881835548) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 1053958868151468086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 7231862342004387381256) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162463) (lf 828755801064947750) (lf 3162463) (lf 3162463))) (node (node (lf 56628003282983) (lf 1035933474257109032) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386436) (lf 8634058116775067467840) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 991349) (lf 7453178237092054122508) (lf 991349) (lf 991349)) (lf 954848888546885643)))) (node (node (node (node (lf 1335443) (lf 119852807651339) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 1008926169741606952) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 918844281857867848) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 7674611223571009454092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1450125) (lf 774702702281457688) (lf 1450125) (lf 1450125)) (node (lf 3691405347) (lf 116559775957036) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825607806998102042) (lf 8634085152666482901082) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463))) (node (node (lf 2214797333) (lf 10469310492) (lf 2214797333) (lf 2214797333)) (node (lf 106115624272048) (lf 119853479051316) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076771388835266596) (lf 5682263782215928414216) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 8781587012478017601562) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516225564) (lf 136349911810076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57729796874309) (lf 1117021358502264886) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857655943338) (lf 8781442887394336833544) (lf 130857655943338) (lf 130857655943338)) (node (lf 3342697) (lf 855785096081817648) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 900825483422728199) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 15435874344) (lf 129205167022243) (lf 129205167022243)) (node (lf 5704933395) (lf 13422592072) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544365527102) (lf 6272568606372032331796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 900803493190090776) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1745101) (lf 15033204832) (lf 1745101) (lf 1745101)) (node (lf 3326241) (lf 7674584207470803320854) (lf 3326241) (lf 3326241))) (node (node (lf 828750302635262088) (lf 10469408796) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14161633475) (lf 17046683700) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 6493929528659879837704) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 7674638256163890004000) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 105557411659816) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 116560715481146) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538181550126) (lf 5682263784414951669772) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 1044957171689521246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 1144030862041055243) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 864785690750533676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967005335) (lf 1008918473428697164) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 7231844334202947633172) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 918817893578801176) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 981886979388424244) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010940122) (lf 17046683748) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260715) (lf 6051252716781923729434) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 9371783744745506291740) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 13422362678) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 6125039683181291503624) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 828755800930730020) (lf 3539285) (lf 3539285))) (node (node (lf 55528894275589) (lf 128649974431784) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 139650460008506) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007667) (lf 6272568601973985820684) (lf 1007667) (lf 1007667)) (lf 3506559))) (node (node (node (lf 9887797121271134789642) (lf 702645108377616408) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1450033) (lf 7527172396562072010796) (lf 1450033) (lf 1450033)) (node (lf 5704851481) (lf 981901273710936148) (lf 5704851481) (lf 5704851481)) (node (lf 3293453) (lf 7231871355800711905300) (lf 3293453) (lf 3293453))) (node (node (lf 30238650343447) (lf 1116976278525476888) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117051) (lf 13422362676) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007363) (lf 1044925281758674980) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7674593216869081333786) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 13490512067) (lf 14630469686) (lf 13490512067) (lf 13490512067)) (node (lf 136355080093896) (lf 8560027915313891016712) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 1008916274136809512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 123158187999296) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 6125039685380314759180) (lf 2023543) (lf 2023543)) (lf 3624206347))))))
set_option maxRecDepth 524288 in
private def p31971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c1454ee9813a3ba238bc69b0e2d1aa611b90ef0d511d0e38d8742a1cf19dc351c7c50d4542460358251006601e2366c01721ce1b32341c071223e13a48488682a263027c134512f80420db2344c38108e1026604c86890f521df426746db8db608da24ac4950cd144b63448098a23f103404c50a7a14e01f24abc94305ee255a34ac7a90d291cfe398866a8cc7013c0388663223d1cd63e3873e8d0f026434186870f8a1edc335873500ba00241ba512b87421092894d0cb0341449e0c2806d224d421615a9084a24f02e415a86588b0f161c3345125805201f2891d0c90db9447e206804f065e447a890c04f223f0e541bb5119a232026288ec74d084d446e027839506f5446634390c900bd1a363468098a22f18dc26b4103809e045c081447389ce11ca88ad0c90ea1444e341809883db07b40ff47b38f9a1ecc2f3511185e2273a887c04f042200b402d510da1921bc2885c117042a09bc8425109809e00bc1d3805ca20f0c3414750ad89ce10aa842c04f215a1dfc36681fd0022001c84250ad809e19cc34f90ac8e331ea438c508d813242340d051058d361a9a849c0170132424c32b46e18efe1b82396c7b70e59440e0de82668e771c6c39d50a7a14e0262880c04321ff097c0f1c1bd03c51a163428098a12b026484a814a88e7026421584730d0543f6027807900ba43ee864867a84630b4411850f980de08c286ec5f721b943de1438314a1eb0bc418750f38fb61c3e3e6870ea1e31a6c35d50ef8f521b7a876c7570e361a02875c6e10efe19fa874c7bd0e41197e32f8756a1cf1dfc32e50e58c3a438e31987bb0f9a1f2a870c6fd0dab1ebc36a5075813241d402e50df82620c8a86ec6010c39436e3ed876d8f9a1db286cc6050c3a0aec10b830ea0b7131c237470da0b61c323dec7bf0f791a2e34580988eb31f343ac50d78bfa0a641565061861e418438650d585320aaa869c29d05f20b5a3ebc7d90fae41a2348c6910f8e19b2868c5f705320b5c38687d90f721872861c5fd0532430a867c2330db7026484986da8db31f1436c50cd86160a3a364c7b70d91432e35d90c98f6e19ba83bc053042a41da863c0510205431608b819a8cb3014432c50c38556413c16b50c18fb21c3285fc5fd0556419c30e50ab8db642ac14550778056016a33cc7c70cf13fae83b828a8cd3179c3198feb0f6118f6334863ca17b17dc3349068a0fb179c83e8788a15f01bc02981b7215e08cc36390bb8f8e1b6a85cc053215d429e34187c50ced1b16128828a8cc71cec32fc0990cc61a3232ac6c50d9a195432f866b0e72429a85bc6870131429e853805ea16b1edc39a50b38d9a1dfc39c50b18de60a2a857c1b703fd242e482890b0b66241a856c05b000a0402855c7c70ddd42a685480988d371edc34d50a98d12404c080465981321a1c32c869b02110a3604c868b051a1bce32f86f2a14f00241bb46978f8a1a5a852c1d914ad422e028908aa147014401681172143016c84fc09920eb41d4335509d8f521aa2840d0810d89426e3e286c48d4b1f1c3525099837a091a398c7c50e61425e04c90958d4a424e3e38684a1231954847c6b70339423683a86b6a11702e4844c0990d0e196434d8102a10f02ec086469d8d3a1ea436550858202016c841c69721031f14335507f8f8e1a4283ec7d90f6141ee32f86cc83db1b3404c865f0d1507960f2801b03d941e6061815ca0ef026437690758f8a1a0a839c1bb040941c60dd8206a0df18ec334c7d70cd21f263e486329fc30dc4238470b8c023f82333c6670e15413e827870c838b07140e385f4a0db15dc310506b829205a2834c60120a5419e3dd86f98f9a1be2332c7bd0cca1c84187506584fe0c3a3c1c63309d61e0c3e55063a00a0092830c6690e39417e304863ca0bb0664188505b8cd21c74188505986220af482bc71d0e071f6438147838f9a1e0a82ac1970621414e313863c8df71bec18886650e4141463eb904f8fb21bda826c2ad200f18cc80386faa0970a5c0fc82ba8f6b1ed42f3475b8f7e1d6a3b5c76b0fb21ab2824c60d0c95411e06485f483cf011c0f347138ee61e1c38950458fb21daa821c6650e0e0af2820c5e70ede1efc3da503f85ce0ba41518242a07b1ac481dc7bf0df540e600f80210a0d40de0e582428ca70d6c00b87290f8a194a81ac60905ee0aea819c1bf037a0baa818c2eb205f06f4121502d85fe0b9a815c46508ba0332814c33907c1409e19c83e8a04b02ec07a502398d231dc2af8c6ea043406c6dd83971b69407e07a801f03d1407614586c50f8a1bb2312c6110c49406e1d483911b6d40668068470a02f185c1c250158e6e404e3d4869ca0230e14807c5370a8217d2806c61509bd402e2fc8521201318cc3c690078f7e1f3a802c1bf038217d2801c6110c4140062f485ef08dd3ffe20684289ffb132427547778f8a1dda7fdc60d0c4511ce3e2874c88db11cc2f5846c9feb0ccc7fa4ff987623fde19883849feb0ffc1f04ff38c660c3c3e587cd0e3d3fc631583d50b4e3fbe24b8fed8c661dac7f5c7d90f91163e31585a707aa163a7f4c5f70c3a146c3dd878b8f9a1e2a7f3c62b07aa12727f2c54d04193f8e2fb86010c4e155c2ad855d0b623f8630e863b0f723f7e3ec87d69fbb032c0ac4fdb8b5229027ecc62d053a0bbc16a420d838608327ebc1f90445) (ReplayFast.packedGroup 6 0x34a47208e8f1b923a447438e4f009e0eac0358029082609e40c190749d5f37847208ecb1d5e05948ce52198c8e172290bc291010a099a90ac26d036a092c119521385c20c02908c2e10481483e81d8720a41b2cf4905c9c90ada2cca904c4f70a35481e3ca8788a40b1e143ef40fb817a055a07bc0fb003203da901c2c30c45480619c838486df1e343d1436586ca00741b751ff852e1c0415551fd8eba1f2a8fdc35707f50b6617882d8a3f3111422d51f7852e0bdc15e51f58d821e942c851f38e2240ec86b51f1847a0baa8f7c4c909350b6e2f282daa3db43a418851eb81be05b28f4c2ed0621479e86086aca3cb08f42ce51e389ba19328f0c23d05c9477e14c82daa3bb01b403591db832e05aa8ecc43b0939475e17083088ca31854328473980a61ce485a907b216e00340ff51d580e210643c342fd85a20bf28e9c04703d147461d5805ca39f19e439951cd865e0e6c8e5c37723931cfc02f51c78d2e19da8e2c16700f10bee138830d05f5470e27e859aa3830fc401a807ca37f00bc1c78377237b1cfc02e4fa387320e947d151bb8186055a8dcc4a91fb946de2e584fd0b9146d630a864aa31701e48c5819ca36704fc08650eb84ea06dc87551b1806a0fcc03e51358a0a44d28d7c5450a9217d28d6c5070be90cee19e833b0be9420639d83748db701bc13b82d10db501861cd852900c242040ff47a98f521dbc24b51ab8876125a8d4d03303d1469e0d9910f210207f28d2c53d23470ecc1c251a188221e1a8cfc61509b619328cec02907420fcc02e90fb00f5466e33a87570855466605d812901e9465e82b830ea11f1a5c8475195862e0c028c9c53d0709464613c90b6a31f12440a7518d89d210928c5c6790d7146260ff801506ed461e13785270b75461601490eaa3070a6416a5181a1aa413c16a517f87e601ea8bec4bf06d145ee3358697229945e601181e8a2ef0aac37c871f061d45d6274819ca2e740140f45171a026196a8b7c6470b9545b60118368a2d31e1c346866b0e7645a28b5c3ab00c545a602f916780120dd2878d0f1218d4596137852722c740740ff51618f0e423a88ec7872239457e0af80f8a2bb1dfc2de46958d2a196a8adc1b70db208dc167830085a70b4c3345159a1a2018a8abc2cf0295455680281eaa2a7432402f50fd875643f28a8c5e70ded453e30a8648a29b060c05c90c6a2970cc41d9836aa2931d342125147a026431a8a2c647060d450e0db90ab84da42aa893d0090a3d44968228496a2430ecc8085117859e0c2c18050eb80f243ac11951138d36431a885c319058942ae8558232866f18cc3928310866b0cdc19a85f4a20f061c3c350fd8826109a869c61509b61922868c66b0d2e431a861c2ab217b0aec859c7030ded42be1fb874b0f9542b636590130211429e8598376a14702e4084505f80d6429a0f6c05303d918f6313863ca04318148684663882a198a32ac0550ca9407e0be90a28d5309dc354423180de08c280dc41121591f6613891068fab107c88b47d384f6449a3e8c62721791f3e03590fc8e17189c38547cd8aba40823e3c047203d040e0be81028f8b05f488547bf881e44823dbc06b22491ed613a90ae8f6318b486147af8c5a434a3d6c62720bd1eae1d5901a80bf013c02f405b809e016a030c04f00c10176027805c80c7013c03145918c5216422c6c6290b19162e314858a893f18ac24f449b8c56126a24bc62b092d14762fc851c8a3f17e428f414b80da052a0fec05303f901f6035807c846701bc119414d80da05320a7c06d029d0de602a837886ef01541bb407980d601e21ecc07107b10dd602a837486fb01541be437b80aa0dea101c053040507fe02981fe8403014c100410980a20422082c0510209041e02881068203014408043d780e20f5a03dc06b00f501fe035807e855f17f415742ad8bfa0ab2158c5fd0561115e2fd8456855717f4155423780de08da1edc07107b518762fb861c8c73189c31c42d58c5a0b5224ec62b09391266315849885b718b416d42d98c5a0b6216bc62d05ad18ee313863a8c7f189c31f423580de08d2290c5f90a4114662fc85188a3717e428d47a98f7e1ed23ccc7bf0f311c1e3df87068da71efc369478d8f7e1e323d3c7cd0f611d1e3e687468dcf1f3437346af8f9a1aba3b2c7b70ec91a4e3db86928f0f1f14889473d8f8a1e9a393c7c50e791c9639387248e2b1c9c38a47018e4e1c0236bc7270dad1ad639386b48f0b1e1c3c247738f0e1dca3aec7870eb91d2e3c3874a8d671e1c35947a58f5e1e923cdc7af0f351d263d787488f1f1ebc3c745e78fb2179a0dcc7d903711e863ec87a08f2b1f643ca471b8e361eb23cfc71b0f3d1e0638d87808ed31c6c3b447578e361d5a397c71b0e5d1dfe3bf87aa8efb1ea43be47678f521d9a35ec7a90d79195e3e386568e571f1c39546c38f8e1b0a319c7d50c651f2e3e986328f631f2c31946c18fa218ca330c7cf0c65179e3d885e683731b040dc40178cc2005a32ec65d002d196e32d80168caf195c00b513782f644da86ac5fd21a941b6307906ca2831844311513f8252421a89ec129021944ee095810c824b049484351398246067289bc06d016a05840a551358a060092337c66f0f6e1bc414746e98dfa1ebc3745133825a043288fc271061a0a22354c06f030a0b44354814aa1df)) (q (ReplayFast.packedGroup 6 0x3a72698cd31071234ba93dc39507423eb293cc66b0e620dd28e7d1cf00f545f68be836aa4ef443c33581fb0f0d45de14b9176a37f0cac8df4f7b8ce21d9c2464f5b9eb6086c7bd5275a2a20aaa939d121055549c6886828aa4df08540908e6aa4db34fc08a8d289d6f1cac1ad4d4182223502721ceb7022e04747214eb79cba044c75b50ada15a080a935c2f70f5a49a618792678e4a1f826cec20f1b39499617f8322a4c708541088f62a4c307b400a837ca4bf19c439b839506ea002402e42fb82fe0bea92ec26f03d9195632a81fea0b3060c0c29058a4b70cac1c58374a4b306cc92bc27d03fd1d0620b8493065a0fc41eb87410e864324396868100be0d740eb807ca4ab10948a9d1530ea1494e20683ed07ae0d6c3968740a4a3150c838524f880a493619983e0a4971374184524984e642da254c4a902b9491e17f84dd02b949160e28204a487124c0a750a38306428a920c05103161a2a1a0c449068217d291fc4ab205148f60c481088dc708cc371871b0b75422684485baa47748e42fa52378c0a180c869923b0962434c2d886050bee2dfc91b84bb16d948ee5cc85c3173948e62c9834107c548de2e985d507aa169c91ac6c10f4a162a3b8c7a50ee148ce9199235110e03644bd523581aa037c4745233917224ec06b8b12a4631eec3c5851882d71dac0b5522f8c261922916c03b00d148ae1a9922989f21462913c5af00ee0ff6360874907f94896264849681130224133512f803244ba911c2f706214886022808aa08717f4821521f83f23e2a90ec3810aad486e33091cda0760aaa76dcf9d1c5a09347d04e1b8c1613ec3344de784a2386a6f1cedb1bce0fb46f14edb87de0fc476d51c9865e424a8d1c5b10c75467672e8e5102c6372a891c51b22431e3c37e50e7852e03541565095852e0ab2344c6170d1142263bf868aa0ef39640b18dc2a0eb0f441e99092a087401c86a4f1f8f761be486a4f0f89f2146a786c4450c2247e423891210c413c2608c8d1c8ebf1c043af45358a6a17d2783c2c322813c16360878f0a313c0e3d2858c9e0310548e64eff8c5a1e9a77ec70f0e093bde82187dc9d4f1c047534ec98cce1f0a763c0a5064d3b1614c904c9d7f132424c4ebb8052017487d87b69d67181414e82ad1d6342cc15e4eaf8c0a0a7417790589bf3059c0b08df89d5b18ac3d34eab8f161e9c2ed851a9d4f1f0c30e42578bfa1be43d382570561072e0e481cb0be93a2e19891a29d1314ac1bd4e8787c612d41f44e4d80e2105c3c34e4784423e2a71fc11b020d388e27184d49c43138c2748f509c3f0b840ab4e19837a090270bc56b188537ee2b2855f187d1f5e3eb87b89bd313e428f4ddf87de0fb46e74d9b9a920b326adc32f082a0e646abd1bd06e9354608d8dbc9a93184416286229a8f02ac04e8dd48583103c1ca91c906f50ae615c85d9058116f618c85bd058935161f7807a9a7b1534103414b830602e40a54d3588763fc268dc59d204d1a461d284550d220172683c0c905be0574181c4dd06051bbe05980b91b7d1a4634880e48cff03240ae46778b5e0cda2dec5f30bda04ac2378471026204d40878319015602740548307060218d426e8647059e0b7416f82a50546366c37786771b7a377c6838de71bd209b46ab84130cd61cf42de85850b12409c6f246779a3600c433f8ec91a8e3acc136824d02ca1f3c03c83a50cee3b6c36c83311d2200940258ebe8cff00c433f8d3d1d5a0eac0b2919d0f9e3b1c12883311e163aea33fc03104da09346a282350dba1b84864867f23a201e40b28d349a8b09342c290271aa235242c48d449aa300c48e8866d0cf21edc03c83ef02ca3ac268dce3f1c8e34741d5826d049a00a402e866b0db243e40db82051c791bbe3778d5100d6346c7448e571d5609b412681830172431c6c98699083242ec6ad8ea49a3701ac6fd8e4d1d16060c05c82731a3537ee035826d049a37ec68f83ab0052017433586730cea1b6437987571c4608147254dfb830602e48638d930d32104c20690bb1d4e356e11a8585204d35466e38ddb1b7e3754037826d030602e468dc4131b251bbe05986ef1a36388470f8def04e6104c03681831b25346e059806f04da35440c190c71b26404c3388d571a32104c68d4d57805641dc8e882051c2d35461368d091bf237ec01591d1082619ac39e85bd0b0a16248138df68ddf38646ab8ef71aa2356c136824d08263a1c37190bb0e361bbc2df828b0a4607e41038d4e9d0f43e40db82051a9d364e02890889aaf00c40598d931d5e355a70cce191d0d3abe0b28183049a052c87380789d0f3bdc78f8f071d0e09cc12681b720ee448c87c4e87840a3bfa70cc0310166474433586730cea1b6434b86f30eae431c04981831c46081470c4e23842a388c784824d036e43e2711d0fd05160fac1f7824d20523c1270ccf0121fa0fac1f790291df9367e02581e89b373a1c70c8d531a26366c69f8d9f1b1e01b40b280b5030601442098279212938660158e230756017433586a31d5e38647818ec502ca02d40c1814a9c47388c7678f0d1def02cc0b28ed18306444c353814a9d5f1b6477b8ed104f237847488ecf1d5e3af41988f0b8096009277bc73d0d2e1b6405990c7012602540c18f0f1e1608dc2e081b70a46081c77b4f0b8b0a16248138f0a9d2306d412790f89d0f) (ReplayFast.packedGroup 6 0x4e8603b87cb0e960fea9cfc197066d4e7617b83368f231e443c987010eba4e64157539b84fe098a9a8c2f726a10c4e35a8725032e0bac172814105da476c189807304fe099a9ccc5e508ad4e5e2d385a518bd4e562d385a518d54e4e30185671b714e460e682aaa71f026c135538d8abe18722eec6ff0e021d7431985dd08ad3aa67548456a683169c9a0538b86720f8a97ed2fd0c994e260ac82eaa70f18a427c85a5270b402428d52358c5213e42d29234a707185c2fa53818c1e156a51ad0d7055a0a5c5a445658ae2159451a537f832e064c47a537d8ad62bfa468c8d112c1235e46b8c37091223d246bc483090e235a9bdc6150be91e8e3d1878d24514de62fb85f916694dde00f815ca6eb0a5c157537381b20ab29b8c5ef0aa14dbe2248024948b15b4522536d8c120bdc31d536b8c0a18729b4c61708d54d9e30b855aa1e743cc8c15365a09e460a9b1c62d1d8b17f476251f588ae17463ae87908b9f47d42e785d10b224c063b8849ca3eb1f248fa904526014d867f691d8a6bf184c2ad535d848e008c1f45329a6521f729adc10b00494d6623c847d1871454614b915121294d5e84a9355a0a218ea9a9c0c302b14d4637d90948c9f0bfc32753218c4e4c8294cc7a70cc21eec81d92990c394d3e06f934d832e05ba8fed1fd08ad4d2e14a82e6a69318442355347832e1e0a9a2c99b01be325a9a1c6f705554d0627d91f4a67f065c4ce533d8876489299ac0df26694cee01282a50f9b112c2fa47ab8f9a1eaa99cc44b01994cde26487d6a66b065c999d095241e0c52874c31521d21872998c01d03d14cbe1c092f0a65b0a44135532b852e386a994c7bd21b94c9e4cf80df19352c6e2fb85fb16354c9681d9094a647012c13553218f4e1eec86e51f58c5247d298fc47708f2310298ec6110be923460ca88d0a63707a413553198bf2399298bc19702d14c560e182468c9f193c326861323954c4e306864ca62302f407c530f832e3052986c1bd03d14c2e2d28990a1e743cc31d4fd18b4a323a732c6290b4a39927a7c5b3167d3aa62f282ac9ccb13e48fa4e219d52138c2748e2108aa3992754cea91fa213947a753098c02181456b4ae18c5a18a45704ea988aa3aa42728e62a0432ccc2d28b3a8e8300b43a040618432018236dc1850db503a63169020807300e407452318abe48c2929c32d24a54c1e0359248a43f159c90f4e238822388a17ec27705f9459610b9164a5db16949765031884240c2072c0b501c9197e019865ea56f014c95b438d87360e32953c399254d490e0c39242a45716949154e89883a3a2270bc55f1c2d3b4605c8ed0a38b00c48e2423184ee08c23eac18d0fa91f3e01487ce8e1717dc38552e380964b8a96fc40d25bd4ae601892b89bd316946f4530585ee1eb289ec0c3227940de2ca9036a60714ac32a53018bc2127297fc06d00de477a97ec5ed05c94bee2b181d70b5a4822074c45501d14be600f801903d11a1e3438003001e355a8bec019004245f297bc00f06e94bd61958378a23f092c88f51cb8b2e171a32ad1cb0ca94bce32384dea5e3185422384dd08d54bbe02380f8a5db0d5c6f44c73a5da335c2d58c72a5db169c2d28c68a5d723f4471835711dd4a5e05680a909e540c61ca8fce8f9b4a5c3e6425d85d6097481847aba52e1eac6dd529787324a5a974cc411bf630ea254c0cb09514b9e1d584e90855041e34e8106a5cb06cc13d81fca5c709740f152e18bea0cd4280c50100494b7e19683ed07ad4b761758308a577070c121524785c2030c18091d702ba111c923861508d53d6e7ad821525754b6e29f820aa5b312ac26f492581860432486c90d25b224940ec892aa5b307540eb893a921b243448d81dd121d4b5e30b8550a5ab08f413152d3838a081a882d105029d1cae1ce83f3006a103c195925b0e6642d4395875106b611ec21252d18656103c8d8867b259f42d41ba52cd8b561462918c60309ee48c430e52cb852e19a292bc52b24ad4af60b392bca4bb06cc92e52c98d8e07fa963c4ab02b14b160be8d92a58705f4960c0b3218d4afe0c590c6a57b094403c4fcf9f9e0e841d38fd49f9f3f341d68fcea57708447b251138166444a95cc16700f54ade03781b70cad0d9e261836681cb00c40b280e4a56b039434986a6871b0e4c1c647c5856a1f12959c61708e9197e128807c8853197c21452b18f02133a957c70105613eb69578da5074a3eb2957c3990716368a833c61d20ce0ab2956c21504de4aae3c38d930cd6001402d4397872e0e8c6d652a987320eac7da52a7874a0ebc7e752a5836e07b2951d1210a4142e613a90b8a34f08448d347d78fae4372950cdb7071636ca94fc6c903fd4976107925ca53b1834310529b823205f40d04db99d4e425268ccdb907e2346294cc5d905594a5e1d583af1fa94a5639b90b5202642dc00590c6a5271bf436a8224871b0e346d8529189f2169428d4d9d8bde17a42384d8d9b3a3632947c4f70a313b9e13d90848ab31be415845558ab217a42aa4e07871e3ec26facdf51dce05947034df582ce05846fa528d8c0218e2945c3dd0b354a2619783d6a117060c84552878df20aaa942c1d921a94a0e6848d211a0a058c68f4d099a12342c0b28d4a9a13059c0b08d08a50307742d68520a4ff49ec6d2527d8df6435a8e5c015000e472a74ec3950742))) (q (q (ReplayFast.packedGroup 6 0x31621a3c5fd0cc240ec9da81d5146d03963b18a87092e18a450093a314ee282c07284c1096e31fa072c5fd0c52108c24287cb0e961f241ea934107ee0fe40368351068e13043148a9910b62dcc14b80e4941717f49d18a0a94ef13045894a01a7462bec5428b5b0bfa2802450d29d055615748914763950e125c9d18763114229fc5488a770bb6177c57e834f096e2a8c0ee93b894ef17e453b4a91896e2c8253fc5f90c5629d453bc66120761e3453b834f14fe130454e4a7f96ba4a02455c8ab276e232253bca91276e2daa53ac4c1162d22862fc8b570c5612dc6194763950e4e8c3b188a1069e18a42fc86610f1a2fba3b1c497150e1d8c26084b718491d8e31485f927461d8c4508423069e0f5485748a18c5217e4330903b09822c045b193b715151d8e53a86290bf24e8c30c82cf0f921e9c330871f207629fc1ea8a772682399414a814104520ba41768aeb1142043c24687630d4a4fac82648a18bf218a43d3871f253a15749e9904d0622047c4504aeb89822be253acbe315d618a42fc93a30f9619843a5903b14ea108c1a78b4f87aa0fda53aca75276e2d3a575c4c115d52f8e2608be2950f125c5438c2108ee30f262cc4b71945308654385fb0c5211dc9d18afb150a2d6c500c66120764ed40ea8a0094172d9c5478a0b0cc12a1e22783650bf64e8c7f88c2108ee2a1a57ec4b718b12a1e5438afd16ae07740f28cfc9fe33fc431485fb0cc21e345ae922a9fe318a42fd866120761e3453f835717df48a45aec55d25392d5e5ae8a8728222bf253fca7f16ae4edc57b4a9b88f6228246cc47708f6236253bc5f907aa18ac3e48e6527b24d0224bc49705fe412480185770b8d125e94e855d0aee130425b8497195e29dc5878a9728ea31fa53bc5fb274618a453b9479194a18a45f74a77963e294c9fc89c4892f4a742ae8ff1192e18ac9d18a77163217f454d94790cc2125c3c693de9fe318ac9d185fb1fe2518459d4ff1887617ec315929d0aba4e8ca3b947926561e9c7f8871f098e4c4c17684e506214cae2fd947b16a24cac602547b8bf64f4c53e5479a7462a4c9e9866116ce282e505903b284951de3158b0916662fbe2fd835727c529de5f78aeb14ee51d62fc93d2a8e717e49c35341a08a1e849a0547189be11ba45ac8b5090a2be2a37c5b1098e4ef2a36c6130c9551ae224937a868711241bf8342a8d33f7c8d15463a8c63142a33d0450931519623d8f0711b5518e64e93fd19054d061ea8fe709361784263858b0b624ef224bc3d50bfa18a43e487a10f961dcc319870109f64d042c585b1277a412426382ed092e3fcc2f2824b05555186319870115762904a128b9ca8bf0c1c173545d8f4e1f6c31c545b8c4e18a4676463f8f4e1f6c31f54598c521e9aa2bc4791631487630b921ca8ab0a5c826545387024b5aa28c4c70c99513e14b82bc8d2b130464445cf8c2a50c2072c5fd0c661c0482682ab03a2093c2e780b50d2a03927f6cfed289551362608b18a89710ec24c4c9f8c5618a464f4cb38c5232ca75fc43b1d7d320631586291901512651785711871511e15182e4a88b0a5c30282baa8870a1c1875441a8720b925cdc6050c062e6aa1fc9c90ae22bfaa1ed43905cd50ee222937a9e9b50ec7e484e91e9950ee27284e31e9550e615182a5004941362fe904ca86f18ac3148cb097ef18ac3148bf6a86b0bfc81f543385ca40dc2fa543185fe1932a17c7c9208a3f9aa16c33307c54ff61ea93fca7474e8c633542b834e0c8aa14c14105cd49a6934863aa84f075415553fd8c521f2482286c10f4a13248f79225028217842eb85910c7a08a49fe54238bfa508a659c6270c5632caa12c1d52769508e3d394218e3e0c52a0fc197283b50340b7541ba60a2e72a0cc2510561505e19983e6a79f11149a4464f8c9e4f3aa0accd70b5a2aea943cfe90f76178c94354138bb249caa08c1dd23fd503e0ca8168a81b17f435886b5207618cc2ef82aca817448490454098b5a5012a03c1dd03b226baa02c1dd27e1500e0ee940183b226da9ffc24305d54ff617682e8a1d3065c87453fb8be20b929fcc1d7270d4fde0248368a7eb075451452e18c2e4b829f9c19724454fc62fe91fe953717f464593d3153531362d385a518994fbe81d93b4a7bf2a644d585a527bd4fb62fe8b7327a62982332c6650c3945de17b9176a6e34dc423553eba26e0c429f4c5ad0f4d4e2625e9388a7cf07740ec89a6a7cb0cfc23553e3a01248a2610c35706a630829f0c5fb1fd94f7e27c81d90a354f76025836aa7b7063c27953d9828208a417553d7832e4d4273ace671cea14ac73853d5803e090a9e9c1dd270d486e2fe921aa7a3075450a53cf85fe4bf26f4c0df0f2237a29e6c1d913714f2e31493b0a7931e543dc53c789ee182c8a853c5852e182c2f34ad18c062b42832c2ed20c94f0e89082b0895b12b42fa4aaf97164edc55753c180e605ba9dfc617070211aa9dec60d0c914eee30585f90abe43929dcd2730a3d4e36301938ca76f07749dac29705554ece22a8de8a7630d5c2d385fb0f961984732874b0f1a0fec12792eca75f177415852afa55e18ca9d4c6c10f4a4ea29d6c47919854eae0ee82b0a74716949d153a989f616cc2c551ffa3fe18ca9d3c701055d319e63385ad0b562a42633cab10b5e319a9d2c1dd25d94e8e2d485a7151d) (ReplayFast.packedGroup 6 0x18ac24a50d98bee4362854c051215141660bd9058a2b709d48ad526f80a24a5292bc21124dd429e29590a724ad4f4e1d093cd805e01729e5c6cb0ce2016c00381fe9aaf045c92f83952026040c00980051aad4ee6036908aa76700f48314257a7660956317825504ae50829d9c7a70cc21c7c81d941906294ec62fc93e89d5717e475553af89b613ca9d5c0df21ad41ae83593a5a07a435a8f6d1ed0c394e1e9ca8ce8a6ef13243d6532d81064cb29b9c03f00d117ae2f585ed019903aea1c802501d605442259340a6ab1a943364c198876115a5f0cbe118314d2e012815128794d0608580cc9c870bdc3324d4185e24d5486a4c4b890e312a695ce431ac6350469552e1888a4b827cdc29926513d7e125830e979318ac3168bc88bb3176482947cd8c2e1f326f3cf9b1bce3d7a995d37704814ca617882d6a2ff00d48bf52ed866600927aac4e50c6e138c7aa52ada18e002c3c35275a6b604e2939c33f07c1498e17686fb8df60aaa58dc5fd163547de30491f697c32f841778ba4a4570bc41884f03a76a42cc8fb4bab9e062eaa888c02b00b942be857911113a136566ca8d7324c63d628e6c1d5044544960ea90d4a1b70e4c1d68da4a0a30b1c09f4d95a0a23652857c2f705f2279a82ec05325592eae5d582f916a9414610d820f1b053fc66d48fa1042a3e2a78fc2f105a936567bc92631b293c3e15383348d0f01543434f0385ee0bc45a64bfb97f613246004e658e0e1f7267ec0bf018217d2663cc311ef208646ca4ca39e3e4372505ca0b26d9319e0fc903498b317d40628470987b06dc36d4c33946207e46634c31842e08846c14c2ba1c23f5a612d3292519308611e8c1d81060a441334c1b8ada26d25fac6170aa52fbe25e80e497d74a8c1554be7821a11c25f1c6010c0a2e8a5c8c55f16712dc627c858a8ac315846724b6b8ad615b45024b6385ee0c3a5abc56d13f12cc617f919e965b2afc0ee8b3c965311e46474b218c4e50123b8c58b0ee2126a58bc629285d2bf6a09851a95f7185c2fa850189fe140224cc2ed28521262519c56d14652bae2f2849881cb13040724aaf80964552551c56d14912a8608782cc9503112427f93829157132475f90db0f5903965408aa101ca2c9c5c18cbd0c5217dc55385a911552a860728a8108f22c4c5b985f7191a18a454c85a90cc240ec9e893b481cb2a040728cdc95032a0455784b71546327c2fc8aeb1556295455085a509f210ec532860525952bae2d68aa3150212dc64f8aeb165250145c34aeb8b5a17e4330903b0f1a2cac0ee93b327552af68768424955f2a8c0728ccb0b4a12dc64f85f9165a401c5574aa3950211e425b85f901ca50dc5518a59157a1694330903b15d629aa551c0e5096e50dc2fc85ad0cc240ec5514aeba8024ed2551cb3d276e2e82545d04528952a0625b8a8b153e32045408aa315962ddc9f68ab18ada275a551c5f90cc240ec9db8b188f471e8c5004a9b890e23ba545c0e519352a1e2af856d14552a062d685a515391d7e3af845694eb519c37b48c186ae0d4c61148bba24a1e22455c2970cc240eca138a2881cb039465f80e51992130c25b80e509822ab42fc86290b4a1b043c78c89117622ac63148bb963a4e9462a48ab8c522a1a453c29724e903960728a8b1e0e1304647847b11f9039654580e5096e32cc54088bb114e2a8c2fc8f070cc240ec45584c1118122ae23d88aa91832ddc9db8a9c914f13e42d285f91e0e13043e48661208a229c26488c1087611ec75f814115d6232a460c5f90b4a198481d8b79276e2a7a453d03b14ea23040ee8a63114e0a5c9b948c1a0764734158829701b2230253aca9715362dc245dca8b1e0e2ac445d847b14e92ac627c85a51502039425b8cb30bf213043e490451562132458c843b1d7e05045698aeb8f4e1f6c30487ad0cd20bb49a54ab194a62ac40eb89c4956317e45584a9183ba2a42558d3870aba400a551c4c318cd2a6e0ee93ee95234f3452d4a8b81ca12dc65984c327462a2c5488ca519be13246348a9b166217f43d387db260a2e4254dd3fd0bfa2cca548cc07181a2f9c5fa93fd0bfa2bba545c4c32746039425b8cb30bf22a2c5488a8115364ff42fc8cb30f4e1f6c264941a953713242fc87a70fb64c145b64a8181ca130c9d184b715012a4607284c3151617e49d18c1717d64ff46084a8b896e2a9425b8caf096e039426193a318b617e465986c10f1e2c8c0ee84c125da518a543c3d527612a162eb8498950317e46598ac10c661c0459f81dd276a2e8a53fd4150b5216945594a77a60a282e82893b4940313e42c648ed83b2235246cc62927c5039626180e49123075c44848d5a76a448478748b583ba22c69398f0e90b718ac3148ca28ec749142aa47458d8213e478144978c5618a46574351a0ba483c156434783f214ba072c60d092e0394a1a82ff286205040a99049098e16c478384c1068e2364615848511d90d1e9d1834706a21d1423b848511d11d162fe8629183e30c49a087c886a32c4c23b8afa868f17e4314834706a222d43b18423069e1d1454b941116e11d161ea93410e8a0fda3b1c5f916c6504454543518bf2309460d83d524690d1e23b85f90c520d1c1a883570ec6235454080d903ba4eba3b1c3d527962a6a1a8cfed18390d1e23d88b081cb4e8c3b180e516622ac45c883470c56)) (q (ReplayFast.packedGroup 6 0x2f16a21920f284d22163148bc49107220c442847911192a562d685ab152932162408487190946769c693c9250d37c66f8919c974f2e5c60682ef17ad2d46a8e8b5105f22e9aa8ec2f705e22d225f0c45d08c607125d5cbab17c14a1e27b92869c73046c09081231c71546e23485f4978b18ac3168bc49bbf377c7504ea5aa363a941f88dd4aa370fcc1f68dd2a2a7454c88a5519881e13a41c8842aaa2b012c1b65481808203e28e4c74f0e6a0f6288ac3ed29013fc61d5842b222a01726b9cd9324de004e0098374998f331c7b68f8b042236a2663ccc70432084c6b94cc79eb2087c6c149f3998e3fc2449c4a302b521ee449887a923317d416e85a092270bc417b8b469127224c0cc81951225224e4f98193123121ee44c8893032e21ea6c0c0c902ad35fe6bf8d81239254546bf8d81239235c2a8bc9bf27ce27d26c0cd7f043a087c1098d80aa2b085c6b65513872a0e246d9440388061284926539981be4e648264b178b4e2c5aa88c4452705229e30288a6aa1f037c826550d8c0241ba933d267260948d62fc92348e271c4c24e550b85e241ba7e7c55d07363f3a83bd0771c9154266fe8edf02ca39628e4c2190442087c7ab4e55882a47226fac1651bfd34466fa8e54849f34441278d0d0496344a127c24d049e35c26c7cdc30a2a373a6b7c163033934466888d6f04a2363a2a8c61309fa1542a83c447095d4a4e94982aeaa0b008c01082a6aa0718a42d387a691db16944764f7d8ada3df2a7fd4ff2a0308e4a2054ff804a0554a1e54fd847a44c496a54fb89ba453aa7cc29b01a20ab2a7bc357245153d65c88b32932b0c648a24923932a07644914ea78c0a3a9c9da5179938e2c9c0eb8a5486d7012c8bc836aa7eb14c4a7882b8954f501c9fa8aa6a9e7178c15554f18cce1e7239fc73f2831438e871938ca9b316b4a6c54ef86e211aaa76c26f03fd1da63b486bea39f50641f791cea9d7062496054e989ee3c1246cc5a511b1539e30291eca63f324498f8cc0a9cb11f4a724c37986e4c7c61354e589063212a71c479090223da980cc8f0abe32522c7c77107aa163c2f093008ee3169c1ea8770a6cf2fd49b383810b055386304862705f241baa6fc4fd0b3947360ec8ca2868f182c1a350e1a1c24732a6ec2e3237250caa6dc4fd0b8616729cdc2ef1fb20c3c114939aa3030a648c0433f867e129c1f454d983ba2bf2a6bd2450ab5535611c82ea8aa3170c2a84f739afa0e647b9516d803645b2045c04101154fa601182049efb076457e4f698b864ef2764c2f90c0a159c6c68ec921b9154e30985c30aa53d7622392729b1b07e49f44d7f9eba36346bf4f5d9eba08541088f689ebb3d7410d8f7ca9170884a45419f89ce067aa69c04f04da44b2886d49704364432946c4c9251953460bd918a917710ec27c8357259a0f5445d54cf85f20a7416a44ad895a0baa771c23d05d20b942f880c9258e16826f8d4cf1dc637c280ec2512039533e0b38df09bdb059c0b08dec840309ec1005303883a4c0aa66c60b03f24f62830cfd905de4182a65d4cb1eda3e841078f8aa997532c10e82131ef1532e7b182171eb12a162648fdf208a2a1431c5267a4ce488a772c5fb0f4d37ce6f9816502c238126f9cdf302ce3b9272ace551ba153267018dc4a983394c0b18e5e9cab39840b18e549c07392c0b18e5a9be3380c0b08df09dc7059477149cba98a530452349b79476272c0ee89b6a98f07540eb8b34a98b530ca628a389497292c56781d514cd292e0ec81d7149553162af8a3ea987159c2b68cd0a98333742b18ce4a97f15bc66e5497805a525aa5ec22100c552ee016805c9a7f048c08c8d3ea973048c08c8d38a96f08549e554b5803e03d2a59c02900f152c62b6891ea95f33f407a54ada00a474aa55c387283152a6255924ca197048c0bd90caa94f05f408b90caa94b070c29f8206a947133c05894a189220562a4fc24d04da0a22a4ec1cb048144368868288a93718642c1549984e24232a4bc21b00b5525613d8786a92700a402e548d80325232a48c29d05ad523e037806d1bdd1ae635286b8a91b00841b44f0f80460084787548b84da0a3a397c72f0d01522601e81e8a90f070c1024cd39976322c23c8cd2a90b1ce41bb9483801e00540f6518d87224632964c05100a60afa95bd2b725914a1e2af8530a2e30afca3f805122e12bf694385d515f94a1e943861ca4e349c402f5481881a109aa3fc2bb057e0624863547d879e16c4114859ea8f717cc2f6846e8ef3133c0a686a50ef12f2e5e582f9170551e62258470a8ef17dc990547580964bb23a2c5f90e893c0e3048f02a8c709bc32a54618b4e283277bc6091dee1eb263ac5ab18e944660279118a8a3150c745542f83164b02a14c41b24b5506e207925aa83310541978374a82b02d40bd814ca827030c963469180561a42a08c18b021150161769450a80319c402e53fd89fa47929fcc4b709bd4fbe2cb83e2a7db037c84a53eb85320b5a9f4c29d0575432e0cd90cb00b94f8e1c78fd2a7bf12cc26f5009a0124b329ecc29d05de0aea972d1e5047a4fea366c1b30d9a4b9295ec0312579497e207925ea6f309cc14742fd830a0bf2961c11125852dc62d28b709403169450052298b4a48a25e4c62717914b2e2fe9378a52b17f4965527780a649da70dc6291c3541d60389074892b) (q (ReplayFast.packedGroup 6 0x1e0439d8dcf03d6506c6e841eb870e13a40f58dd7082206048a1c42507d610b69dc902883d755fc1c384e9084237641e6842b085a104c1f58ddb271640a4aaf85850b2e129c6e18dc7007a118c8028d3d03d637141248217228556062108dd31d4a1034212555faabe55fe1dd957eaabf376410e81cd04fe550caaf8dc6aaff063c21094a384fe02ba845c0a31b8254ec341c11900a601c40c0841109d209bc341868d2116364c0af8781294636fa9dcc491099d49be091805c909749bc1ba4107820e4ee46ec80a70aeb02946e494a50146370419c8dd300e20cc46e78dd508163a9420684e9073a1094425874d0aea1e1a9dcc10706720cc46e780a708163a946ea839f1845041e0518dc1070a11946de81071b8a15342a18ddb1bb255f4a8e8413277155f6139953aa77305f402884e907520806956842a820f11946de845d070a148c10081071bb214f48088ddb04fa4ee4aac8dbf1b9a492e16f80c924960572083c201014e37540518dc12afa041c137953a820f0e1429184651b7a05f40838dcd254a4ee46e390471b7d08060538dd5014637042328dbd02fa11741c285230826376c8c991af1bb255f40838dcd0c8e0c246e59439200601941654107856a041c100557d842e54eaabdd3d31b9d55e63ab901aaaef09ecaac5573883655cc6e85575a026040aab9c41f082e376c6e98339232555c60e58246a31f091c1f482cf231d55be6de956d814655ae08c8dc0aad310746ed5567840a3712ab2d42909aa1df439b424b841a09a2121cd0504423734186827120e6370c016910d0492092c6e381c31fca08341218dd10a46165c7808dd2aac7521c0378dc6aaa309e46ed826d1b920b04aa85561a90e371a1ecc40d065a0f6292dc40f0ea242d492d555f84ca092c4da555d81523722aadc2d1029d55660c48051056a42b485b86590d92004410150ad8016003485646f5aa9a0682160c54d1ba214fc6ec82c11a0a029c05180a51baa37046e4826d0496087414586f52aaf1d5ca8c42c18a9a374429f8dd9005a0e6c10f805f0cd619cc16086f31b9209b4125828a858302b46ea82c1081e104c6e8854d1bb50b060568dd5005a148caab82c11ba1555e0548dc1009e01bc2a68ddb04f2407c3c38dbd0302547aaaac0ad1baa103c208951f1ba155460528d05015237040568dd52aa23714aaa9553040d55560528d05015a37540548dc12aa23714aab8dd12aaa081aaabc0a91b82029468280ad1aae3752aaac0a51a0a02b46ea80a91b8255446e28023022e05f40278385070e2f84a5d8dd709d219ac33890c90eee1af4a9b84d52536373431a830b060d554e20784111ba22f846eb555180de045c0be82750422407c77384110826372c6e68dd71bb6553e18b9144aa9b043c08b9117821a36f287cc26d0496443488b90f8aa971cc47f2820d1ba2148c29f837b07363762aa4c3af0cd61d34a5e81231b82351caa3c4112a8b138c215554384fe10841c3818f015e54fc0338dbd124a521c6df8dc500da05ec029826f2a3e11ce2088472a62b0e1c6ea8d47014e0edc6e08d051bb2048ca5e4893a62a371413782e10612191c6ed84a31126057483c8173098602c46de8dc12052374c03884192a830464962531585c2070c98a8d3d041a470c91f84c3112554fe0528dc907764d746ec8217043a54ac6e2535d8146370403381191139411e17084a92a7e374c255935d08c605742cc9046aa7f01442068071225a1af408c84e903420c2c909553d802207faa9dc0a51b914ab63a8874d0d364ab2a9cc17f04e21e1aa9bc06f04ee42daa9ac26f015a3722a52c26d04de09cc6e38dc5294a376aa99c24b1b8d54c60518d471a0a0e4410d802d00bd54be2098dda9b1f06ec6e189b18386371c0e680a3014e02946e48265049654bc1dd83b51bb2363c10e89b0aa5f070c6e3824b1baa37042748023070a2f842a184f31bb208744d750ef849643baa96c41d06f554ae8398dc28dc709e437152a580de4a92a94cdc72a4f484c6df55258186387a9ffc2151a0a4ffca8ec0a71ba94ffe295841d230e34140518dc12a320e449e4d3c90ea1461e13e8215072a4c0a8b2c3ff285943360c082448f6b083c12587b48f3f12ac81346cf814637042bac17d2a3915ce1768527042e09bc8c385b90826107c31a8dd50ae6001c0538d0500be19cc37990cd060d15ce293821704de33c48b281ff0d9e1e7c2ba85730c0216b431e42458a4e085c13781ed00de01b40068dc71b7e45940ff82e104921b3c122871b0b0a16ea0f6c26f00a607b43458feb036206dc3bf82491b8e16ec90882410b0a0b749ff55238efe1d52a90cdbd2a3f11946eb551d88ca36f2842cdbd1aa242129f5c21b1b854f2685a837aa48f0e441cc8dd5237f029c68251bd9b9646de09690a7873234121bbc3771b8244ec09580c31b7e06148858dcc86ef05ec0c0817f1b7e375c6e6845f08ce0ddc9228dc486ef11949238dc71ba224940968d050732043c22f846706ee376c323830905be46dc2fa437786ee3a2400491bc86ef107429581b700de09f402990a706ee085410890b50e7637246e18675216e4f24087812b237e01746e08dcf004e05ec0c0817f1b7e375c6e680c308ce117c18b90051a0e0cd401253c9924a36fc0bd9287815237028f9c52b065610741be453ba3e64faa29ac53b0a69) (ReplayFast.packedGroup 6 0x5ec0e383db1ba60acc6ed82371e023714029806d089a02c4010801f225a1a2c84e877f018e4a942e08dc70b0a463a0e3c4951ba20acc6ed8f011b8a030c6df806d018a113401085230a4e0e146ec902b070e3a2c1db83bb1bae373c6ea81c71a09031e0618dbf02f601b42268f011b8a014c3468757092a37441598ddb018a008431a80c70a46149c1c28dd920560e1c1db8dd720363752063cf011b8a014c0618dbf00da1134896909d092a37441ed8dd3046e08c46e680c7018a02c401092a51b8e0c24167814f09220fa42cc951a892b0acc6ed82371e0237140618dbf00da1134295841d092a37040bd873924c10f6e1598ddb046e3c046e280c31b7e113420c83db1ba214ac24a8dc102f6135a24ac0a31a8e0e449818d0487b7125431a82b31bb610647808dc500a6030c6df806d018a11348158dd7030e0f6a24ac2b31bb610641188dcd1e02371402980c31b7e01b4062844d016212546e8902b0612375c1678187212e490a24ac2b31bb63c046e2852b0a690ace24a85cb0186031406382311b9a153c1598dd30a4646bc29a8dd08567164c2cb82b30be9153e24a85c88a6b08dc7808dc5018636fc226841509ae05ec6e080a31a8e0e4432a8d0489af491ca424495846237347808dc500a6030c6df806d018e031422680210c6a190c32385f51bae061c8e48dd3082e0f6e249912d0efa135a11bc2311b9a3c046e28053018636fc03680c7018a113401082fd1bb208dc6e89011070e0ecc1db83bb1b9e3754682802f042a372c6e4831701520c1c6e0817b24de071c3358dd70f0e191ca974237846237347808dc500a6030c6df806d089a02c401082371bb614ac9ff841d1b92029405480ad1a0a37046ea817b1b9644b43458663232a0c5c84e877f1ba60b3c183814f0c6a12442e0858507d108de7808dc505fa37641188dcd018e031429a82371b8e172c06280c70a6a52ec2e342378042030c06280c71e02371417e8dd90a6a1b7c1188dcd00a636fc036844d04520acc2fa92dd0c8e375c0c3912d0d1a1df43a182372392374a159c64325b908de0c3832f09260f6c2c285cd0c6a135a118c6cb213a16240618dbf05da3c046e280c7018a007c1188523235e14d46e88dd905fa08dc1598dc6846f061422680b1004206dc16892a52172053c20a86c70922374c85d83e90b0a08da17ec2170432372415bc0a51a090ace2a78595270508c6365909d0b12030c6df818505da3c046e280c7018a02c4010801f0dbe08c46e98c3d0a9e0fa46e384912ab508c601085891c46030c6df806d089a06147808dc500a6031406386df0d161b843658719213a0bb4058801f19e21f542a785cd1b8e18d432081b705a20bf411885f50db6053c15b82b309ea16a424a47d580a6161423385f50b2a1f52711c589018636fc036844d030a3c046e280530042031406386df0d1a1d0c365909d05da02c400f8dd71c46374c249924305a2371c2a785950b0a17d41ed832f08d23742711cdbf1d0e30f602985850b2e1f5661e8dc68dbf1b7c6eb841b082e37446e991c92a351b7e2328dd11c4610546e946cb8b12030c6df81851e023714029806d018e031422680210ce244b436f8dd70d96103c2328dd08d97008406280c70b1219c40618dbf030a01b42268f011b8a014c89686df1bae1b2c176801f1baa02b40538dc91a0a08543ea8dd1082a374c71185232172371c2cb854e9c47171c2e585930c8217d23ead1af262a0e1236fc411083637546e880ad235e0e1498a8dc88b13376c0618dbf030a3c046e2805300da11342c4910f225a42dc3be90b502161b7c6e891f31d12373c1c39373214d1b7e0618dbf030a00842328dd70c6e1f547118491092637546e98385086240a22c4c6171bb6030c6df818505da3c046e2805300da031c062844d0162008400f85f509fa153c6e381b705a21b7c11b85891ba6443c896909d029e12441f4510f818a030c20f841d1bae40ac6e846df80da113405886df21764274342814f083a10642488dd1204e374a2a7c2e7048d151e2a3854f0be911362268f01803e0812226c0b1004200646e2827d04f609bc13a8ddb1b9a37246e395351baa02a40528dc11a0a5624167943905c236fc958825d1b8648642e485c7005a08446eb864309ce3c04063844d1b7a0fa408b8dd3221e4d549214f018a46025c2fa91af0a6a37446ec83951e0249546e983eb24714ac66e282751b8e09ec6e6958905c2008400c943904fa376c00f85952562375c225933b08ce0332958cdc504ea371c13e8ddb0b2e374c13d8dcd2b120b846df82cf04de37240548dc12a6a375404b80930162139c249924325621aaaac4cdc504de372413d8dcd04ea371c00f824105220c02a5dc6430b2a17d28e4c5931d0d442e6e5910b1b81346e9008d050756138c20891c91bb20ecc6e793d31a3619ac33a87770eae133c895849107d640a28e4d1c92976018c6e1821920e237128e4c4112335346e0c581871b7a36fc68d909f821e249268dc02f09c610447f841c7809e138c20887870e9a44acac083eb2052124404c41c597c2375c0e384e31bb6070c6e3827900de104c011838528a20e1c1dd8dcf1a0a013c8e48d1b088e07142348dbd1aa2062c84f93d2a393104c2108dd31d4a56042c4832d2391561e0c08472ab0b104cac1c0ad1ba955fe10a805eaabf))))) (q (q (q (ReplayFast.packedGroup 6 0x81a083c6470dde36fc08382cf0611055607e843322de15342a58dd1082a374c7ae8470818f045c04a8097000e1f146e68647228a0c2418582cf018e1bbc6df810709c21bd48b786bd0a4652da083c09525e612448828102818f191c00382df018e374c20a8dd1020e128c9794107897a45bc8dc91ae818f4b6425e92c6800f00840038dd1020e36fc06480cb018e107420d8415081e376c6eb8dd31baa12ac1f483e10b2617d4320843325b1031e0638dbd089a02c40e38ddb02aa07ac6ea8d47014e37046828117258907ae0f582311b8107ae0038dd11e0237141c881c71bb607ac6eb80a91b920acc0518d0528c6148c0638dbd089a01440aa9169031245bc6e642b39e0237141188dc1014602a468282151b9108c60e38ddb02aa031c6de844d016255020e3c0071ba2031c6de81c71b9202b46ea82311b82355c15b4231aaba071e0038dd11e02371429580c71b7a11349ff81c702fa370405180ab1a0a461c6ea41eda45e475a0f5c1eb1b8a031c00384c7020e36fc065801f256608220f5c0c71b7a07b415a81eb1b9907b60038dd103da376c29580c71b7a062c22680b1215a19620f5c1eb1b9207b426381071b7e031c6de844d0162372c18b9213060e371c9de806f03162a846c941ed83d637240aa81ed250d05560838dbf0042007c0aa41ed83d637240638dbd031611340588d93022e0ada0f5c0c71b7a062c22680b103d634140518dc10462376c0f681191b2507b600f806f00e2371c6e981ed04bb165c1234231818e36f40c580071ba2113429593ff038d07b60838dbf018e36f405882cf05c2373415a94110e2e0bea0f5c0c71b7a062c0038dd1020e36fc2268021003e08540e3852b1bb607ac0aac06f00e2371c6e98597048e05541f441eb818e36f4226818b016235446c941c78e72520c1be4107818e05042f5800728f104161859144800f041c68281050a46001c0638dbd089a00847808dc5056a37346e581c702fa060c07f8dc11b7e0c6406480cb242602a46e38dc9036e08540ff909b0cd608c403141c7818e36f40038f011b8a372c15a8dcd020e34140e381050a4601442268021003207ac6e48317060e0c0431a8613287207b410c82111bb2370c29b853d0bea376c0658dbf00da1a2c3bf85c10b0a09720f6c0210032031c6de8007056a373422681050a46071c6e581eb1b920c5c1809439254a371c909933883d7031c6de80071b960ad46e681071a0a0414291844d016208540f583191b82045c8a393ca83d704140f585450a92031c6de8007056a37340108019003e0aca0f5c44d038e041429181071a0a08549528dc7018e36f400382b51b9a376c0f681eb00da0c2ca9341eb83da0a3c006929f0de1041e082838103d6031c0108107202e112c23741c7818e36f40e38d052ada071c68280c71b7a54fc05381071baa10446eb41eb818e55ba0e3c0c703d635440e342b3a6760c020f5c105003e08146e28219042a37646e4853d2b0a376a0e3c1eb012a041429180c71b7a11340588063218e404c9e58dc50a86071a0f5c095018e36f405890d0820b031c6de80b100420e140f58dd5077234146a88105012a431c8418494820b00841c281eb1baa0ee468280c71b7a04140be8d471b8107ae0108385070e031c6de844d08420f6c6eb81eb1a0a3544159809502fa06240c18dc11b9a36fc0548dc91126371c26b83b31b9e4f4c33a8757084e0fac91f8ea48a6b00bc8a984271ba60fac91f44d79a0a0e1c6788cf31bb252f411086730cea1bcc3ab948b051619dc21342b38042031c0f58d051aa20e141c38dbd0162431c0829013082619c46ed82b327a6018c6e28dcf043246946ec41eb80420e141c380c71b7a02c405183b52ada37046e7817d09d2431c35080a50eae1e046e481eb2b010f6e0108385070e031c6de8051089a062c20881051a0a028cab68dc1255a406a082c021070a0e1c0638dbd089a02c408290c71b26404c0019400820b031c6a84007800e37548df83db1b92008426b83850a46031c2268d51020a404c33894b71b8a150c6ec83af29790f6eac180078042135c1c28523018e36f422685351bae153c6828547020a35441d58dc90d3e404c1ed907b0ce2371402e80070405153e051956b020d151e063844d020a1a7c8098d5120f60eac33886630a9e371229ac02109ae0e14291844b018e36f422680b10316104432c806d215a36fc6e280c90a8d135e063838709ae404c33885891a0a14d46e283db1b9212546ea8d510cc74f4ca5e8dcf0cab51446ec4495876e0ec46a88dd92212373a159c01f08260aca1edc01f07b6125229ac5891a0a135c80986710d3e41ec29a458989ae1a843ab838701460ee41da8dc11baa373c27495812abe54ea29ac387018e113429a82191bb20edc1d98d512af6375229ac53500bd153e10a957f0a6b001c0fe44d7818e36f426b817d1b82028c6828105818e36f40588d510209135e0638dbd0162042224ac0c71b7a11340588021015a02940548dd51a0a370408b817d020242a4809806d000619c46df805d0192032c1c383ad202237621edd585056734f46ed42378fb23732118c3872022071e1d78dd8818f030c6df84951ba2031c0c3951e818f031c6e08d470566376c0548dc9082608dc1188dcd1e0237140618dbf00da071c0f640c78566376c88780c31b7e) (ReplayFast.packedGroup 6 0x119494b8dd703d6003c682804f0a46346c6e9823703ee07ec4ec42b783d61cc40aa80a9015a37540078d05000e0e542078e8928320dec6ed8dd30a46472c6e382750d0e0ddc8d9424383d61cc40aa80ad1baa003c682820b0a4649142308dd12aaa446a0f5c00f1a0a05540f58dc50cd602b46ea83ab089a54aa0f5c7610cd605540548dc1015a37540078d0503d608641088dd91b86372c1d5812309d249bc9e9848b004e373c22792e31b8e452c13a8dd1081e0ddc34341eb82aa02a46e080ad1baa003c68283ab0246018a0aac00f1a0a37241218dc5042a05546e8846108d211946eb81eb0cd61d34aa48dd9056e375420883ab2a890ade0078d05000e02ac6e0812300c6525c02d82b71b86009c1c1906283d737241218dc504de003c682821505820eac1d78dd51a8e37640f58dc1056e1af4091852327950b060aa8dd108ca375c0078d051b92090c6e283db0d761d440f595471ba907ae3bb81551ba211946eb8dc904863714137800f1a0a085402780ab1b82048c0c084e5046e06846e9830b061a3734183863509aa134420f81eb0922376c90085c3204d05566e482431b8a09bc0078d05042a0b0433587312136491c216815503fe00541bc442d801e001c057913b1b950b060078d051b92090c6e28215000e043408791bd00c5090e003810d0486374423084692489090e0878dc9001e3414121866b292e54aa121c10f1b92003c68280070e62372c89d91b720e602bca0c8dc31ba6086ca4b82430a460dec97a841d1b9e376c8b282c10b2e371a1dcc02f0742017a147c17d1b810916003810f01fe445a0aac52b0a5205546ed421d89460562100d48720e609a20f6c39500bd0716aa68dc0801f07b40078dd9014e37540e28dd10726103c291824483db07146e8800f1bb2082c6e280a5014e0bf46e48dd50a8e07b20e2c1c508e6370c10083b91b8908060078dd90402376c0528dc9014e37542398dc3043a028c6e0842d0eaa1bcc3ec8dcd038a09bc877828f0516371c18582492a8640dc1838301070a0b74a354473838a003c6ec80a51b92029c6ea80a31b8200f48388dc500a609bc10b842d09ae36f40be953f240201a46e9810f081a4ab2216c1c5001e37640538dd5014637042168385070e4d7480d9520885b0cc419c8dcf1ba60e7c88a41c58402376c0528dc9001e37642a68dc5042e029c6ea80a31b82135c6de84e9038908060078dd90402148c2938dc5085a41c46e1442d801e376410085251ba2149c6e28523077326c41034201aa3a08046e8800f1bb20e4c20e8245814637049e495188403003c6ec8201014a372410b821d1b8a370c0dd9488840308046e28d8f04090806abe80a31b8209146eb8181077237340528dc904021f621dcc41f001e37640518dc1219a54ea122c6cf001e3764abe80a31b8202946e482010fb2135c6e68dbd048a104c6ea83b90a9d080602980070de21bb436491d503fe49646e981b11b860ce401e802483db09bc20783930a5210ac3a890b50d9246220e2c1c5014637040be826f00a6003c6ec83a908e6375c9ae854e838b028c6e0817d04de014c0078dd901220ea408c8200801f029c6ea84d71b7a07146ed800f1ba20eec29e91932402008c2ba8dd31a7a375c8458dc4801f02946e494a5014e37540518dc109ae36f4207817d02320e440f6800f1ae507160528dc9294a029c6ea80a31b82135c6de817d00a2104c0e28dd102324ab4a8c41ed82320e4424a41c5814e375420985b1014a3724a5280a31b82135c6de817d077607146e2842d00de01c40368dc71ba636fc90085232ab2373482381ec885b0eec26b8dbd085a153c6eb442d814e375420984d71b7a01440528dc9294a028c6e0817d0d1a1e042d881c51b8a139c21483eb0a9210b46e94549814a37240538dd509ae36f405186831b8107160538dd50a8607141044547814613a46e044d79b96001c899449582fa212a121d0711b8619cc379866b0db2001c24a8dcd09ae36f489d824302fe370226bc66b0db212546e690711b8619cc37981890487090c103820d2aa6371c6a3911f1b8112568388dc3040e08340d890f91b8d1136016926f00be370410d955c87b7085400390c900c6043c0868d5086fb36f40c49084856f0e641d28dd11d16373a0aac37d1bb214f46e88523014e34140568dc901564b6c6e2821504de370409182b700c6518c33981550de60a3c6eb830b061a45146e6437d814e34140568dc91bb2372c05592db1b8a08546e085cb0c6a0adc09180630ce61bcc1be83b7077a37446e787d91b9a45bc6eb815503021394ab2437d9406160444a82c3027227c44e080fd13a60c3414b82ad0c163ac217dce1f1b7d0ade1d283991b9e3744159c3312349090e027820d20e2371c6e1806f04ee00b4850423783023932118c3b11b9e00bc1db8dd9070e108405684311a8e37249c5805f1b82161433586730e7a1bcc2b9823683d7107c6ed80ad1b92105c6e983b11b9e00bc1c3805f0ce21af43358095015610c46e0938b024613942c285970342371c185830d22b637320aac41b1ba20edcab94107818e375c6e08d05022e03f409c84e51131031e0568dc11a0a37240638dc5020e37341868d05022e025c12190731bb2370c29f910d041a54ca083cdc11a0a031c6e2864702aa041c96c8dd3082a37440e3c54d17c2)) (q (ReplayFast.packedGroup 6 0x3b62294c073049a379a019c029006600d46bb452595ee0d5c57c43e9896a0fa420544d78c26193226ac3010c99134605a8690894b01c472a4495809e085413790a088e719842ed8518818303049b7444d9b1a53c41a3442d817a05621edc5a1249e09a2007c00f07b615ac2b243db8ac233721bec1d905160ac21bdc37b06fa35841088f2e86fb086c1078d5e86f73c8c6ae82151e410de601e806886ef08f413442fd8b4a1d1217dc5fd1fe50b061ab92cc856f176c7f4428f84520b52145d1210a3909160d584f28487008400e80f481af090c06b80d9127d090e4bf80d5163108c64cf80d51679088662d85ab1949080e2ce83e883ff13f42bc41fd8b5e4e820fdc2590dd20aaa0fbd007284907ae17b9442838f28cc66141c5847a16820ddc3dd0b41060e31585fb1fd905566aa8efb04223bc2083c411031a1e1a080c40b002312d4813400fa5d2385c6234007801e37140aa8dbd000e41cc6e195512ac1003e6e58155001e0044003827b1b9a09bc6e48317018f04e41624011800e02a46e4826d1b8e09cc6ed826f1b8a025c0078d050022552c3354011815237240088dd1000e09bc6e295312a550046003826d1b8e09cc6ed826f1fca3712003c155001e34140038011018e351c20884130306375c6ed8dc506fa372c4ca8dcc802306ec6e4800f1a0a08540088dc4818f001c00781bb015e031c6e98dc1020237440aa8dbd1a0a071c6e281c50cd61a5c84d81eb086a08c40838dda83d74804291953d0205031e0aa8dbd001e106420b80c6838b37040e38dc502aa36f40078d05022e06ec0578dc9000e04046e8805b038a00146e78ff90a4655d4a5b41c7aa5605546de800f1a0a045c0dd8dc9292e19ac33986d90de6071c6e3911f03fa37320e3c6730de619ac39e81bb1b92001c0808dd1041a3f942918ddb26f20a2c3ec830b0492373418392bb0c6a16142dc401183763724003800f1a0a00449f541bb800e04046e8809502aa36f40078d05015a02a4ac28dd51b82376c2088183022e375c6e28dcb2a9e373477382b505fa376429e85cb0272467c27488c2830704046e884110826375c0e38dda820305546de800f081e107420d8dd51a8e031e6ed80c71bad00460dd800f1a0a081c0088dc904423764928853f2ad23742008c0ad2b0a37546ed840f0a9a3742003c1011b8a001c0aa8dbd001e341410590731b86086c10f8dc91bb202b405485431baa37046ab8dd0800f00440aa8dbd001e3414003810f022e442a003c1551b7a07ec14781fb056e19ac36c81551b7a060c6df8011020237140f581f71b92003c682800703fe371c0fe952a83ff387c0d3921283fb06d487c41fb802204046e281eb001e34140278243214107ae003806f00e201b46e38dd31b7e0b84252815c820300440aa8dbd001e341400381010406370c0d982c10cd619c436c86bd1b9609140fd8dc921f2371c0f5830b063237040be90c5203e057c03682fa83d7003c68282031b8606cc0088101058219ac84d81fd048a1b640fd8dc921f2371c0ff81551b7a07ac9099277030636fa122c1551b7a080c6e181b302020b04335909b03fa372c008800f1a0a013c08b82451b821e1c18c81ea8583080c6e1800f1a0a00b408081551aa2016a101c155001e34146a8810103f63724160830b0cde04040078d0500b60adc0018202858307ec6e48101002205546de800f1a0a07ac101818b02fa375c6e08d47056e19d43ab82c11ba2461c8a28dda858305546de817d1b82351c0c58dd7030636fc080800f1a0a001c22e82c106ee14d46e7437780960cc4012846320090b060aa8dbd02fa37046a3800f0756341215bc1551b7a05f46e08d47001e45ac682420383f637240aa8dbd001e417468241fb820200446e5831703d607de0aa8dbd015237040be800f1a0a013c9554101802205546de800f1a0a013c10a8dc91b9602b405483171baa370408b817d03d61e1c3358101000a364a0f5c06f00da54a2080c00f23a23412008c1551b7a003c682804f1b9a06240088dc9015a02a46ea8dc1022e07ac6e282b51dce08648d38dd90202370a0f5c0111b9237340078d0520e6370c01681551b7a02a46e08117015a37540c4804f290e371ca9b90c923a100460078d050022086c10a81fb1b8606ec6e24011801e341402781551b7a37340c481f7216e1b2434d81eb1b8a0ad41018011247907ae0078d0503d6090e016952a83d705546de8dcd0312003c682804f03ee1e1c33581c51b9e001c850954d1b82351c83981eb1b8507160078d05005e07120fbcdcd02aa36f4003806f00e2000c0068dc71ba607dc6e181bd28ea373c0fd81c50cd6426c10190731b89080e15a81fc83f7003c68282152acd07160078d05000e0ee402d8d47038907de0aa8dbd1b9a003c682821b2ac6371415a87fe83d7003c682821b00be54c46e883ad0ca904060808787216e42a433586c9000a00449e9805d0406373c1ca85231d163742080c0ad1baa05546de800f1a0a01bc0058dc702024b8c8098dcf0ce24f4a0aac00f1a0a05540548dc1024607aa0fac4e709a907ae0f58dc50416185c12141eb82aa02a46e082b71ba211946eb8181015a375420884e9001e34141d5929703d6013c0fb81fb070227fc5ac884f03e907ee5158b8510e607d60fa878683ef05540548dc1015a375415b8dd109d2) (ReplayFast.packedGroup 6 0x15745af82c1053a182c83e4c3b8c92310461d90e58c0619da86cc6490ced43162d58c3e923308f49fd81c48c93189c62486490c523112324d0c509ba431432490bf088e1854978864d24020e1419e8918a1a344d42fa50cf854a03d2866c5c327f9431e26d90bea18b18ac61a50bf8b8648ba85cc4dd262519263168bac8b1b137423744d78c26135c32482ed0b620b542f1858ca16f15f494e4fef8c563fba68ac2e102b5151e2a38d1484fb09f49814e798b5642b2735c0d520cd34a673c8d29042239aa69dcd3b041e34e2720c1210236390269fc37b1a7e048c08c94b9041e34ea859c40f06e942c624883e09ebf0bbc7af8fd8a15b18ac3304e47852e391a854c4f706f9429e8bd9492a01316ac27b90089ac317cc6b0509b89fa170c9af5097847e0baa7eac5f505c652721c9c3931b764f8c7ea50318c0618144ee4db78be217b42f992450aad0e4e81883931b6d422e38393d88bbb177415685df0bca47f27ebc5631fad41de85982be96e30fbc3db436fa4520dbc5b84aa7954e45e26f5cdeb20ed4216842816502c6398a842c00702c2382a6f5d50902ce05846f550839c5a059c7a4507ba0f62dae5b58c3f0ae228e283dcc47297e291a831c649061137de03580711bed129e2539272846f139c11b45bfa09e548c20982730b7d41761438abea0b310341f7842521da01f282bc2f917513b7668d845a9bc7057c96345359bc614d46f283f31db92d5e6048b571829351601881651a89413e209842aa08f010c0f45037835602ba815d3ab191d409e5f2896b032e30e280fc1b704ea08ca80ec5050476167280ac11b22b1404e31b88789ff308f41334d818bfa037c9574bf5a0022fd24afc06d220d08de20682372291255e16f8d80928b255c4a2895e9ec33d84708824d1ecd3b6627b81d91db13fb628185051a353fa654889cd14b7075c0ec8a5a9fcb00fc1b64fcd81ae222c06f88bc9e5f104c88e4f2382f212dc0ae4f01a02a453202dc02b023a016a77ec06f04da42da77dc9d913c611e44eb473d8e7a33ba778c5ad0b562a4a773c1d9250a158ca054ed98ac61472762c6070992414a758c2ef0d0f1a1c1884a8b82921d149d584e515161bda56fc62b0c5a2b7a576c2ef232e533256ccaed126a052456c4e899b863bf4a664e55825606ba728c5f911b1393684a904f1b851c36177870d1b85391e3029066963b17dc94c454985e21522587cb1d08f22c3a722c6030ace1872711cc4d192d385e27d83469bcf0b1c09d4d8d8c0a0bbc14e8eb3055a1bdc38086f90e0643043e1871f288a524486c8311061e09bc82c80b90232363486345d98eea1dcc38a87df0bb1376e17794e68fa710343e94dd99a5a046c7224dd78042007407c4dd5976616ac5e94dd3870a36726e8c2c91ca11d160a480df0e8929d60a48a7521ad15260a4854892d340a4939847092872b0c4a180df1689255e4a2895692ab0edc8c9494592aa25a417c89449b9f0fbc206905e9b9b052406a93a502d12b1656c87af1589372e20f827303023faa5c6c2ef1719372631682ef066d17662ec93289b8f111c2374dc58c064672118c2311211370e17794909b834df459e495585e20bbc4aa48b183b222c26dfc0df1d89312e2408c4a964f333423d8c9a92772c9c49d819715dd1d169d287449b7b2efc4ae80df15c5364e99286b09b1f2e4c2d28b9c9b1b42c434f4d7391fa1694483427784f609dc7bb491392262ffa6b7cccd261e267a6b0c5ed08e1355e20f86e29aa305849154ba7a75a324a5a8cb51174d1a76a4882d5229a1a7485c4d478bda17ccab84d3d85f24d5a68dc0ed01e60092682c17b1add0e4e1c9951299e715b48e64cf180de534a661c2151c8d105620a928887b30fb41ec4245886a09122a9c4fd0aa530f60939086984f00a402f4beb822a50ba5f0c161282905c60b8842c95f301aca474af78c4e4e72575c62727e12a861c492d0916316944584a3386724f922eec5fb0bb9070e0e19446916b16a445a48d58b4a2352515c4b127111e8e2d287a29407079488181e893ff1304259815893e3011c83149c1896603da4d8c24d2965087605e8175043926562cb902e9187230c1cc8391071636c2461c8c3074a0e746da48c39f9a0eac6d648c1a4fe3ed244cca190ada323244ac7070575224e29e85c6909f069c193484b832e499a3ffc0f306c6116a3ecd1b908e11f5630b838126e11f161c08617088a11aa3ccc4f7068d1d560e091d28e8b037c0b4451b8a3644843654743996e05244d0473d99ca16cc6744739841e4072397c61708e11c660ea81d716651c5e2e191c28deb17e42fd8c268de3031415346ef8b96166a376c06f219d1ba6a82833a8dbf11c405d8be68db707bc81a46cf85fe170c82446cb85320aba364d3c324111b1e7988ec1022e360a348c60d24051a1e82b82ba8d07181433bc5f721c919be17f83208cc707347eb465983b216e2147d1b50b3a0bb414746558f320d1a213c40f084d190601a835b0e5e01ea2dcc5fd0d8218cc3c787010b7117062d681dd0f161be42dcd4f30a3513d627a85d5234616722c4d003058d16064608c2d069e31422bac40f1aad15ce0be819c8acb191c25e93f88ac3047c8ba454f85322faa2a5c55f0c0642fa190c321063f02a418f4549a0d20b5e3ed870f0eda2bac16b45479b620fbc6d745359bc6))) (q (q (ReplayFast.packedGroup 6 0x2d220e3ca450ae2071c4f7889908f24e5c516856d197932a6315862910b6157c6544deda99237b46fa8ee0a18b18b431489ea95b311e45dd4ad18c0a2b42562d38b22ca0f224fbcad9158927d64fa855f0ada27da5bacb8508f22dd2669cc8521d52a1e30c8cd3150e4312857c02117af11245f34a1da37211b24fec357244d27be4f7855d17ae1f442d884c70fa927be5a88a1d0ada27f44f782ef13c92f5e2fb860120de2876857856d16a1071e0e38479143927be4f7856d17ad32cea0484b3196533ee3808cfb0c6544762ae844507021ffc57dc6891b6e042c57d511b8c525022522c6270c52291466d4ab195622dca88bc0a104d543b614b950ea1b7027413345718ae22d8630c8b609f9f1f247ef930505ee36d627283368ae315c425c8db49f6b48dc5f14db5890651226d6c489090623da1c6cfcf071a36b41cf8db48737436c6d3839b1f693116300863a8ae315c4616943f0ae231145af90ed052e1924a8793590b4e441e25d8c228ae315c48835115869a31a236dc29703ba4edc5058a771e061bdc2d884c701fa1c0c36d8bf4a21f0a440d68322a21b019c6bf510b99c6169c6374ceb8c4e18a46754a9ba9c62a6c644510996122cec1ea8b22a20f11f450d5105a1ea159c87cccc508f2325287ad0f514353f6e7ed89b4a1eb11e451750ef8b4e0f549d450eb91ea11e447450e58b561e9a669c47921ca334a4facc050ace27d2872c56714292f463168bd0a18b28a42b38cbaa04f12dc8dd95069f5f0d8c1e6803b08b5303613f8c4c943b28742b68c9293fb27f42b68c0c989b098c82382669133313444c4f69a1aa483c87a4eb3898631ca713c4c9096e329266dc6270c52336a5e8c62917a137eea628dc18702154260fcc8f08f232fa5b0d07b16c12eb62248afa96c32d7c0b48b610f761be461f8aff052e0aac0ec8a0485af0be49bb84c902920b5a563c229039a4602284c509188d274e264863c92d713249334509a0f6142237ac2f90292229c28987b08a1325ac2848169175a2d7c62482f916c21eec387949109661bd24b5c4c10a11229e0a48f688deb25ac0a48c348a13311c6168509175a3ebc61f8b5f053a0be44538dc11bf625ac2b680df212a120475986f70e06430437a48a7975a14247d78b5f053a18044b58aff01be419a284cc2d096e142237ac69d288914265d68faf13a60be414e8c3f0dea1924563855d001e370461a843b1c4e142428988a6958f3ebca3b84c3183d274e61f8bad1f5e2b1c67989d29f5f05a46244f698f9243043d74f1b9dfe1eea713c6090f4e18f438287db098e0aec15e863b03de03f42d88bf496c3187486e860516c134661339005208d30ee2fc8f049513157c872454b852e152a367c345019e47e20b5c16b09390b4e30a91e282d32d7c1698a8918761a4468c8c3f12d6236c7b48c39032a2bfc06a90e70dfe1acc0b49003096642dc2ae8c35140a05244768bad0d9e311261dcc3b0c92311c78d8b5e9887171c3254a018f121e845004c3b85a612fc60f4a8997ca2a2494e855d05a6192461f8aff140a30ec32c4c29868a47e2544caff1a3225ac6238c3f1c4e0b4c83d94d91512409c61c90c5185243346218b5f0c063ebc75350c59efa2812813c649246e30ec33b4faf839a43a413f92d49c4f389c5f24e29888a2bea713cd191ed20b4c4b58bad204e389c2598c349c4f05243868b5e987712fc61d4c1fa18a30ec60f4d1989820b4a68bd0eb1a2e0fbc1f68e269a2f3ebc1f98e288a8f151c68c83ed07e6345a875ce2b1f720fc47d850d99c5a00a4875507d9e1e0da27ebd13104c53da625c82d29db346e40ac82a528652d768908ed896b7075c97d82870f261b5c7eb42d3985a0b4c37a864916b630fc4b58aff01be3da45ae8c29187612d48668c35188610ec9e38b5e9ed3037c3248661207642545af4b5b96b619242618c3f18762bfc801855d0cb22812620c50328d52d6e6238c410976311c25890d30b62136c5ad8c3b1846160461a9231188642fc62283d524692d6e3248c1f16b6431478dd07b0d05388689a91e4988311e461c4c3b8b56308a614c5a518892d762d68a8891b3064c06a927c85a70b4c25a8c2d05a613745ae8ffb16ba30a4783931311b210dc1b282d3063212dc07b8e21187130a65ae82d309ba183426a4b5d985a23649ac8c4691b312c416948bb83b213dc14b93c526851a4e06c93c285a730b434988bb05a612eca328c388d2730b41698bad186a130c5f28aff12d6037c0a48e4d16bd038e353869301c522ee6168c4705a612ec9ac42d385a6308a427c291109d0b4e1698c3486df031408642d3987e0b4c45d8c2d16ba0dba45dcc2918890dbe1ab83d5117651bc1b742d3984630b46148c730dea19245d68c3f186a311462384f907aa10ec1ab88d9162e4c6430d82d2985f01cc0bc4c29985e30a485b860d1ed213f4254867f0be930be61792730e2e42dc614cc290b06154481487169853308c00790c51852003c86286f5187e0d5c32494e9188530be6178c3b09fa1c5c814907c9877308c6168c41185f30bc30984fd0b861c5c81494d6985f308c00790c5187630a66148c2f0c06436261dc579001e0d9461d83571e3630d45d68c47029243b64b58479097a30e261dd0c5001e30ea83ec60d0b8649149c04c41986a1bd421d8bad187e310c27b8649253a) (ReplayFast.packedGroup 6 0x22fc28a83451ca121f62d288a2891316a413d8487091216a403084b90c522e0c5ac85a51ca219dc1a286030a2a2e122d4c62900c21814440889712da27ac30e87bb10fa16a47d7487d8c0a018430e87bb0df221f445293ed113d22be30288a38c5219da44bc8810c52018458884bf0d0616a42d388a2910327ac030896d110212e445e86050c3a1eec37c90952466220e31485a50d0522064b6861913d61814030861d0f761be4440888311de4fb445b48818c0a18743dd81af0c320b2431488af097e1a0c2d3888111662374753819721d2225c0e68f24915f22bc6a384bf119d25b64f586050c5201842408979162218743dd86f909761a0c2d3896d21ce2c02588c4b912f3121c24089eb0c0a018463e897918962c4263ec48713d6181431480610c3a1eec37c84bf0d06169c58190e712dd312e14b8e6a93d701844f584c30c5237dc34148b788f222da4f5c60500c218743de84c1097a121c24085f70986312c2d390ad096e31f24d9c04703c51e869da806113663f34a1287a0936726cc7af89ea83e307c46ab51058982325a871c1d9276942862618b6ca08721a48ee87fa9f9b18149da8665041e51127d7cee511dd3c96792827f041e098ca438f309f3f08547cf4a4da7ce545c0eb8a4c9e5f48a45c94e1ba0724dea06bcfcd01ae23ba361c06118e61a0a0f0c6c303c137de2d388e297fb169c5b648d1a1ce2cea334c66926fe23445fe4d478bfa540a684c6190a110ade2e982b683eb10440fa4ceb80da37da659c2dd1a8d32a62fe90e297af0b84a6e42578bfa095a39cc26f0e7111ce2fc8472889b182c2264b4f809e4282366c0530d99129602a84a4964309cc7974779830e1de2566c5ad16410bf631482fc856f18bc15b452984fe14a2268c12109a12aee0c091a083eb06040fa4ab18bfa4f12539c40f2319067e0c0819e946718b482149618c2228ca3d0c2ef14e519a64b088870332261a30dc33500920db22c8c617070211145f344ff89fe51aa2b8c68317051556010838317ad14561c08617088a1b7c8fc450b85fe310a210cbd90abe2f4a1fcc9ed0ada2f4a030c06107f213042aa43f9897a01821dfc4bf18e509ee5bc8481119509e6647856d1435070e26d919f063213ca030d20b00c212e465e81c30ada247c5208a1b0c52169487641c3997a0a5c0308c8f19ae2644314950f097631ca030c619241a155403084bf0c32408c6399153038e0a5c30294c30bee070c2af8cc519c621cc243862909f2540c33094550cd21c1481d84b301a2036c9da8cab03a609e20e1c619204631cc0e382970c0a17dc6688cbf19ae21bc27d8e1b090e18a4a8186610f925154382903b0f4212cc06880db276a32941ea84410b16164429381b522e101862aa84bf18e615542b881c3197a0184675932f092d018614b86050ada17dc330945520764ed42858669123e15c4067843908b615740308faf0ada035430b8381226611c4085889c84f30f542209319246a45c413c92b6838715542b88cbf090e447447e406180c253d40e1861b00c214541fc85710bee29fc0e38615088a12cc14b8ca9209a1e9c0678c430e0a47e417683b1057a03f423840618a2a12fc90581c300c224bc4a8899b22362642030c51500c212cc24b4061838632f430d93a30a2a15c42fb87a70cc25154382903b276a033c25980d501b60a5c0508421088a0e048fc872f01560d141df80fd26a6441415f82bd1a1234440e9827b00c114562b88515085e1552522cacd08f22b2a28ad14703864e8c21085150c52452a4fecb890e9711e45bc43f987f212fc4fe43f993fa070c5228a7f084217dc3e5874b1562295c584893f00ee0fe425991089563070c53f85f7148a1f2c3a589fd08422ac4a2a80cf096630a453f85f7220a32cc55d8a93169e2a92882cc6922ca2642558ca7f0f961d2c2108a6912a22db45ce807707f20f542598b7e93fb29148ad45158bee27f428a8a5716122ccc8ac8b188a2b17dc31987010f961d7414b93b5220a077428a892f27322a7a4fecb930bee29a4558895113fa2db28b2d2271565456e65e8619241a0a5c0e18a7f220a15b4a0489b4a2b327f449f41c38ae210d40e15153923e159c4cb41c7838e2782882cc8f2a1e264265ecb9307ef15b44f041c38386155422283f70c2a32f4ab8910487ef15c430c85c907ee272a882c0ad0142099a65ec2ff015602b41914555983e15b487a43f78702185c2ae92d70aaa17bc92241c3997a12e465e84bf197a070c21091050c32408c63985f70c2a12cc65486610f9640ec3a591530abe2e446718b9919564ed41ea851507ed454e2fb87a70e3e32fc604899120aa0bb462151338aba36dc97051058386184c65e8571088a0e04056911d01422f9c97c826a997b070c2108571226610bc8828571265e307c65e85a52297325c23c8cc8a26744cc8a3c4350ae144ce0e184210c3215c44e58c73265e32f2898c5c721a5447e5c1847916e532f630d85710bee125c60f8cbd223e44b6a2b8b2aa23f198481d9455052e4ed42858669087211449df8bf312fe32242639346997b2ac423c8b888ec7323423c8cbc838f159c5cc41c3a98a15c40e1855d088a185c1c085c90ec5070e2b884310ae210d42b883810aba071c2e48555060e070c10250eb827e02ec09e4df5852e2d2a4f7c6050c062e3a44cd0d5276a)) (q (ReplayFast.packedGroup 6 0x2f1a882c5b105f941760b48397870a0e5a828cfdd26a611ba804c077157d36667ad8d87041e3662665c09b013a04e2609cccb1825336682e8c1498d731ac65383d519b13fde2ae85532989280650092909fa740148d64fd189fa184c2e18faf0e2e40a42ad4ef19de228e27e6c1d728e52dd65ba86769f6731bc2d58cd09f6313f42e193671f5f170ca4394de9f37083c15d4f9783ae33b27b8c5ab18a13cbe1ab90089e4b16ac5b6470d832e1c32778c5ab14193a964da85af14192ede6608993032e302a538c62b0c5a29c25d7c61d0cee1eec31585db0c5a2f0c3c58bb705822eba665d33f19950f161e280a707913a8e72f8abe9d3f170c180946c9b6336c465f4489847a122274ecce90b4a3372735c5f9224d386e2258e1a9be737cca6080069923324423d8cc09cc30d5c72845038b3a167c28183e09cbf16bc63b40c1804a030405d846e9ca732fc2d58c6283db00b40f64c6d869a0d4c4b84a95952a31b2711c5d519d9368e2d68ab8954b368c2d681491549381e6d885ad08f22a7a5bac6030c0a2dd26fbc61509a92e362d586329227244c5c64c0189fa514a4c5c5ab0b5a2a32469cc0111a606644c54c75a72a31d26f6ccc1172a33846058993194e13244254c6d98da16bc55b4cb98c4e18ac65c49678bf253a2469c8d31802259a6efc7a70c661c7c38a939a9bb70d5c8fa82c09b770c1c17248f9990e2afa446c8f9111936ce2d789709b6316b45564da5827a11a41e34da38b5a24ba6a8c4492639300e341911e979f354466e4b8d979e2e346014d638baa41ba44ac6090c7622543ee4c37986e539498f4d578c4e51726a8c5ab18ed34ce9808c9a980306540c98c0091f323e40cb88d29a63238c2d588fc99db17e49c24907920e358a290c52124120d5c6374ccf8c5618b45e34bc38c5618b45e14cc9993a11e46674cb198c611e46284c9f86be0dfc1e44b27964e242264ccef1156616bc6344c81990222b2643c5ad19b932062d688fc98fb3fdc3d54c4ba22a323a588cb11173d140630b85010ab52dde47e835311dd2d1e5a3928292db25b452143a78662405a1d1cb77075e0e8c1d48db0872f4a9c1cb83a6975b13f45d64c0783f222225f4cd1125060e3c6f9800717d2058c7294bad8f9a2eb40124bfd9d3a3a841c78ea297ef34c46994bf19d4a377c74f4bef842a38f25f4ce5f071e39825c3c4fd2a212e16691820f1a492dde5bb83a5073a36ea5bbcdb307563f4a5acc5a51471281e5b08a06968f37ac1088dec95572aac47b4b11910a33b466c899d17b62c4465848c1918214225a2c8c302d12c462fc88a69557108c4714a9d82363b0253dcd8707163612513c5cb0b39288e3d5850893d744d42ce498983f237b24bcc3651185241e4838f46923b24746c583911b0d24761cc83ab1f2d0eb61f98eba872700ac0148006871b0e341c943a7a54e4a821d0c3a507323e8c10d8f70873f0e9c1d083ad073e368a1d0cda907423eca1cdc39b12f12306460891d1c0e369a4bed2a91b4e0e446d249799b523ef41ca8fb692db283c1ea8a26925b108c63b491da4f60e246d1490787423d0a1d3cfbd1b4e0e9c7d848dd9322052465248d19f36354486b474b8b5651da13dc27b173a09ec3a58061097618a45fe8fb50ced22fe7be8efa8e9709ec5c4827b0e9612fc45f48cf968a11e45a348bf84f62ff43148061117e447c5228e510cb22c7422a89d6917f09ec3148bfd0bee1b043c780611e5e0d148fc80cf163a2b4a452c91d01be28623d0c4b314451b0e0cb8dda84f7181445280610c3a1eec37c827b0d862cec45f87a1119e263c9f684b91919233e03086050c3a1eec37c94d9125a4fb425c8a9c8f432fbc3d048bf8d8609ec4528b3b0f420184302861d0f761be445f80e5119e263c9f684bf1919233e03094d9155611e425f8a9c8f431814030861d0f761be438787b90e061f0c39287a0914b1b0c4528c0691931874239c7bb0f7a1e2c23948a58d8609ec53d806129b22cea13dc27b114a1b0c302806116760a5c25f934520cd231e26393da8b1b111c30a858c916718b4341427b8c0a018430e87bb0df21b0c59d827b1166231c9f68e230c0a018430e87bb0df22cec9f6868309623202459c4b904f71b0c4638cc90c0a22cc030861d0f761b0c59d8ea7039a1be484a80cf04f61864874827f04d6026c04e9050918f1b0c452899a917f22943618c730c0a018430e87bb0df22cec84a80cf117e231c9f68c96918f262423c897c917f1814030861d0f761e2c3de84b323f20d14341847310b522de2f0845691671b0c5f48c070d8616ac45289630c0a2cec14b806120ce19dc06f8bf709662fc2452c4c3097a1b0c66488a508f2130471148a5914a018434184b7193d2296260860500c211e433b84b71901228e31686768d871b0c451860500c218743dd86f9115e4c2c9f690208d871b0c03084bf0c523f4434148a389861b0a1a3c4fb0b660d1a44bc78d29ed1b0e31486c29103026c052826a81e303c42d48d1a90fb0bbc6e1816129cd16a61518239091310b4175427b84f612244648481090e2ddc25c8b86891309ec483827b00c2120424384890b522fc44be8c870326539c17682f7233e32622d4c489090e09ec25c860500c218743dd86f911a22622244c481220a09ee2d4827b0b52122403088c510fa180c46384b91b5a) (q (ReplayFast.packedGroup 6 0x11cc8da87a10c8a0bfc64c84c1112e167c8188bae912f13f438b936727d20f822cfc1a50af6082c3c683171afe026c096813302f225a4995859e8f43453c0f8478d841615ec3c680a529951e362bd8cc68a3314649d1878d139e22cc45a8a188f1b4e8c7be4519967626f47e689c708f2270a239d4fb03e10ade30c8061139609e67d78ff681d3250c0f886190bee09e40748ef1056e272423989cf0f4219843418677209a1e342ea8efb019e30a428c47a18c5a27b2239c61905fe26b423989d913be11e472889d7068a225a239cef10c0a18743dd84730f421a0a239c5f728b2286215bc9db0d0618b431489e929fa28da074c1f1128609e4074847303b20adc46e8f250b7123760f8894304f203a423981d91d4d11ce56981f1128609e4074847311ba2b84711868288e723740f8894304f203a430c8a51203a0814239910915a111ce71185f70c3a1eec2398add09662b7c33b447388f22c0c1ab847291bb07c44a182ff135a31cc13c80e91efa07c44a182ff135a2cec3148c730d062b4a44bc2ff088a19bc22d829121be0b2a074c897183e03a46398bd10cee17fc457c445051f55c47eb40e99666225c60f85f709662f0c0748bd30cee18cc14c89ef0e2a170c27e828e81d32ccc44b8c1f0966394c5c98dd511ba121c0748d3105da228e148874a912f0bfc4d68c73172622bc66b427983e209e477888a31662295486284b90bee1a0c3308b9d13aa225c4eb4a559de22cc425c8bb3218e40c2451cef113b62cc430288a313d109e60f88a5504f2389c91b861d0f76076437c90d51baa3df2713ca5504f2389c5708b3b0972398256dceff15b539867528605159239845654ea59c4619da713c61903e226bc52889429c4716ac5844bb389622eba52ac9af03e2250c5998b310c3212e45288c7317a22f4c34182991296543c5b94a518b8615ec1058291271e35fa4d7d0d303e126b611e8ee325f92696a6c89b49287250c4d28c9914a23df4a6c89af1346181423c89ad096626aa528ce23139126f652a847914a126964a18279193226f45d994d91167269445989a2937b326413c8e27137a22cc4dd4e279932250c711ca571a7b075c4534bb399323df44a149cf852e0a644e749ada9b219dc31589ac94a7229c33b81d70c56294a50bc1d5156526e675289e91166276a4a1c9430c0a2e4a4a1ca391666326488a8ab28e9706a4191454b8d06292c51942d593de19da13ccb3103e31d2c0f8856b0a961a743008061137218642fb94fd1a122ecc16a83f883e31d2c0f880610aba18644e5907b128632fc23c827883e31d2c4dc84b9097a1a7431381f10ada32f450d891f1de243b20f8c54b0e9626e47118a1703e23bc250bc0610c3241ec30085f717a60b5650b8cbc83e3180403084b90b0a09242b38bd3205632f4647899105321bdc17c80df1fbe1c0c860906905aa51140f88d3c9c47152c3a594fd00c137a61ab8de88e97388c3a589b918f23df45244c798b5631e2711c74b19bd33ce5e68cf3145d1d2e2a5932d0e95306e7138cbe8e9726e48ac8c1b1c461d2c8c04bb38b562ecc7785181a1ba1ee47ef87bb0eda1c3ca3b8c731ca63754259822111ba4a348ef947d23dd45ee1f081c4a2b734c42408c8ea2b326e460d84b91c4745643a5c74b1c462ece6798bb2a2b343743dd86f928ee40ae6ea902b1321306e2a594fd1835388e7789476983718043138a2d98e619da4dcc9b9167d2866516847914313006344857a95470c2419149b98c3248344dc8b32946b2b4c17c8ae293731d2c58448a7856e388c33b4557896645622a5c54b1372155c34ecaa319bd155e3138a950aae186490694091979155e30c806120f615744a188a70c02189c30c806109fa41ec2ae85f70c2e0e0464c8c011b6e155c90685b1290e41bc31982ed223e1c0417294250d3a27a2453cc99097a18642ae806120f6229c4a1c3811b6e2e1a453c619241a17dc31387c91fbe18cc38086010c32018427e907b0aba185c1c08c011b6e155c2d894870c760bb417288a7146a50948928942952b306c55949b98bee2a54752932113712fd68909280952b456c5fa8a5b152a0adc9d887bb22f52a5652d82b7152a1a0c5364bf5a2b62cdc5cb8bf5156d45ee30e94d9261127361ab8b08937326e451e94d91399331e1058cc6a2f309cc214515b993251da81bc43500ce40da2a5cc990c32272c8ad947715822cfc5248cdf19ce1c642a5516faa0a0d028b5c1d51ec545a62228edc9eb73d6c6cc8d789737187486e8b9aa2cb17dca86515d84d60274193515ba8ee2e8a8acd159215a2c8a8acca570b5e2c228a5c4dd0b9d451e06f8b1c8ebf037c3af93ec95bb3bfc56e5135888e1312899ca9f27da24ba893ca1b27da247a3d0c62b0c521e8288ec5c32369446e25c8a2ea22b18743dd86f9284e177c33b4e7da0ce36e414c8b4a9cdb05245914db1818a4dea5fac1d51d4d28861238fd68d3f457434f4a178c5a157417c906f0b6230044e5469d8c4e17dc31987150cce180417c87d10d3a41ba453c6270bee18cc38a86670c0227a44ed891b114e0be4a708a210fa212cc34ec4c70b62157414e82bb057a07bc29380fd0d3a2fd42408a169a5b39f469682111cd90f6e11d83da99b333645234b5996b2290247cc8f91b62381c5944d9d8a6e3672884c4fd0b864d9a5e3cbb507aa) (ReplayFast.packedGroup 6 0x107c0c8883b1fd5050e302861d0f761ee43818e471752305c38786f921ce0a5c302858505f2533c3d79445057a407c0a191130db91b361e986050c3a1f0c39287bb0e1e3a9c0e68965273625720f0c65b03c243745d141e18d9a25445a581e117451b361e98b528cb70f4c06893090c3a1eec3878ad30cb612d45718dc31cda24fa32dc4b50f19180e1e986030c3a1eec3e186f90e1e1c9436694d90f42391c53e892f27da21f432d8a6e8f4329b44938a5f11a22972366c3d30c0618743dd870f01a22b4c25a878d15c6370c55286cc8627065c1898315054630323c6c9f715e91b0e11f94408c071804302878d26110f4e30180610ad615740688b6109760f4c25f8dc10f410f4e06884bf07a519762af85f91722339c5cc8cab17b217044cb43d381a2180c03083d3097612d436186190ada27f4664920d123e197451247a18abe43e21e9c60307a61574030856b1bf605a21e9c0d107a612fc66486030ada18642fc86271c0e27f4330903b224e4832301c0d1097e180c441880707a6180c2d28619117d180e32d87a1100e180c5ce86051d4e36e40ec88a48c07180c45383d3116618144fe48b387a6187473e87bb1b7a1be486a81d9224e27f2301c60301a212ec66448a785fe26b2403c3d322591f4627e85c329b60e04a43935e8f43196c3d047bd8f1a2a4475347a187a61e84a6c8e071efa2bf4a03847913551e8652b83d301a216b452286050cee18ac25a8b0e8f3316b452b478da9b229b2366c5f90f4e3aac56f81dd14e11b1639391488d8708f490b465d99e60b5c4f646038c06196e25f80d08c070f4c86e87bb0df227f489690e3224d174e25a80d087a712ec06843d1847a36ea17ac02102b1034617a856d01a2283217ac2f5002e07347538017039a3c9457e42f581a22c22109c4b31449034606882b7042603442d58017059307342fb8cbd0d3a189c8ff4213a41603420fec2991be903462d58017039a229a00bc01701a231a20f0c7bb0f861be4387872511a107463f0936c81a30b24109865b0cba07842e980170bee0344a7e8b9317a618b46ef40d18ba6005c30181d101a22aca0e8c603002e036e0cb8cbe81a301dc2fb941d019e036c0688b93197e21b443784b323f232941a2862b215a07f49cf903b07a60f4417a82f3276a074484941e18ba6197432d85af002e1b0c3018c9929fa394c5c98bd305de23640f08d8c8d87005c3628c9929fa394c5c986c317a51b1600b894b26d61f0c39287bb0e1e252c3d094fd2736256232ec0171665196e25c821384260b26074827a8427197410980170592196c4c88b331726323c14b950f08fa189c324869d0d5f136c122465b8cb61abc86384b113de187433b87bb0c561be458f8b7b27da31fa357d47719261e3459b465b92961a0c31584b11301084e2e985af0cb5078606d8197052e1814177870d1d5e1a1c37d8143258206cc10981e10d31197600b8c1e8cb7005c301865b0f52323c5c980df1b1a53f45e9465b802e2aca301c01713210b2600b80e90c3248cc07b82c919ee180c32d945516e61204462465b9626120445c4603802e456a2e9c0e9002e30222abc35708ad145e2d8901c8a2301f48e390a28693478483292d484f3037c15885171d51005e13c80170ada03a413d83490c0a18743dd86f921c61444a7e856d149e1e6469e45118bee1ea456d434995923c947be42a9892240a213cc5ab002e15b42e98357114e51dc7be80e904f6186416382790c0a1a0c30e8d03055215ec2ab90cd1d3d0aa62d5856d01d209ec45d94fd14b509e6a3b80e904f6186456b8a4b29fa2b0c31686771f622b420a7c2291e3d005e50680e904f616142d580170abe077c48f89e1147e09e40a741df8c322d5a0a7ca491012201c2ea40178c0616ac32d8afd03a6077ca3b85d30dea0d5c1a783490a220aa432e80170c0a1a0c30e862b0c5a1ee438192c9029e1abc25984b9143d1abe50984b11421005e0ef80e904f627944eb84b309723f4400b89dc8cbb245448884b30d0618ac48b465b81d2180c13d89d101d216aca6c8683134e18b4a7e89e68c0716ac2e983571376270c341862b096627120a7c6050c3a1f0c39287bb0df21abca7c90e923ba415432e865b05ea0bcc379909d029e1b148ed401783a65364074827b0c064e3465487bb0f821f0c31586af0f361c943de87d101a2477482a86cd1b8a14bc02a841d2102005a3e8c947096625223dec62d0c562994a7e88b28bab17dc3138af705ee3fcc0c891650fa209cc20f90888ba717dc46485d50ba63c122abc7bd0bee155c58c48bb8bee2b9c9848f1b0c3922d62a683ca91672f042598bb8912f16ac65847a99c462cca3d0cdb312551e662d685ab149d1e3606f86f5963a174c2ef90668c8b158c3cc45c18c561bd22cfc6271f9d152e31490ee8a3317f48a844738c561ea20f8c5fd117503a60f882b701d24cb40f882b701d2152c23984c1056e12f4072851888e711cc0f885c30a960adc07484c1097a167c818861d0f7626d451c85c11391167e64c859f1efa307a2cfcc9916662b44529454b83e20adc25b80e888e707c415b80e908e6167c26091b505fe26bc28cc519137213044428c99056e191430288cf0a9644b2322cc99175d167e23981f1056e18642cf82cb112e326430c857b0f1a340c81886768b3f18640f882b701d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8a4fac46d089644ea29fc53f20e127a68c991410c220084224913b08dd279e25583e093cb006ca5a49df80de46424eec9dd07320e446b549dd9ea60eac6b3477989261de24dbc1631c59236e46d89b693b335fc52348db91b6531ca018a5891b728eca638ab48b3f167c5b08c468c934d9486b459f93b212fc2cf88db0c9230e423d8c2c8b3f27745af8f0717ca192461c8169189230fc2fc8c230b56167a4eecb5f1e0e2f945028aff0c9230e461f81691892076453b84c9096a30d2324cc3f0c92400c2ae8a0515fe19642d5910693b3308c61f85ab16be281457f90e30e0217e4324863293af182415d8e650f59275614b81f920ee50923acd425050e438213cc7590df209e477249d1839a03a24e7c0d5032a41aa4e3c5c122f5271644f8c08937b3dcc1d583911af126e66868d13041e343a378c1bf0de126be2fa9005019251d24d5c0bb066a27c239cc1b30e72083ca7645278a4e085c51f49a7949a545c57781d514f12606238846d088e137a4b4c3c126e5036e60480db1321257654c93d11625256615b827a84fb3dfc6d08fa504fa3eaa27ad1f10be207120a7c5e3029e13d24a4cb5d2509251e0e68a32928717f4957492d8ac613dc298492b8702185c36f492788c611748024917a2da367a213c40d07da44aa1c4c389084d245616f867e80271a5c398841b00264afa488c12124ae046c71e48dd9c72237408a811f1a6d237671c8f091a41236646c8ecd1d9e37843958eca91b3046479f8e011e761cac79e48d18602412245dc3a111760e2c6cb487f980e21fa467cdd9024204546a148c986820f8245fd2730ddd22ee6cc8f64872b4a0c44b83951a2122ce7c1841b1f11229606690d0913f28e41438ab2912f421477590851bf2395a18dc31b21b52246802865c911f108c3c145d98bf243920a1c2f10992050c0a485d8910740f40b7487d83b251ca438c085015d201e1438a568f7b1ef485289b48f7b075c0ee89c88f5f16b44da465b8cb6223c0ec889e8d971ebc36581cd04d6098c039822902de479c8c147af8dee1bfc86086b3230605bc114807304cd1e865fe8bf6871f3c7478c838f1ab11d0e1a98b008db717e479746cd897e0da422d46c389ee39aa34ec5ad0d39146e27b851a8d3b07746764665999a24b4623465d83963f5a32dc1dd11210e362bc838c87ef08e4a2342c9a8e62cea0a8c15105d50ade1fb86030ada1864074920d056e3bc41644603898603421fbc0d109860fda2eac5c113e1174e1488ff887ef15ac2a480e9039a0fdc44b8afc8b83008c99845498a9215ae26080d08a9344b41fbc4bd01a10f4e361934a8627249408681df854a0b9a0e9c1e501d107462d68f968287052475f40d182860f4c0e8827b0c32074c06890cd139503460ef831301a20f4c13d814303a612d42ae83f70a27536ca43855287ef157c55c85491955074e0a183d303a215b42af827b0b0a2f8c0e985d30626077c14b83f729fa07349da86f70e064b2434e8249052e0bdc8bb8f03141629dc37d817d0b6209cc20f93fd10e63faa1fbc3f70a262b0465b85498c565022289c55d0db62a521fbc55f19ce454c43888731b4617520efd20b0285074e0a183d303bd07460e88313028615ac68480d107a609ec0e987d10abe18644fa915317b212d465581491c9a037c25f8d3283a70744189860502860f4c13d80d10bf2074c1fb84fd0a9212d45e483f905de17043a18dc30f621c5428986328b8315b42fc85c1144915262fc8ba9182e170417c8bf9251606ec2d8822921e50fde0a180d1096a1972189c3f70285074ea58814283a3050c2ae83d304f6034449f8ad30c0a07445c88af115c6180c2a9871103de422a0e8c0d107a6050c2ae856b1a122b4c302893f04f607445c88af115c6180c59f8b2305de1c542a487e1098e18ec2d887d483a30f745c88af10c062cfc8e187150b6207420a1c0d107a609ec0e9831302863a9c0e6878d0c0a18743dd86f929b212fc89941d38286181430e87bb0e1e074c1898e4701be0f4c068865b10fa12fc6de465b897e2fca0e9c31307a6536413d858502863a9c0ec81d30c0a18743dd870f0c0a25944ae8fd905de42ac3324313828618141e9861d0f861eec068827b0bf2196c49f84b506263ab459143138e4a16b45788a57047a12ec1898b2a8cb70f4c0a180d1127e181430e87bb0e1e180e5788ae3096a39b46e1414387a62b4ca6c814304f6034430189510cb62bf40e685d30f1a298c31591470d991e3604283768d9b536425f8a608cb70f4ca6c895101a209ec53490cd17324e343dd86f90eb209e432d460395a603443018fb5171211e432d460392a207f406886cd20cd050e1e9827b0286180c3c687a11d4e0734a7e87bc8f430f4c13d81430c061e3430283d30c3a1ee43818297259253643e187251fbe1eec37c827b1d4e438c0e694fd14fa204c9828b6326da372c911478d967e181430e87c30e4a1ee47ef878d15e22d8c9b6827f0b624b547fc901d208d1e36302861d0f76189c9d88a568c072e8c06883d302862b4ca6c895116a609ec86e87bb0f861be43928a690c061b3606f865b897e2de2301c2ad0562078614a81cd0691050e1e9827b0c06092432d81e10c0a0a5c7538e470c3a07643dd87b90f861c3c7ef87030e4a1b340a1887d17be18149648b6326da488c982903504de) (ReplayFast.packedGroup 6 0x26547c08d95077100467c480791f0e104400886810eae0262008cf8900ba016c7c28339020e360c0528f7904e609b47c68f7727de165c008410780b63e1403c8f87082210647bc80a9020d106619c819104e609b404c8f8d1eee1d449f790c907d6309c14087b6820f016c7c2809300f23e1c2088191020e19ac33a87770eae450a1d4c1631df1041e7988029032249ba02dc0791f0e10440c880990ea21d3c864872d0e6a19e402d8f79013e02a40528e131e62360c014926e80b7064403c8f8704e209cc1368f7f1f1a3ddc02d8e1307de197c7ac81bd08323e04159804b020e360c05183a909b23cc220cd2df22fe1244249815f1a2a3be21d4c331076a00941c290170a8a33f2083ccc3184d016e13f8191013602746c18f31020e3e2c4f994bd00b6043c51d86c6820f3e340c880791f0e15741598f81005e0fb41dc832d07b20d7410d8a0080bb01e47c38f890822017c709809b013a02646c18f3100f23e1c0c88123009e1d443a690c91576000c02e4099832201e42158f8680bf01e47c38f8908220644035805f1d8201440c5809880bf01ac03c8f871f1210440c883a91e62028c0548d831ef2013c014846112be041c77c8f7f0832466c02f44198186360c0148f79032201e47c38cc3213e524c33686750cf21d5c20c904f08511186014819100f23e1c335874d00be10948278cc308530fcc1e4cf8d05663e021d8cd830052013c7bc806b00f23e1c208819107de41642129255049209343a68d951eee257c0838e191df20b847bf43a99f12060403580791f0e10440c883a901331e1c04c874d092210941f583ef07610ea60c7819100f2013c6c183a900ce13cc3f4811f187a39ea1d4c4f31099064603c8f87070e0eac1ce83910752360c7c08f831f16029404d80a306620acc7bc8e131e623e34274827308523e240c8818120220f2423080511d8110a603c8f870756360c0528f7907223e0c1d48f8b073a3e041598f8d04e6104c0518f3109d2026c709806b08ca3b04028811902fa10a4144916107de150673d84d1817a3e120c8c0791f0e0e747c083ab1b0600fc1c88f83066250e40518f3109d20ea47c58e8b0a820acc05284f303220c947bf865112250f2603c8f87082201ac214809907d60fbc24883b1a0523e12144c167211e4b0a0c8d43920c501e605080a71c26360c01481911f1a0a2403c83b100b901e60c88f8d014e360c03c83b1874a0ebc1cc8f811f160acc7c140798cd61cc436c81911f1a028470980ab1e6201e40498095030205fc0bd817d1f123dfc77c8ec10aca46eca9282cf1eee3a447ac8a45046b11947c140798ce21af433686790cd61a8c14480a71b0602ac79880a11c2602b47bc80791cf6059c95e91c5033626c47ac8249061a3ddc70c81bd1efe0b3c90891371df101e633686790cd61cc414481911f1a029c6c180a11c2600a40558f31015a3de41d882351f06154c1f5859f07920ef47c094291f1202f403c90911362092426840bd82be058c77c80bd258d0f2633686792192360c02783c9158a3fd42cb8f771dfa26c4459816309563be22a9cebb0cbe092412684d19eb20ffe4ca8f76846b06447c680a7015a0ce411a91930c4a27cc5034235867219cc379866d0cf219ac36c81911f1a029c6c180ab1e62028470980ad1ef20edc21a843113e62b149f785851eee09b44d8824d293e057c0b18235061621ec77c82cf21d6055a1d8c66d0cf2028470980ad1ef23e1439f8f830b3e0ec47c083f12382197c124824d1eb226cc7bb4289814e360c05581231e6106461ff8f81015a3de413980a71b06013c0508e13005201ac0558f31074a49bc33581911f12107c0c08786832302b405380a11c2602ac79883ff1f02360c01483a524de064433686791ef20a2477c8163136201e42688f77049226cc73d42898cda19e433583ff1f0202b47bc8273014e360c02780a11c2600a403580ab1e620a24a9c87871efe05f476080c308320fc47c284ab282641e40af89b105c23dda20cc07d00f609340af8e1f1eed0a2605680a70142384c0558f3107fe3e040c8866d0cf2107420c8f831f0a0ce491f879f09560fac21984312572137c90090171cf611742a9853719fa27c20c8c6730de619b433c90c91ef209cc6c1804f1b2a3d6495e865f2122094473d83f102be058c1448f851df2064405e9307258e107c7c443ff815a3de413980a71b06013c0508e13005201ac0558f3107fe3e0c20e839924de19ac33686730e621e1c33c86f3030205ec0be8f891df23b045228f59212209440c88d950511291606180a7015646cc061846708be0dd419489f089b34ae473d43ff87620cc480b80ad1ef209cc0538d830142384c014806b01563cc40918a4508ca3b0452684191f0a0ffc7fa84d9086d29360be8331169e4b146ca80b1124e3c2a522c0a71b0602ac7988123015a3de4139804f0142384c0358f8909ca107c0c091610132057c0b1849120a23be208ecf311b061b1c08e8a3ba10e39ea51bc74d25cd287e9938b3c8a3310ec06f85188bbb17ec2ee4a199ac630ea327d2e512323b8c32785ca9427478411e85f1144d284630482f913a5220e06a90e7032a220a3c8c2af0f221bfc28f88b78eba22da502c57b13963f024fec793052e4e9a4f4c4f3253a27a47fd860d13e925e64bc816893eb27d423549f798fa)) (q (ReplayFast.packedGroup 6 0x27470994930cd61cc434b80991d82453477c895705be24540d38302813300442f8819100f23e1c0628465021a3e0c0d490b328320c04183914506523e1416e92f10405000e00885f10bda17cc0c880791f0e3dfc0018e1301323cc405180a91b063de413880bd030a062477c8ec108ca3e0c84f94930cd61cc4859941906523e144f389af07d6030a05ecd83005201ac0088191223236540df8d9e81333dfc0c780991b06029419280991b0602947bc830d04e205fc0018e13032201e47c384e9017a043c08f81191cf6421c76040bd80d64234422883f206e1f8a04cc17f0006384c0358011032201e47c3804f005213a4091805d24de19ac33886970f0e1af413b82f31a0a44e471f8ef902be3b0417191ba8007064403c8f870136027c04e8d831ef23cc4186817f00ba000c0a6405d89d2048c894926e802301e47c3801100ba384c04c8f81017a104c207840d1f1a3e0c7c2845d08c6101491d40bd80ba384c05e8d83013a3cc409180791f0e13a47f880991f020174709809d1e6202f46c1801100f23e1c002802b005a39ec7ac818b1f1a08cc7c185751d82119c22f89aa846702647c0805d1c260274798809f017a360c008819108ca0acc76089f302fa40520c5c0050012000c05e8d8300ba384c04e8f31024601e47c384e9013e3de4008819104e6413c96287511d8242d423283751f0505360279539146d026605e8d8300ba384c04e8f31024601e47c384e9013e3de40088191279a19c433a86bd0eae413c7c68099012a0684185830d228a3dfa02ec0bd1b06004403c8f8703163e0402e8a9d0e5608d202ec18b1f02053402e8f3101523de405e8d83032201e47c394931d7619ac33a824904a2093439387571eb23ddc87e902f1f1a16142cb83d91f09062e0a6805d1e6202a47bc80bd1b0606440c58ebb049209441268f591eee012c0f1418b829a004402e8f31015202f46c180791f0e2a740908e7b0176119c232845f066a27c40618f82829b004403c8f8707de3e141f984031f01017605e8d83005200440c880791f0e13a493781230cda19c433a86790d7a1d5c6828ef9029a3e040c583eb07de01720c5c19100f23e1c95c807b084a39ec20684d0829b02f46c18029032249bc33a87570cda19e403c8f8709d200441f9917f084e4ae42a040bd8022064403c8f870136028c7098f3109d2062c7c083f3029a057c0b381631cf63be405e842d1f0a124420686c525bd053604d8e1300f23e1c0c58f8107e605347c180a31e6213a4008819122fe19f434086bd0eae109404a917503eb04642328ec0831705347c18191076a167a0a6c09b1c26028c798801100f23e1c0c58f81007e07d41f583ef1f0a0ccc253942d249a279c2488ef902c605ec119814d016202e486884671d8108ceaab86aa83eb01e47c3840f01463cc4008819114e61d443a790b50e6a19e48b3805b8136384c0518f31257239ec03d805b02be058c24881b1885a3be20c5c0a31e62026c70980791f0e0fcc92d8a72820f01e47c3925b0711030e7bc8f59020e43ec32f405da9523e1202dd2b900f610542a0401180f23e1c7c484e300f23e1c7c48411032200447c1805b1c2607d479880a30152360c7bc8029002a3e141f783b120b20a0492a40158146360c01480a91ef2017403c8f870822064400a842524aa1d3c6ca86790f6e092412683fe802b02a47bc80a31b0601ac02a80791f0e10440c883eb07e608dc7c08f77066609b41f18585002a1b7485d86e121921a149209493030e3b0408789251df10056126826d00aa08cc90a81b1002a3d64a3a92cf1dfa061c0c58ef901863b020fac06b00aa01e47c381912b0e017403c8f87082206440fa8d83014a3de4138826d1efe3ddc04c87510e9e42d433c825d28323e1212ec0791f0e165c11b865f1eb206f4817825d04920b841d4807e846f0fac1f993ef06663e020fac18100f23e1c208819103da1d443bd842507d60fbc1f98f851f024ee492641ed80520644864926e80bb3e3402e8f7901523cc402a819100f23e1c0f6901b0ea21d3411b87770b6e07d211bc191216a54b20f6cf3100d601e47c381912b0d0176035805500f23e1c208819104e6413cac387510e9a3cc4864878712be028c0c58ef91b063b0484f949280b700447c180551f12064403c8f87013e02747bc8f3100b63e14038805d1f1a09ccac3405d9f0a0cbc04e8f31013e3de404d8d8300aa01e47c38f89032216c40f6805d1f0107b6208802f084e0fb492a87510e9e08dc618821b0e5a1cd4136835d14020f6202ecf85065e02747988181013e3de402a80791f0e10440c8805d1eee4b3c77e405d808a3e1404f809b00f23e1c02e90ff020f360c6ca81ed1eb1017619780791f0e10440c8927880b702747988181013e3de402a80791f0e10440c8805b0cd619d486487310eae3bf402e8425209e3ddc19483eb27de3e3202dc0791f0e10440c8805b085501760c880791f0e10441ba405b813a3cc402a80791f0e10440c887510e9a42d402d92f71575016e04f8f790136360c03c8f8704e209cc1368f7f1f1a3ddc2cb805b07c60ca41a087bf0c86148c2e6405b813e3de41368f7704e63e3404d8d8300f2041c7c3401180f23e1c7c4841100ba016c7c283390022384c04d809f1b063de4139826d01323e347bb875127de4324083c085080a) (ReplayFast.packedGroup 6 0x5a081c9a5139103ee06492cb03ca2a5490682c7197a03ec2d693b703ba33ea07dc293138a45ac51c40c9852633640f288db01870b1c7b140bd8b720b2205cc5df114102666a68eed042a3bba04bc20b0c26491204acce50002345c50781f916dd024e05a81650ef101fe170824680f706fc1534079816a058495a913680c70ce480b8063258e371c0ac40638672405c900801f0032032c064846f175a1e7a02fc3b72021016e017926e807740a423540319e02506a014c3a50b3d00561988366802723f42af890880234f4c1f6832d1d6e19b2001ca9b164d000600a80011c26026c01d80011c26026c6c1809f1ef2000c7c480151e6201e47c3819100263ddc008825f1b2a018cabc86748027013c037826d2b0d00460008e130136360c027809f1ef2000c7c480151e62060403c8f8709ce104400885f10bda17cc0e482411faa0b7477c8f7f00da0c34a4c400180063e2400a8f3100f23e1c2738411032201ac02d84250e9e1d343a986790d7a004c0cf807b000200a455d8d83014a3de4141807e802700c473d80151e62004c0af81630361016e03c8f8707e6016c7c0403180f23e1c0018f89002a3cc42738411032200c40b380991f02016c55e807a80b7004c03c8f8707d60fbc9268f84802b000c7c48011013a02a47098f79002a39ec02f86a701260924126805b1eee3be40c381c90482059405a91568127017c33d809d1c26028c6c18029002601e47c391b116e201f47c08f8507d6493202fc0151cf6027470980a31b06064486481212925005600980031f1200440b88ef9030e005402f81bf03d1017e04e8e1300d6028c6c1802901523de403c8f8700063e2420881911b2a3d64613911904a219b4139826d0cf23e347bb8b7100fa08dc7c2401581523de404e8e130146360c0c880791f0e011c0248d951eb23e04613825121f646c2009c0791f0e124400980151df212d402f8e1302c605947988e7b014602a47bc8093008e01246ca8f5904d63e0412883f31351024e00884910026005477c805f1c26059473d80bf0966457a02fc011092200542598ef90026057c04e8f3102c239ec05f9480802b004c0af80791f0e000c7c48411002203244ab81571efe0b8c0c68f77002a384c04d809f013a360c7bc8f3119e2139c18686bd034200ee087811c802b0044009815f12ae3dfc064815705c63ddc0018f89031a01e47c38411002a3de405480a51e62360c02781ed2a6d0056008801302be03240ab82e31eee01bc4ab8f7f04ee000c7c4818d00f23e1c13f824d002a360c0518f3109ce025c1868167034239ec087803b219d005603c8f8700063e2420880110be217b42f9819100ae013c01491191b9e417c6ca8f8507e626bc7c0401380f23e1c0018f8909c6025479880a90146004c70980031f1202e4049805f07623e0c00a8f84817301e47c3819100063e2420884cf0efa1d4c215409580f23e1c0018f89082200442738181012a3b0426787810d7e04640ce409987e62af48bf409780063e240c080791f0e139c035841103221adc35f87770eae134c21286350c6e0fbc7c685c91f0a165c13b805f0f0e01547c1401380f23e1c0018f890822004404e8f3109ce004c04ac0c503020434267810f0f021afc0ce401380f23e1c0018f89013a3cc4273809b1b06064476086c70ae61aec35b86bf2192004c3ab93cd01863e0c82783c880b700442f885ed0be6092412681048007004403c8f8700063e0404a805b1b064f4c33586710cea1cc434b87270d7a1d5ca0d8f8308ca3b0405e914d1efe3be4a758189019239ec04b8f3102e2124425592df1f09025e2749139084e057c9638f8480b702540018f81032201e47c380a50136028c02d8f791c263cc47c1806b07e6119476084e900a205f41448b211cf63e3401d80970cf619f434d87650d7a453424585731df2113c0af9310812f00442f680791f0e45fc8d8815f02c609241268ef91eee2f5c07d4095812a028c798805b03ea3e0a02dc0031f02026c709803500f23e1c1f9941b0e661cd433c805a812b043c008836f00063e0403c8f871b0602547c186c7013a384c1f98106812b119454e400380f23e1c0018097012a104c207840d1f1a3e0c7c282b308ca3b0404c81031b062a7405c41039efe064405280a3076a3de41928f31061a2f9205cc0110be217b42f981911b06040c798809d0152384c7bc89f30052405493880b90492093477c81059faa3dda081cd8300f23e1c27480c30cd619c434b86bd0206453489c80b11bc63be2061cd830322524c0318e13013e27ca04cc0791f0e000c2078f8308ca3b042098f8d029a360c54e8099017a3cc434d84e90d76041494d4003800605346c180c302462a740908f31024a39ea0a6c0110bda17cc0c880791f0e0294051803f1ef23cc4274814d08e20cc41da9439070a0c2429186350c8e16fc7c6414d81463cc404d8e13014a3de401f80110bda17cc0c880791f0e03142328be71f06019c0938e7b02ce00c48e78f8506664bb49d981c90a52099454184bd1251030e0018011032201e47c38d8301323cc427480c31d82031423291b31f06012492f86bd0ece122c227814d02f6492c77c414da2be45d2061c0791f0e026479880bd0d421d5c97340bd81323cc40be8011032201e47c38103229a001477c8d070616017204cc0110322))) (q (q (ReplayFast.packedGroup 6 0x32fa089c5ab24121e243c987030dae1c0415f822502264dd22a2c01f003240e499d40bb8176374c67e454184d600f4501453587662f9a294d141058612f445e8b2b08f65132293ce6f073a39ca1d2ca7b074a0e647c94519959e037c4a5427d91ca2c2c62e8dcd176908ce119827c89cf12cc4c2401380262412271ce4124d912ae26c89110956045469d44d99a522e1410d82151ccd134e7258d1f042a393a268c0991aa6083c6a744cf8a6a046c2a344ab922249b2253cb9325f62e62245c4450dbd041e0838eb4891335740908e5888cf23ec44389891189118e25f891723f111861078d768887381470583ed1c11110614b8a7705ee49ac10789d6885725a491691f8885318cc73584278e0253ca212c0d90bb9108e15785e51bb5106653382b714d5105625f893688230a5c85e9094881f13dc34e43f589ee438c0ec856322450f2669783ab1d410ee606f837d83b20ac41be88b70dfd0d06264863e866716ac32c4329890a0a0a186cd9504250bee12193f684270ca40b78f0713c20ab44da82fb123e084c4e4830d145e227407b888300ee12fc5064329948e0c9617d8324855b272410980cf081e05bc17d8213061a28bc1568a1b066603da156c4bf0e0205bc4e482fb0bfa3bc431986270c5a18a452489ed114e29020b7c2fb123e0c345178213019e27e40cb834107720ab45208fdb28c20f2498b816f028201cc19486f90e3e0c54188827f05da09ac17384bf07510f264e48213019e1ac481d840e855b0d041fa83b906820c3451782fb123e27e40cb89c90426033c1e48489052a278415693330dfe09fc35993c11ff10fd63d78a38879312d477843b985f627244fc830d145e247c0cb8213019e27b486b86f90e3e0c4417789e08683272410980cf06824d8c4f643418426033c4e483b9148218a41a043b993920bec48f8213019e0c3451789f9032e50340b78073262e05041dc89b5047a47c41bb82e9052a073493143b984260bec4e489f9061a28bc48f8197019e01dc12b8a0d0c5612d4512433388f23c1c52343298426033c20789c88427084c17dc4c10771084e199891f04260ee44e4830d145e278417d84b3097e47e47838a25141a22740ca80d521ce220c37f807300ee1acc3c289b5065205041e4902d05460a446cf826a879318ac4e4830d145e29247fe83f528a90bee48f83b909662894315830d145e27e40cb89c913c217f430884bf23f2188c50682fb0b12167c21183c914920ffc2638ef10f050ffe9e782b327790f26186896b145d084e1dc821307720f2452389ed07fe130448f43ff93c20c3451789c9139e22740a4870d05ae27e43488a4887930f244f683b91392130400b8ef1128d0f2625f83b9861a0ee487a8a4687730ee4783830d1436104451743b9861a0ee45248a1b139228bc4fc83c907fe27e44f084c305f50ee61ff8a1b077227e494e8a390aee278451f84f70c160bec20a84c3123d10564e4830d145e065c9f686f90e3e0c4417690b9144a18ac28c43b98c1a0ee4901889c882311ec44e440fa12a27821ffca1b061a28bc1ecc4770b3d0f2648f819701be4d444f043b994360c3423d8a2e87631814a27424ba0e2092a02dc3a500b50ea605f92ee8713064459e436f9d3a2c421b3ced902b50d766428c908673037c21d814914ea501429d430d93920c3419c84bd123d0ce61ae833901be0d021a6c34d0b3d0d7625d8ef0868351544f043398c5612c4512425384a2094ca0f4333864a291a194c0d5281d0c960688a38861b12e450d42fb94720bec524906d147e13dc77889c9052e22840e687bd061a18b431489ed29fa2902186ca3905f629248368a3f253a157477884f7141a1b6c50d94550d9e30ea17dcef1141a28e42fc88090c4e0bdc4e483250bb20bec19b87050fb60c32192c9c905ee189c7788a0d147217e4194832514350ca6291829705ee182431385f90db60bec3d3906f0a4e1c1415d43258982247c9cf911a829f0bc40a7430d852e4db49828aeb206a107c0c0925c860730cc5c54177847a50c417f85d31dc605dc174422f85da193a116c1490e260b620b6c5c3219a234203ac3d50b4e0524835853b21ae05fc37e86f70dfe1e9482290c10d663f9c24d91df02da17842208443045a08bc03a858b083e424a179d50518810b266b782c9182a508c59e42c9982a35bc31685df0c522f746748b3d062a1c7ca7e86f927210a2647e847f191d0a0e23f8c8885030d3c2d5856f03b24a8c871427789b64ef2136c645240e4a3a11bd45b168208dc579950b15c9099606f85dc84bf07e45cf425d933a26141ea8976849b3c544db8f48846f2cec2d98b40846b2f1c5ed42339f4a0e646d0418b96162d040c58b24840700047cf8da083ef292c4dd89a303ba276a0facfe9147a2adc0ea8b368193196c06441ed921a2a9c0cb89a68363236c7b6419f8702185ca3c8590833b2b4c0fc89c883231524599418d856e2cca0c5c54b1675061e25d8b2a830b201c4e44167821a031470d414d83f2000201dcf5d0075021e0438266823b17f40fb41078236357a081c2f724d103ee90487930e020aac2ef85b8819322a445c81d51135030e07d80c9018628e45998ab303aa3a9c5c940c381f603243de80c314ae3a9c53440c3819203ec08187bd03ca0a4c0838af1100e030a083c0c901f65362082c4bb097a) (ReplayFast.packedGroup 6 0x404801855d070e0be40e690710b82134c04e8007067e54541b08e3d1a4a046c853436181ee07e41b084ef0a2222f45658acf09c60d5c10a8d2e8a230ac437e878f241228cc5a444ef8b562e4a1b0cac916ce2d0c792851a867f001c12483eb1406009c19f8d251a3a07e4288433f9d76138c08d8bee855f44ec05181608203450418e82c301ee04040f280a302c90406308810108e2111c15742f989b2083413142afa28218444fa831d09de02ac05184c5013a0f1c1b08a0304d504068a082c30c22400c07b831d06320eec1d983b706fe05840b281cd03ca0abc0f482a7008604047e985f504ce16642ca840b17e246d44708c7117620be45b44101a2820b0c07b831d0632063c223845d26262f242cd833f1d0e04045f8910b189e3604583433f8bde22fc25d833f117a2c5423d8b2a867f150419f8bbc8b3722244a6899912b60be617c88ce8a830cfc466847b17990cfe83586cb195a0be45be42af8c2206f40e09005124e111c98982af04ce168420388be855f063c743809d02022fc44b98c4f17622c1c3a28c5682cb082c26c4161803e4be410484d8809b450406c82c301ee00dc089900302c2059402682af07660edc19f83190c9e0274080938b17e231ba19fd141058603dc02682af20060edc1dd8161067e13b61488322867f450410582c301ee0c5c2e584d9039a4be4057810d0086021446e8e21117a222447588fb11c237a448142af82c2450410590030c220b0c85784890a820c6418b84ed25aa13642a2809b12d20f0c0868be7055e0cfc23645418c224504161864f0b4d015e02b898d127a07642ac86d1044e09fc2a045179a2237cc5508896809b450410582c301ee400c30881e5009a0c6418b84d9013625a41e183bb000e0d9c244832e86cf079448688891ce239bc3958e72865f07946888deb1be6225c39580c8855f001c2058bf112e623846888df30e56225a026d14103ca082c16180f7070e01341738925065e0c8c05184d8809b45040f282c301ee082c8018611009905868a0820b2006184416182ff2862058485c904903ca0d9c026902c82cb450410580d9058603dc01b81132006184428b81650b36193c15785a707760a4426c45a7a15e15142d342af8c22450416192f9055e169e5f385f3088e0b9c9a98a1c855f193c801855d0c220ecc1db82af0be6111c22e905105cd0abe2e081cd200a3f4c0f4829500860abc08086fd18e64e2c3c78bf1241231a22cdc0d90226400c01b9141058603dc28b81650416184418c83170b364be42e084ed07760edc0578043220202140f49439145644d480244eda5f204345f3846d088e46e48198d9f03d200f41e384ed09bd166e12484d925aa026c4b483c30776171485782711cea15140fc820f03b2043446c88c48a2f450410590030c220b0c0f2851706320c5c26c809b12d20f0c1dd8535091324942444535800e079429a8e671ce637ac7378e710e5621fa29ac90d149607e47014517a282079410590030c220e1c161804d05ce249419784d9077612263ec846c865f45040f282c306160c7404f80a5015a23740648e3b1a4639cc72c817d07260172026c5f30be20a941518be707760ecc1bf84d92676027c0264165a2820b0c07b820b02ca08f43278317189a145c8a0820b058603dc0ce85cb1d09059659d85c51e9e0674742403781b2450416180cf006e169a0b0c61105fe26b4621403781b2450416180d722820b0c308811320060ecc1de83c101b214d41c3844f088a4f3c5f38471080602c449292d3091200dc09088bd03b223f201bc037063a0274268826b137205944864037806e027c1bd84d1023e058445e81d9110d00de01b80cf168e33ac2df859b00aa506419785d30e6617346c5459b9ace166c6c345d380aa506419791cf0e66343c2e6c1b30cad16fe6c4859b1ad1122606786190b7e35e46be8d7b1a9a506439987370cf21d9c6a2848d1a1a047c04e84888b7f048424687670ce2444229ac0cf25f2035c222853523f1169e8fc80d68b37047c43f458b8896008400c86cc8aeb111c7ee4565889631622afc2430709154e93284de87570eac2cf454f8732167a2a5c48b01ed1526741839d1cfd03fe0ec85ab06ae1e4206cc0ff01b114a60ec80bc8a4344ec253c0c50f9911fe27e853d2052166a07fc4bd20da167c8a082c3098203fc211847711dd108e83684850b3d03fe19488f681b303fc26184230c2218842ae9141058613045cc890519a232547d981d901b227f429044239672450416188bd20da167c260828d88fe2c62089c6110afa188207fc52922820b0c185811320061574260828d14d22a7c55988ad098603fa160c2970c161c0c3ca8ab1057e14c421c80fd1fc10a368a0855d05860754291828d16f2232c34984a6851b075430581f9284a275437e878f0daa4bec112811b11f909c674180071d022a8473f41138a524504161830b2006157426085490986076427b811304e20bb414681d90c160a5c0fc90c2822707644778b7918a2182c14b81f9022509c60ec84f704e20a364658f2516da03649049121084509c60ec82490a4603fc9758d310a9e09b446685b125ca412448540ff83f20a5c30581d909ee03642ac937525261b4438287970dfa013c11182bf05761914298878f04e203fc20e82c110ae0a322a4d1410586323c47e84bd08f6)) (q (ReplayFast.packedGroup 6 0x3f5a0e1d1f906c600920b1c16304b9062e826818a836725f42cf41a187c216820cec0ad222d058613e897682af00644ff4155873e167a0a3c3970b3d05163de8ab2824727ec49081971461044e1da9478820f234c44641019b1613a46af40d9982a33349a6899e81af026c1e340c987ee0392060c04b007a0f1a058c4f70ac6074204cc615088e13742c694fb25e250c41bf9027096a04341f185931b61017e15b8cd280bb185c2aa405980220b2a02bc159206501365fa93b6806f157c2a54035886a070a008c011042500b6222858b17cd0046008802d22820b0c45e8035006e12e41464043a3f2012c3664037a2822cac1618423117900d630786210aee167a016c0110c1e18842bb80d922820b0c01a859f006e00b40529373245a01a41bc80a70036149c1028549041e3a341ce8e8e805b183c31085770b3e4504161855500863674026802d138223f402c94af0092010425c84bf07c210dc2a38c68805b183c310844508e2150c2bb91410586118c01688fc809b183c31085770b3e45041618288808700dc307862122820b0c02180f7009a12ec8a082c30c1e188402185770b3e015c194847711d1015e19488f4809b15dc2cf8365009a10dc62583c8809b183c2aa8057009a148429b89f480af119408685650f424be429c80ad09b10136279810d0896031402f93488087183c3108577228244fc8a084bf058647e4a46810c806f183c310857722820b0c2aa80cf246612fc8fc844508560da4a468be7009601142a1853711fa00b42908925168e264201ac01101b200dc0ec91410586183c2aa86210aee167c01a84450856010c06784bf23f212cc25c86cd008a523421b804b1a1a2f9c6be9029155635ec06a848507de25ba021c59f03b212fc25c8043069e238c2428c62808710ac02187c705f635da021c4631a4500d60ec9141058603dc06b80350b020d9469783791cdd00d68a082c30aba167c06b8035090a12ec14140378c1e18842bb855d22820b0c2cf805911960a0447184bf01ae00d64778b7706f900ce0ec80318ac61b22016c8dd063a12aa008c11301b245041618611200600dc01884b9097e010c24589e50f8e0eec10484b3002202740164011a282044c30890030062111406c803700860b0c24583b3005e12fc259824307c2279410483b707761f1c22783870c32004418c831d024a09ac01984cf006a013452781d7160901360ec81d5151d00d604c80351a7235ec6be8d6d0fa635d201ac11b1d72085475e4033891a03243b0876701321a5c338914d1a72524c6ee402fa27a0874237402da2820b0c4f282430c22022c020809f233203047eb83231a7e154c11482ed117a19244664011822600c425f90030c22450416180d9006e010c24583b30966090c1f089e504120edc1dd87c70972113c1c3802d005e151c0088f2d1e520fcc22140118022048c019888a805f450416180d902260e1c01884b9097e184401b80430916400c1dd83b3076e279410484b304860f8401687c7089e00d4008803312e900467068d0d1c1e38440178010806700cc0b18d4d1dea055477980118246004201acceb1e423cb476f8f2906f63cac6fe840d006a0c5c19692531e4e0d6c3208145009a1ca2016c44f0c3200b402e810700ae06540588100820f2cac0ec8c5e820333ac6b28d5f1a9635ac6858d69006a014c0d99253065a051c32940b18422048c7998dff1dc23cd4083874108ca3ce202ec8bd03b2237a016c547042200b402e81231ef649ba02ecf331bfe0fc479a4057882a07644b84043888a400c308838722820b0c18591f907660f04969848917ce4be40b0831d013e2d1c02182911219013602994948087348c72c8e490726432a018c0370226400c06c9141058603dc0808031124a010c04d896907860eec02b820b0099015e089900300860eec1e19141058625a404d8031124a040406c80f7006e157402b404d800e14d41978366808745041618031124a040402680d901ee00dc308820b00ba079426c83171a5a043400f80210162112c06282410bea010c28381570b0a06dc0ce86a9013e2d1a0cecd1f0422392202ed141058600c401b80d901ee0a4402e40439c9639dc02182d11199010e0218d2482cb067459c405d82c20432021c1231cb500c60809141009a036416180f7006e044c801855d0c220e1c30c830b0062237445e88cd21ae0a6437e878f0daa01741248043000e092c0b283b3076e068447d88c503f2349473f83ad1d05068600381d903423aec07f85ab241223aa0d0d4a3044d059600388dd091211c423684670872111c26381651a4a4a0c43f416585323aec3e780ff14ea239a021d141058603dc46e80a122820b0c45e82990c5a03dc0b285c1008606841e3840906d906863089141008607a480284470382440416188bd124e13cc26284070b4235cc826416585220be20abcd27042239a202ec8dd070e07940648d231cb238ec0be805d014239cc274848f0ed2068202ece5902fa0e1c1c994a700ba37ac73983b7091100c6080914101b20b0c07b80370226400c2ae8611013625a41e183bb000e122402b81e5065e24347378e711ce6392471d872b0061015e0038249049609c428b805703f22542080c0a301b200dc8a082c301ee0c7408081e502c9040606c804d2282044c01b82c301ee0c740b08157055e) (q (ReplayFast.packedGroup 6 0x19bcab884b302b60f9404c8665086e0c9c04f8f131f72015c0b18e2a813302a486d4095805e12e416681af020e12fc02bc4370cca3d1a017c445005e02541b180570982185c2c884b91256067c00f8925018a2eb4836809901aa09ec05f40d5a05a0a44ab88c4c817f0b340d781070462397204cc05703a21f1202bc0990982044c06a80bf056e339404a92cb06c60d7c1a284bf097212cc65c8167039a03d401281a100ae31d41204167896612e408980d5017e0adc04c8095005e12fc0ca94fd02cd065665c8ce525960d145e7820681eb007c04a836303d1026608980d5012a0d8c1af802f097e111430a8099112200940ca829101e9065606a80bf056e044c0178099286e12fc63a861519ca13dc04a835f068a007c2a28a21039a39aa0bbc2cb109d059e39e85c50596281205fc4c1096605dc05f84b9012a0d7c01784bf088a059c11e917b0be217a4175892528e1059e0bb84b9005e059c47a88c51202233447882d7110d059e04a80bf0972044c1b1835f097e059c0e1801682ef035405f84b9022600bc25f8615013213040bb8bc30392071c0b3ccc1132606540b341c783924b2c4f78017039a071a0e4c01311fe34c416a41c783ae121c7294167966a264c6538bd5038e41aa07ac2cb0386457205fc0d50522130404a81c90c2a111401780d502ce11c41da836311fa080405f88dd0632310a05fc0f5017e386a100c0d5088a1854193866f013a55c413341c999b6044c25f8c7319ba018416a4139a20609aa06ac4b9027215ac09c8113012a0d140178ce5039218ac06a84b311e5072625f8bcf19ca06664e5896681ab18ac06a84b31649035631584bf012a2f3c1b1835f068a03540cc8ba081ab035426084e6833318a431684f7212a1bf437c878f0e3e147c0e68c1517ba33a4a1c83488273044c017809525960d8c1af84bf02722cd45e78c0b11fe2e546608199052e37245ea81c706a24134176862b29fe329a0e3c0d50982264a09cccbf090e23f2089c02f01af00446a440cd85ee3d3204ad1f9012a130401787c6812b00bc06b8d49005e145425f91f90982033404f8269041a035c259824307c2027c00b80ad0129035e14880cd805e1454131826b041a026c1868d9b00220b2c186402f897e111426087ff019a12e48fc84b301da04e401780d722d216a40e3827b02263f5c14786110c2e4b2c9c3821c8227044c50185d50136028404e8da4838f072450181c70ba90726135828f038f027430a8aa281af0dfc2e0826b0142035a017c291088a1ffc25f809f019a080405681c707020dfc8fc84b302720f94076827b012a18448a085d5005e083c1474095858e02520e3c0ad019a019c1e34139896612fc09c813b8046068209cc0cd22d203341bf91f9088a1ffc09c83c50022130409d9199180104ee2e0813a8273033425984bf088a04e40d08edc8273019c066837f23f23fb41a183c50aba04e409d81cd228203b406784450ffe0f1c05080ad04ce3fe418085972a0a2e1c868943b041a17fc0e38bab040608ca0e3c61d0f761be41588388827703348a091f901da53f47eb823b22d20a9c540837f0af60f1209cc0cd23f203b422287ff098204cc8cc86891fda04e4a7e8fd7047645a41538c9f1aa215ea09cc0cd23f203b42228113858e18442ea40cd888a1ffc26084bf06be033408984b9096611640d0935b0d12072409c809d0152403480c84df04ce3fe4135815b114a0ecc94e8229039a0a54965813b01a227bc5e181d70f52226437b870121821f0c30e81c708423f6460441d78c6619dc38081c7276a53d209dd2cb199e2f3c319870105562cf209cc13902760f042c441c9888a4efc25980cd097e4004236947b205250ec37741a18a0a0682089c8a3019a0d7c22287ff098212fc25984590352070c7eb823b1a2a009408581390bd6044a0e1c1e90382068611d81a0819b11143ff84c1097e075c00b81c300224e1c96580cd0966288400f84b903923f5a10ec229043a072a0e4c2290392072c714821d8c2a08741b7873d05f9081e4e58967043903360e18011098212fc0eb8017019a0d7c1a284450ffe50f4a20943929fe4d4c11482390d12081c0128ce51c3633742e2873d139615ec3d18f9904be290a0e1c0cd06be11143ff81c32a02130425984bf282e070c0eb80cd068a111432e80170bfe184430a8617046a33920e1c1d706be11647eb81c3048e042c22287ff2872332c786826b0152379a0ebc0cd06be11143ff81d7261a51020ebc4450ffe45cc30885ff097e12cc44281cd2596075c9c3824a846b4e1c9658bab058e08dc7d3896d18d6252411a424b8c2e18446728615068a12e4120c6c3043b2e546608ca719c228445ea41d7910a018451640cd888a1ffc066861522e6130425f80cd09660d7c22287ff002e075c1c083b3076a4a7410e83010522025c4ec421d8c2a15140ac820e83af130406684b30c2a0d7c22287ff08e2042c9a981d7041f0094a1c94d483af033430a88ae819b0d7c0668459088a1ffc7eb91d719660c2411c93410049033606684450ffe130425981d108da4d4c8d4830883a312cc25c84de819b07441da835f019a007c0df81bd13fe4b72066c4450ffe12e42598d1b004a137c085947b0272033404e80a900fe099a0e8c30906be11143ff943903a2346c012810b019a01fc7eb41d18472) (ReplayFast.packedGroup 6 0x35606884c10c0632c205dc60312b203443e880bb005e03547298c8901b60d5c5b28c61277618ac25b8c5481b748c466240d592b202ec01787d101aa11e42d580d10c3234cc5ba862b096e320a06ac619071218644ac87d10c0602ec811802f01aa03447be8b750c5612dc50440d58c0631447928e23052e1814317860301a217dc753861d0a1e1eec3d9843b096e316a05dc60301262a4c4ac87d10176024c55c85ab01a22a2423c862b098212dc54b40bb8c0603440498a8d1552262c91883570d29025e2b6832481270adc03cc249005b18640614025805a0084017844500f2028c092802501261cbc23880ab0bda025c25881710af2517c5114097805a01e4012802f0126130405580a3035e04c40d94025805e00b403c80cf004a13040108445097202ac0d781310966025c068859f0176345c2418c5e80f30b1c03c4097a59632e46f680db01aa025c2cf40d596562e2c06a8c6481b72e9463d80d51681025e04b84c917f626145c093d71649025e04b8b5512a62dbc0cb85ab111d025e04b8bed15e603562d59454812f182417b92670c7a16ac06d407980f21164016407980f200b401284c1005e111425c80970966167c05d80d501b610dc68b40db92ee2fb40cb8c6481ab12cc07984c104f6005c062c13b03d102ee8148fad024e40642364079805a00bc03c8f470b3e02ec1c88f4481773d1c049839d1e85024e19893f680f300bc01bc4b9086d00b6017844523f200b401b82c723f212cc926802f291a11142608025005a04340ac916d004201e405580a30152058c366833108d625f42f6945f0a1101e601791f9291a13042598159004211146f8813f007e1b34198846b0bda517c18489451e223d047d48fa71d2638942728417012500de23683a708dd00b625984b90042137a012c4c1013600bc016809d014200dc01280790972025c483859e804b00b401b80a1013600bc0128079a7ee0cc40d94025898200b401b809d013604f40768021060e028402080cf005e111425c84b3085a137c03c846b112200ec01283830dd20cf405d81c504f502ee65c92cb19ca0e1419d86e9067a0a540e29387031501e62f6846905ce230201bc02109820c1c050809b005e1114166812908b212e4259842d09be51c4a3d861705ce03d4284402d8982026c010802f088a12e425991f922fa45b40508045060e137c012815906624da423585ed05ce14242bf87aa80431304010802d005e008c2e184b3006e470c25f9028806f160c2a8402d804200b41798615088a12cc01b80bb018a035468d4037805a008403c802f05e6185422280370d990356802850507b5031603c8021005a0bcc01784450d9902ee01784b90042008c01682f300ae0314a1d8615088a47e444880bb054d031627e850503fe003c8b482cd035e3d2404bc10701a219a203cc4bf005e008c010802d003600641538057088a4dec0b481ff097210dc03c827f012e031400b804b058e0e7a062cbcf0591025e01e888080f300bc25c802d0042015c21b8023088a006c00c82a726f607fc03c803d271d01e6017801b02d2008c03c8113008a0b341cf40798036008c017826b02c6012c166815480af008401682f3004600bc25f84b302760a441f0871700ae0204135816302d2012c01e82cb0afe0c9c055839e80af008401682f3004212fc259813b005a008c30a802f07c21c5c1c28717052205a483e81e904d62204050838c805b008401684c1114d00b625f84c10966008411e8615135a140c8a29051007613d2011c021002205b401790b6804312e401784450042004425f8023086e1854ab8929d0c2a05a42be80bf0602192c29e80a5013e230c48b82688047008494e8ffb0c2a1114062864b004647e489f889308e1008e22280210c2a4a74259802f09821164062864b056600b404b8ffb0972015c80c812d26a605a40118d9f033a004472a89dd137a043c167844f00f2027c1ca816f01b6076449f4079937a247415680db042213640ed807909a1031606a80c523f103560108ffb005e4a7425f89170982220402b84b3088a52340ac8459012e05a400891450aba12e421b857d01aa0ab480c891d137a14041088e55008a4a0c4c8899b12a223b449f40d588ca403c06382dd0131031622280210c2a12cc2608ffb227e11c406b85a923a63f5c8b48cb3067a354202bd29d1ff6185422283ff08de44fc8fc4021888a1854010827b00ae0b2c33783212ae20c6c148832680af03c406240218982015c06a80f1097212fc010827f270e0b22010c05701aa008c010931b02c70074991916881e30a440d492648043035404f809d24ca015c06a8023022600bc01080f0822700740229168804300848be916881e3015c06a8023014200bc0b4809b004a03c4198838301eb15fc1d140f180ae0354011809b09720284012809d005e05a430a88c313ba1eac1a2833508b22edc2ae84631fae08a416e864b0b621e8c6094023805e111400d80230d9a12cc07840d580ae1854222889101ea035430a802f088a026c0898edd01421ba45a24113813618547878045013a346c93a40f58c2a1114ab840d58c2a00bc13480f523f212fc06a40f581e618542229172818b1854222957101890356025907c818b0a4430a8445017f346413140578596015a04ad44105ea0ba202bc095097e12e430a802f088a))))) (q (q (q (ReplayFast.packedGroup 6 0x19e41eb800900f900160be918b0ae600148784069803a019403780a31e920294053809b1c5a3a640369083238a19ec34d806925863b52034ce2d1d32471433e86bd1f7a15840c084651f7d007603780a51f42026c716806906f2006c00e8f6d070a148c39c8205000101be7db80a71f7a0e442cf406d9f4238b4035c24904a23b6c0f18f6c804704e4a44401999ca2e544f18ad51dce2d32006c15b02b2006404a400baa1e07846c04007800e0c940058879000e023401187bb1062181430e856d0176391443984fd001a1f6c38f936d03d616c48f28810801702ec046800700461eec7228873001a43340c88813001620c2006c83b104601bc04688311fb21c4481d800720c2008c3dd86050c3a1c149ec8217001a023c035938d276e458a035c06f000e023441880230f76181430e90610e0a4f6410b8804804701c40e6806b004653f405d40238e1e0234036802301b6205a011c071039a008c387800725fe20d42b5807e80e301c437c800701a20242038c6f9097a041a011c44f00d602ec011807100da1db48ec8747000e005c06a809301e9008e3c684b5004501ae035881310460774437406b8dce01ac03780eb04b616b443740eb8df203aa083c007004a024207ac4b710a503ae40593b5101903560038017096e218205dc007011a0c2c13d408d800e0234423409380e201ac2d591fa812320bc9da882080ff208497f883880471db4387806d00e2008c04892ff00fd02463b6870f106a4bfc011408d856e21ba03fd1d9106d008e0368071103a476440f40078126211c01180071025008e011809302dd008e01181d51045008e143809100da01ac03782590dd61acc8ee802323d6002c41684b91051008e048828700d601bc12c86eb0d664774372904500da01c459584b1103e476425c881c80170a5c035806f050e07540fd400790ee002c011808d00fe001c049806d00e201ac05d881f10321fc4595881d0876065c0b540bb81aa01fc42e806d00d647ac05d86b1105640ec9f640bb80da01c403580ba81ab023403f8007012601b403887f50ff21fdc8ec87750d6a410a005c00b10d2023604880d5011a01b4038806b23b21dd435a91eb1045035625c885c80170244049807f10ee001c036807100d6002c4328849104a47740cb86b10d5a1acc0b5903b208a041c39184390876126c42f84c70c224f3c237883326a6220c84a93b5062a1fb406781cd04fe47e4085826b06620114107400b80da01c400591dd0d5a41148f7808d90c601fe046807f104a01fc43b8007012612c43f88819165647740cb86b30e4647a485c407f812601b403580d5106201fc259884123d6037c6c9407f81aa01fc43b80eb106201b403891dd032e1ac4359903b0e464ed418a8311039a09fc176931304d6128c2508ee880ff12c441880d500da01ac07a86ff0d6647ac03f40f589624fb403f40eb906203540468093109203ac258886a81d74774358903b27da12cc42f40d5800e1fcc14b8007011a1ff443b860d000e42e426e94fb20060bb46e385b125e215743f780fd06e214f4439860b03f20af4a788532811b024c423808d0c4e02448ee86b5096a215c43780cb8bf22e32048c0070ff5023631384b50962215443385ab0bf201c403586c10e920fec1ab807f89663222005c093108d001e43b8093097a12dc43184c3000e01b4038862b098202342fe807f101a209c0058828811b18ac03680711016206c40e85af01a901fe00384c3098218ac03f880f10a216bc08e880280ff17f4261862b00da01c48ec876f0ee640ec3e58813284a16bc400400b8b5e4d82003c07100d601bc04184b7000e01fc0758e1d19d6002c98993bd02ba245400f80cb2976091a005c08301d601ac038800700160c14717400b80e203ac035808301ea38dc26184b7000e33ac83c8de500fe38d467a800b01220234047806d0c6e1304424883d10ca216442f82ef0876042458b869e81eb12dc003808301d633ac83c807f00e201ac1828e2f08da01c40358ceb20f237942e5809100e201ac291854d2aee3852075c4c3096e49cc814934900ff12dc0038083098601fc1f283e105e6137a03fc61100e201ac0378e1d19d6057433f84a9003e17d426f82470b2a2342003c4c3010601ac03880f500de387411c823d19d601fc71782e3000e18440758879021a211a075d0491886008c801906d09fe14f421b80eb00ca25e207ac4b7022612dc0418af901ea04941f240f5922a23243068306800f12dc041800701ea18341f288c9047a049416f8af881eb0c1c07a4113847a0f9207ac083096e001c08980f5024b0ddc9729239138d044e036806b00de0f9496c823d1bdd001e041806b0226001c25b807100de387467582e1047a04f4041806b00e233ac0378e1d05c238bc11e84b7024904f6675806d00e201ac03793132092131c2d881731c12047c3f387e50b1e1faa092c06b00e2172426f8e37202638d2089c113010605d46754113896e020c1f283770276474a086c2f71061041e036806f2182041c421886505b220da083d0c1208a01b4038806f23de127416d883c81eb25841f340ed89620f9206dcdc3102903569f091d8817747643b591ea8127004443b40258c320adc3018097004a024c05d8aac812f02ec644809708fa2d8205dc48316c2025e05d80d50b5615ac664809728ed) (ReplayFast.packedGroup 6 0x1e9c31987db01e9019e2fc86330e021e9c3ed87050c0e13dc94a936d212a0bdc8fb8337016e16dc2da811101d500ee3698662805b008400ec06d191e001401d806d032218640168067058e01d44a5898d003a246a03ac47901be2e0c5149393197501b601680d080cf00ec033805902d1019e3e8805e807b0a8c84b402d800a019c016805f0b0a057c0028619049212dc11e90cd010609a4838857b298a0b1c2e08f9d1c5a000413a81b7230a36a401e84c30385019e25b803b012e2f0c01d80970c32017c61b87d1150e019c59484c31ca5019e04b8c0280b311f403a403b897a12ec0c8801700be073430c90c7007634cc02c403b896218d4002847d00da185426d848120a200ec30c806701ee0b3444580df1ba23a5c2498e9480cf11f4122859e80bf001413d40599d4e2de200cc01924c9015e0f8862f07e90066598800f00320084072401985fe0b4c26282ff015250aa007c01103520014484800f0c26170c32582ff05da02a40d68005034e0e24087818f003253ec0b04019821e063c1188ba1199a267c5ee88830d964022007c011001e0c7c17f820b000a2f3c6728019000200d60fc8212802707940d8400f83520162006c6b9226d001600284c303a6003401a82ff000a056c261813b00260694074800f23a6020c7914013800a18640bb400d801a0014009800500ce0bfc02b805f01d1019e0d284ec80bf426460e40578986001201ac4ed000a18640d282cb063d004e260805e801f4be4074400d897a0016007812702b60014033816f0fa2003c31a838700da18ac25f82b713de1864006400f802600140078017039a056c00280670fa20adc31a838700da18ac30c85f713de272c0eb87a91d4e0572009c06702b618d4002838700da18ac00980570b8600d425d82b713de17dc00b8c99039a075a01ac005002600d414881ad064d015e869801380ce18647d8815b0c6a00141c3806d0c560adc4f7801300be015c04240138c3217dc33086772076004ca7a8b9321ce454a042c6191932320425f835c80cf056c31a8005070e01b4315806100ce02ac15b89ef010a017c33b8125097e3262042c61501560adc0ad806700c218d4002838700da18ac042802f0c2a310c17682b713de01840ad8635070e01b4315861916ea18748108d8f0f720a5c7538703057607340f7857b16b20a448864125805e0012055d13100cf001403384db086a06b4279406782b60adc30980610c6a00141c3806d0c56019c042ca7f024a300a033c2b700c2056c31a838700da18ac017805f223e181433b8c73001f0a4421881a900ce21c2006c9cb11f219da002c00d02d6001417f89ad0c2a142a002c005056e05ac30c90d3004230da002c0850156003400283850c2a1ba2002c085001a1864007949b02d2186400282cb026a27da042c00d0b8e05ac042829102e2003430c800f02d2056c1918647056e2f0c24184f31ca6058a042c16b02e212fc1488323242e0214321859704d6102c78793dc82e300342e3817109720034a4d8433014e0d94179905c82e3186421b84bf056e30da0b5c16b02df0adc0ad8991194a06445988bd30c2a12e419c8c8e82d70adc30c8c370c2a0496222812502cf12fc00b4005800a0e6a006c16b02b605bc2e1816705fe003481f416782b60adc0b785c310b601840b58a7f02ce05c40ba81730d062d220bac0610d062e720b9c5f70d821e9431987150456136c26b41718c321a0c20c416fa1a6059a0b5c16721a6059c0b582ff221d05ae2e181670976005c84c8167035a0a4413380a1275d059ea4d816705fe144c15b815b178605a430c806102c60efc61b416782d236b40b48613056e056c32585c310b6228c0308a7f02c7120c2b8415b89ba12dc8a5815b096a005c0e684b1056e42fc4f786190966058c3d48e5308f2447c6998ea682c717dc0eb862d15b22f320aec4ef16cd056e25a82b70962056c25984b700c2005c0e68ea7223d056e15b84b1165611e42598b1282ab49ac56541238246339418181f916aa065c4a940f5a6da4c1420f82f7052e1c943808667061e0c449da9035030203d20a6d425241e43da09ec4db026f27a4869412783ca005a092d005155e079c22d40e5a86a0bfc8a580e5001b05649ea800c80eb120c6444007800e01d208ec00722f1044e0039160821b001c24a4109800e4922083c00722e103fe003909281eb001c92e40eb800e4b1206dc0072481035600386568193001c34640bb800e1a1205cc0070d1502560038fea812734ac09b890881230d5c0ec85ab01fe178c2f2851f0ba2155a047c611089211c2046d057182d01fe292834f0e8501f62d685b880df18d40374077994a01be591806f194201b45bf8a25050212ec62d406f80de320c23b806c80df2c8c0368b7f144a0a0425f8c5a80db32dc0348cb50b3e32940368caf0b4a125c591929d0aba14a4512406d80da01ba038c62f017101be5918cab09ee1834801855d144a07645bf829721c607e445086f70c5e0b02036c5771b8101ae03b934e80d301a415b8ca480d301a45918221194a3df40b740698c063292032c2ff18424334327406381924d2a00ec20b0299002614e8eb0800b026c71680a7014a028c7de8fa100de0074087806500d2049c0358f491daa13a4716800502be0934216806309223eec20683ef00121d3c7ff40098e6a)) (q (ReplayFast.packedGroup 6 0x1dc0c8816900ea11e44c34023813602940114079832201dc109802503ca005c03c80970ace263464584bb00e9025e109809703aa01e40f2801700ee009430c857b1322323c67f84bb11f2360204bc025156501e60f2816680ef01e403b806080f312ec012809680ef017c03c823d09fa071401280590c2e0e0406880771eba0a8c05f80ad1fae03040f440d18976130c02f8079096a01a427e802500b200bc9fe85b101a2007c102921d0aba2e9c61284c9197d01e601280790976025e25f8c1e80f3017c03c809701d20344012805909fa186430b8447070240142fa82051b6e4d9c2ae85b1024e131c6128cde824f13f430b84470bea0e043788474812f01e402f802500b213f430c80690276081430b8381243a4d9c2ae85b1012e3f8c61282ed0992443c5e5409780be009402c807909fa04ec102921d0aba03a40e680d1012d01e6068802516a2049c2d8817300f21c2a093c61700be13f42ce9487004a01641c0855a81a3017c00e8513097e3ebc84d84b308fd01de2fa81c524e6071411e84ac80c318640e980c280bf017c0ba8127097e0184012807728ee05ba03bca7f00bf017c068802502dd017e0ba805f004a336c03090dd0f7601dc0688025131e00946468b3b0df24fb46c78ee480ef05d4012806121ba1eec30c8b930712009437c8d4700ee12fc63441779946130c4e84175897a009465f802508f213046474173804a337a068c02f01a105c611e801f1899053e7ef814e82df007466f40f5971e2cbc60280f519a905a650a801d174e18046458e450ace3b243e087b91d4e2eec3cd870312ba0d1c825822f0ec504f64918940812f025c5cb41398c4e3fbc2c38d5681db03b412b941e826f45bc74340ed84aa4d3435886b320761c8c15882530629029e31384c913a61f242eb9466814317f43e4409d81be14ea013c08306ed003686980a70b3e4a7406b92db004e004414980ed021e02747fd84b10c1a138426d84bd13ea11b426a813720a204b409482cf0142084c7ad84d906f60e644dc84d1001a3412053c0ed014e4a747fd860d077a136c4fa93ae81db029c94e82b304ed029e7fd8011058a1abc94e80a721a614f42be40a7827a02b426d859f014e027494e93bd25b605a4109409d83ca009e0b780a121a6136c0b7843502e205bc94e860d0c9a02b404e8a03004e12ec25c85c12a2a255409c91d304ce03b425e84b11a2a14fc0538011049201a4270859f074a2fa46a4810f02e6167c636897e82e705cc7a8838f29a238ca0b9c1731aaa124c6d741739f460854109417189e205be26d84f3002206ac6a4416b91860f1c2cf40a78146029c9d7409d813a136c94b409d813a09aa076c59701d90276050809d275d035606a873282d30e947ad88bb07420e2c2304163896201a20b0c02f088a45520aec62b0225056e25a806881a30164012c0d1097a0092037c4b300d101665c980590172130403741599fbe03d2037c06f0b3d04be2648113896e01a2082c41f022501de64793ed132101be23e8c8e80b3063415b859f00ee01bc02c8017039a120c5c18b6b1d4d016603b859f097e0162037c077056e235c260807709860d9430c859f086e160c03783a280ef04140e684b9031a0adc30c859f08fa2dcc83d8ea680df01bc099812f1d8d01be2cf806f098212f402c406f8b3e01bc23e82b7191d01be04d84bf23f2005c01f80a5140501a6037801100d101be5fc8b2316fe32940378cb700ce32942d580770986316a033c6270bfa019a092c29705ee1bea088cbc50425042602a853080d301a465a40cb8b56189c7358427019501de5bf81091646044414b80770c4e260ca8784b91905044608484bb044101b61a9859e80cf019c0364109994201dc5bf898302122fe45918213032e0bdc14b86fb03b23292084c011196a03446524103832e508201ec5f90b56032c7f98c3b2016199c2f18f9a803f141400f823f007a06ec0ac40b981a2302405c801d097e02e400e8021024d02e60688cdf04f6034430c8111024a040c05c930524ce212c3ed87dd031e1be438787071396271465f810929be05748a28ee3064a181410b93d907f10426114823d1fb22f4a05cc15b04f60344084811102060bdc2c286050c32272c4e293fd064a21b41fc8217050a0a7405c415b81a20bdc088812502b6488c0c793f3098e16c462287db0df232fc0aec61920f613cc2178017039a4ed4906415b85ee181438e946902b5040e302926b020616c40adc4c70aba18644e587d520f5049606889908223042417b827b0c0a187438587d70f721f0c3818725061e09cc20f82f70b0a488c0c085bb01b71c6c3bf80c901b6014c15c4109824a034417b85230c0a18644e5832510da264430e870b0fae07e43dc85b523da1c0c0c081930212319c15c869b0221049629186050c32272c721411185424afa03cc63516a218641c48bd303fa01e408840b9912a1a1c4eb841f0b7606043bf80b882232e4c604827b0222148ca62411583020252088c6010b0a334427e812502b6460c32487110e2a1c3c38387e10e3e51141d8863b20d20c441378115016604420adc585045216742d88d410f6a2252092c60124d23da4830926b083e06d43714111883e03aa07bd2c3238e4ae2072c51916e502de1c482130f7a285a055c45526c5025e7538b36810b335c2d98cde80db) (q (ReplayFast.packedGroup 6 0x4c01f818e805f10dc09d8ed3023604646d380a31e8d004e01f8013019e00bc03783890bfa022c1589095010a075403c408b8c5600fc01784bf024e401a009c06f088a47e401784bf007e022c009819f0c2e16443e28aaf094e100c27e82cb016e01640ee8f6a811701bc31591f9005e12fc01f8345024e022c0578005033205ca057d1f906c611141c08afa811701bc315803f23f20d14002802f097e049c2ae80b7201500fe22280110c22022c801914123f2130425f806f068a18ac06b803f005e15dc1b183b3078205849108c9925a611c4085812b294202bc4868b47042502be2ae8deb20160a4c4e281951ead00fe801803f0af901165958935019a24c201fc08b097e47e48a080d7088a130425c8011086e00fc397812d025601140109221052602ba022c445007e07449b4403f811612e425f84370a4647e4a46916d2006245c037862b068a157422284c100220acc19882a9201e1b348e182a7007e01141df80c7017a09a413582e3015207844c885f9201604f472887c90c662cec4a7815912c502f6315855d052603cc05e89c51ece0eac6b840f3934e2a9c0fa81f703da25aa063c08b23f2111419886cd008a00fc25f948d22da0a9c80182b3097210dc3089141122e004401083ff0c960a4c23282dd018e16f40fb81e714d1022e06b84b9088a1844079846f01164f7a079c0f3098246648a0408b8982078c008800d1ff600840988133052612fc21b808b015d079e12783ab1ec1078e3088011088a12fc01780d70982022c14981e31ff64a740948131026611c41db80ae83c7184406b8445228204a40e8846e83c34a0c1d58896834724dc5748b0d10962b220c7c5831ee9060e315816282f301dc1c480ab015a02e4082826506ae0012061c0590c52515401640ab815607842d580048157130403b84bd0982044c0f0838901862c6c0f180a70136060c0a0862b0f06063c04393630156033c61783fc81870784089862b09822c6c3e4904503c601dc8d583ed0712030c212818a8187044c31584c116361f2482281e303c201dc8d580c307da19843ad8c19019e060c0a081a3010605e20f1c4bd0226078c0f3809683c7131c0f141eb88f6062a0f1c0a71bed074e22e816a8027272c2bd82cb002506de4a1845503a505be02b817282a3006401240a78226006405384c3024d02fe1ec8076814f00643158089800a00b41c4816f27e1006626184bd014e006417f82ed036e130408980050172031404d86290bf216946da81e28033022405384c305220062044c0a7236a02241148005220a06da044c005036e13e42d280a705d20b940a081530bda0544044864d0c96131c2d88771017d054617285ed0be605441638fd7014a02a4a5691b3012506de053824902be01648668027047a020c4e5820b0af6019416380011f3a38b413a81b7230a008c6d44067812e031401680670711029e25e8113012e189c00285f9014e130c0f5823d23e20ba42f882ed23ca026c08285b1068107ae02c84c3014e025c04d802d01720f54264800509f217e430481eb0bca0a5491282e70ee60bb43ef9376814f026c00285f9012e05041c480a700b213e426084c90c4e00b403b8609052e10ec820944a83d702e41ea84730876130403b40a78712025c0a086270986041405392e50b6207aa053c4c3020a025c0a080050bf20bb405340bf8982060c05f41eb950a02820f3c4c90135078e69a807683c3130c05c41dd87aa02e2019c4bb000a0414109817303ae00cc1c441d7897212f4008817483a717e421441c9800a07641c441bb973206ec10941c7a2de42c20e2c38706e9070e1b9859e837715a42cf41b58ade167a0d9c3550b3d06c61d7859e835f124426241ad8922137a034c4af00d106ae1ee806883530f7c034415382a601a20d3c44700d106962fc8e788343182c825411d882604720cec34f0b3d06564a5891b03f226320c8c56304d9063626e806882a30a940a840ed832e03b2002c00519b9048e0028122802700140094093800a024a0c5c0051211036600280d882ef00141644175800a287a0b9c00519c905be0028b2c82d300149934167800a397a09dc0050cc9049e0028ea2820b00145e740f5800a321a074c00528b503960028e9c81a3001443a40c5800a305205fc00518a502e60028c76815b00144cf409b800a333204bc00519dd021e0028bdc810b00145354079800a278a03bc005193501d6002938680c341147ef84990f59017e84c932c80b30014674402d800a2e82012c005157d00760428cd0802f09cc0824005805a001400e801700ee009430c89cb19be2f4c0bb8388805b017c034802d00c2016400e8077004a18644e58bd318120bc499b4061897a005a02cc01d00ee084c0128cbb179a3b245c1402d804a337c002c619000a00b4061401d802e0164260801c80bf12dc00b4059802e0164261806080b3017c11e801702be01dc1098619139615ec25b8b9b0f821b5402c932d00ea022404380c480eb073411e82490b0a09fc1308223044e284c18b90d91f39016630c8077139600945cd87b91fbe1f0c2bd820b04260b1c07a921f1725005e03c802500b200bc00b819100ee18644e58e470dea252c5b984ef00ea12ec5b34017804a01e402c802f01ca064403b8213012e12ec00b81cd29863a9a04bc02500f2016401780e50172) (ReplayFast.packedGroup 6 0x2c6422a8fc307662602015c033002a003c015812b014622f41898a351d3604846d5402b808200cc00a8059025e13840af80430c6a003c74d8f4b1f92047c45e812d1b5600ac0248f17035a0112024c46525b23f146ad8fc6808b02d40718be0808300cc00a8059001e00bc00d812d0082011401b804790962b4a022c0070002003c2708e5501fa24d40228931121e117c17b8ef71d3636ac14a829d07b2115449982e500be3f0c30881cb1b3d010600384cb099a131c270800f1caa18d408780451e9a011c020809f112e15d41ec8f55277e172a023c3d91eaa082c96d88b48083139479f8e631e6e35ac06e810c8037001c00d4033800e18d41834015800e18d418380148053001c0144015800e0054014c10f00370b1400740158002003c45e8015006601641ec8067026604c40148577003605941058f368037000402c800f117a005401983d90266019c01485770252006c10581651d8500a627083cd07960124198802907a6018a014c3cd07960cc402493112879006e000800700b2139445e801500660f642fd806709c218d43138577005224ec6eb805b0036011c0248041041201841ab81a308160f3c0ad83e923561dcca7e87990f95016e07c931103bd00a60008059001e22f401983d90aee187c09981310252057c261820b0052018402d81650201016e0bf805b0cd619c434b86bd1c7e0bdc0cd40619f2a0ad456940298766358430d4015917a019c0078131025204cc02c8dab1dae3d2c034806107b2153c014802f1f8a3f0c077801480c3018402381e50b8254040f44069800e0b3c02c89bf138626ec0cb890f1da23c5c455815280cf084c003800f0262016451a8f4d098e04cc6d580651f96019c7b7806104360f640aa8bf280cf000430f875519fa01ec67e804701f217d40e984c30c3501966d581b1043201848398f8e80c336ac02fc0011ede084410f8f8f1f9615dc105405980b22caa02ed003000101665698043097a00bc2fd86270c1200dc25d87a90c7a231c19b404380862b4a025c06d1ca1010e17b8037800e2bc2019c00717e60bdc565402f803224e2016c013153d008e01181e4804b004c1b54019991e0064644800102c618ac801855d163212ec1098f710cb1006600c800717e6065c003800117e6327458c8b7904264a740a6829703b2157454f88d50df6325c17682ef135a2efa00cc00717e6065c2fc8b7924ce2bdc264815b1ee10046036837c801f4504000400b9ca22cea003c011000100162fc86330f9230ec38a814e8007067406540018026001c0008005012e000c078802e800b189c03b85fb0016001404d87c9208a0004017802d0c12003c264843b267a3afc03083cf02820a5427a813900b1003e31a8001005e00b403b85fb000a189c3198701014e012c0e6838902ea4dd2000c389010e01dc00080ad0c5a00146df400189860002005c4bb0003002c12480770bf6001400080970c4e003c0a884bd010e026c0168a110225003e1c480050085002e0028001012e189c04440078712001c055800502d24d8ca068087006e000425d817701b209fc0398ff90185001e1c480ab02d200149b1800a800b041400284bb000d00160028077005a084c0078097071201dc00c843b02b50066109802d000a438c37f875d0dee0a5c30480770c5e18c42f3850d08ae130c0ba400f8b4a01640ad87d1071210ec0b74007817e026a001c00309760006019800100320e24003800f05220c8c1768025265a2b1c60e4025802601dc1c4800100ba02b2003c01300ee001c0f5801900020b3c01982910e960bb4012805f1839009600980770712185400384e100020b3c05681af013a069c0c68141026e01a200cc389000218b400981051636198481d8019004900ce1c48001020a18b42fe86330e4a1f2486080c500660094000838905320414316921b039a4e6c016403380020e2414c81050c5a486c7af802c800f004c00381788033449410940078172026c0b1838901a200040eb84bd006602b400c800700b100660eb8163059e184c2e1911d09fa0bb43248229038e168a000c001001700bc04340018002021c0098059020a00641c4862900850006000862b010e004c08280a7071201942fe86330e4a02b4062800b00ed00060b180870226433411e820b139615ec03282c70002048c04c8f4880bb0a6431681052a1d012e1c4801902b653f4074807500de010e016817528a900de1838019006e00fc11e82e505d2010c1bb8ff90752029405482c7012604fc4924043847a0b9415282e90086246201fc23d07a217c415285a1060e0ba401f8043810252840d49438807f0a8c1bb815703d100de0728067000900be0538389002605a403b8025015a00b401780c5212a1bfc3598037013603b4035862b02b602e201bc0250306515425d8166805f00b4009838902d2425481d802f01ea0092017c5fd28aa42b43138097031a173a010c2970c121a1a009c03f002641ec01f8021059612fc01b802f009600fc01084b9002610dc09d83691f7a01742bc402f807e004c010818b0972130401b84bf23f200bc02390248043004c01b84450b82010c01b80130b8200fc03c85830042001468d81c1037e06f4a888023028e0d147288a2700b101e60f28037806e00fc00984b9097e04ea01bc4bf00f2004c01b4079807e01e40e4821280f3)))) (q (q (ReplayFast.packedGroup 6 0x106c02a81f301aa071200ec0050036043c10984f70ac6076402c8057087a10fc0fc81d90ac6182c14b84f706b2114c9ba92930ab21bdc02787050f2e0684a3f82bf020e1914496869b031206e420e89de800b00141094009800e07e4004400b8afa0172004c2f726da22543ee85e30ca90016599800900a200143cc804103ca00dc0c2805d0aba01ec59f8cf900022cac03c806b07b1002602880050f3201742ae862700f60024035806d2015002602e800500f6189c3cc855d00f10016004800b0b62001c59c8005003a2b8c0098b1900ba01ac03680370aba394459d94df2386130c11483cf035600e449f401d802601740038b3900d62c642ae802f009500160098b1900ba001c59c806b00da00dc313855d0f52394459d802f000a2b8a005c0131632002431a862700ba15742fc800b15c6019c00e806b00da008c3d48a188047061c0098b19006e130c0ad8143127d007600486350016019c5718b39003a2b4a005c013163200dc313805d0aba002c59c86db1612130c25d815b127e2cac26480468017004c58c862700ba1574035806d00160174035855d047a4ff427e853d1fae16840e680250046402c0b584011c4500be2d8800727fa2ce2004c013167e017401f8045041600bc2ae8e51167605945698b3900121ea44b381910c5a34042d88ae307660ef489794fd047a03044f5400995a6182c0008b2b006e130c004893e805f2cfc009805d007e0114029802f06ae2c2401d8b3b204218a40008b2b00ba15742fc803715a624fc59c86c1273e1e6c1768e170b6246d201dc001165600dc0b28ad3127e2ce43058009832e00ec13f817100122b8a01dcad300ba157401b8aed062a2b8c390803b29f9014e26189cd00a3004c58c403f80260144036803f00fd014602e857d0aba2cfc03a800a8053004c014400d801a058a01cc43b045900d632c84c31e4900860098c9c803b158c27b844c802306d4008401583b2282c17b8007052e438c0ec84410dee04948bb841f0e060604139903501b6085c45885ba800f084c00a8563000d005600a8b92800f084c00a8627016229a456983330cb2001c5b64015802a007401b4015802a00741098b5b1665005600e85b30b62005459d8a57203a2ccc17b85230c6a084c0b282090ac601bc7c84015803a2ccc10984f70aba0bdc30381f9002a014402a93f4802b00840fc82f7002a0ae42fc84f7006a0a74150829f03f2157417b85b50b6e181c01c85310f3a1c94188811901d500e607e800f0aba0dc42368471098e069c933930502fa03ac3ed87dd0326045c05d876d0da6089435281db0296129424f40158bf213dc010803505420a7c0fc800f0aba0bdc00e85b30b6a16dc30385230e0a1c2433387070f161e6c3f08721125a4c14187831106e2131c0c080c90dda1cec009846b034e0694762811d002a00e40e180ff03b606cc28e40398aba07141e183bd0656147410d8d85041a364201ac6070c4e1ecc3828c66804313dc00782f70b6a16dc30384390bca00840fc8c6713ae1c24263879b29de24b2010c5e50aba0bdc3038021057a1c24044879b00a60422010c439001e014407e905b011900762da85b70c0e189c2fe8297003a13dc010805d0aba003c01a82f7010e014c0fc808923ee03f4046808b098e1c7c3d9843908dd00d600e803500ae084a01ac08100ba003c2ae8021003a13dc2d986270b6200d429582c10dee114484a40358aba13dc14b86070c6a00d4298879d0cce00e415d405985164ed201cc2ed00b200e4972807680432b3400ec05b05ee007414b8110803b0a5c2d985b50b6e148c31a821303f2016c17b844118ce0084382870703021be43878721276a0c3c0e78073003a21b40498bd2803b16c4047801c81271bb4a67408f80de4b92045c31101160c3a046d26724d6022e0be80948113199c38387e10e42414c1888115061d021e27b829705ee181c01082bb13ae060438287090e0e1be43cd872121c614c418780550129019659c8b9919a22354671400f80ca003a025cb3b00962cca042c23d05d1007e2ed8070800f130c4a8804304262b4c0ec800716960bc43d8814902b5001e5698d8f0986254402186350c4e001c11e801f16f212ec6268279171209fc081403d83b2264200bc12514ee3c0c50591770302014400b400d800218ac006808500da084c5698b3f036a0bdc304803d09762c22042cb33001b10ec0068085069a12ec634408588761d7c5c9400d80da1d7c10983b90aba00340dd40818026018203dc719028901e6676865909ee2ce2033ca35167d018e2618c68807f130c017400d80c6019a003c007007d0006006800080e301c40004077800e023203ac001000e05b2039c007138901be003830680d741b40004069a53a0002033c6210001019630f800080c7183c0004061800e2fca02fc00712c9016e0038c0880b3001c6084049800e303a022c5770001010e0038b528083001c1494039800e29f2019c00717fd00ae00c897a805300644bf40158426016401980151d3600ac76b8029016600e41ec802f1596057c073868f0d2e4b0c5f584eb240a1eb201cc0010066005474d802b1dae00a445e800f016601047e58065026a3d2c96186990d4241fc39d80391f860ed47e2808f1fca0fac07b8e31080a52ac7e340418002016401980151d3600ac30884e10c6a) (ReplayFast.packedGroup 4 0x8c0304007800e016c00d810f0012084c0038005001e138400e84bd129600f400b401d801e0004012400f8012001c4c88007197e004c0038c8f000a084c00e8b9309860174007855d03f2009c6398cd70c5213ec16080a0804f0a5c02e855d0226009c0179095276a038406981cf03f2182c436806317a60bbc5768e89299a1a1c142817b0e0a139483a876d235500be37b8703299a2f4a013c027010607347fc93b504fe30aa00cc013191d0026009805d0aba057c00c800501be084c00e8007001200945c9860b03f24fb420886fd05da0bbc3cd91b50b62385c66b89ad17a50026003805d0aba084c0048b92804b001c66f402387b200ca00ec213000e001402e855d003a008c0fc875900b5008e0038b92803b001c559401180263142003c0070052130c00280070426004c0ec85631ee203ea003c005000e037c00e89510022084c2b1801d1746189c36d90a08023001400380df0426158c00e84f7000a0764038803512a1001e002821303b2158c00e84f70bfa02442ac871f000e0004158807100862e245b686ff0e021acc319840f1b1e29a40ad84c312a24c5c545819702822d2c18882ed0109001e0ec80310ac607642ac84f70c5e42a400882b106960d6437b8ba30c0e001c2fe829b087e179a003c7db0f2e001c31c852d0a5e)) (q (ReplayFast.packedGroup 3 0x196200bc05d042600142ae865900ea130c64c40038002000c1ec8cbe802700040058213000600140088013002e01d41ec8aa6802f18a466b4013800a084c0088629002601d466b40138012227c0f2804119f100462ed81d900e1000e005800500060064034855d0426076400f887d03b201f400980750059000e0108019000a084c00681d90006130c00840138026325a007c01319290036009800f005600244c883d9001a32fa007c05d0aba0014004800b042600a403683b912a2005402688ed134224bc03a899a8013001c004805d008a0122004c01300b60184002806d001201742ae8213077212f402f40098026) (q (ReplayFast.packedGroup 2 0x7640088cc5001e2e640328333036e31bc6d184c302b6265c545933517b209fc0b8400b8426334400a8b98800700340ae80030426003400480050016337c5c98441097a306a005c0050012003402e82130006157432c85ab00160054850400b898631e2001c00b00ba084c2ae800d000a004c00180171d66) (ReplayFast.packedGroup 1 0x601ac0038001000a002c0044001800e33446738009000a000403482130aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31971 : (runProg 6 (evenMask 217) (s31971,get4 s31971 0) p31971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h72 h84 h90 h91 h107 h108 h110 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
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
  have good : Claims4 f s31971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4147 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z942,(R (R Z5132 u84 84) u114 114),Z942,Z942⟩,⟨(R u110 Z1952 110),Z5636,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z3019 57),Z6935,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u72 Z285 72),Z4740,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1183,Z5250,Z1183,Z1183⟩,⟨(R u44 Z2258 44),Z5764,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3380,Z7100,Z3380,Z3380⟩⟩,⟨⟨Z514,(R Z4893 u114 114),Z514,Z514⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5363 u90 90),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u121 Z2548 121),Z6419,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z7331,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z5030 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1799 107),(R Z5486 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6807,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3757,(R Z7589 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4291 u90 90) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R Z5166 u84 84) u114 114),Z989,Z989⟩,⟨Z2030,Z5659,Z2030,Z2030⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z6981,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),Z4772,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R u57 Z1251 57),Z5285,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u110 Z2323 110),(R (R Z5820 u56 56) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3430,Z7147,Z3430,Z3430⟩⟩,⟨⟨(R u44 Z561 44),(R Z4919 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5393 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2586,Z6733,Z2586,Z2586⟩,⟨Z3616,Z7398,Z3616,Z3616⟩⟩,⟨⟨(R Z783 u8 8),(R (R Z5055 u56 56) u120 120),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1831,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6839 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3801,(R Z7695 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2100 57),(R Z5696 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3254,Z7042,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z422 65),(R Z4805 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R (R Z5311 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5841 u114 114),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3477,(R Z7217 u28 28),Z3477,Z3477⟩⟩,⟨⟨Z599,(R Z4951 u90 90),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5417 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6754 u28 28),Z2647,Z2647⟩,⟨Z3665,(R Z7444 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5076 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1860,Z5559,Z1860,Z1860⟩,⟨Z2851,Z6886,Z2851,Z2851⟩,⟨Z3862,(R Z7768 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z165,(R Z4627 u114 114),Z165,Z165⟩,⟨Z1114,(R Z5212 u91 91),Z1114,Z1114⟩,⟨(R u107 Z2230 107),Z5733,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,Z7075,Z3327,Z3327⟩⟩,⟨⟨Z460,Z4854,Z460,Z460⟩,⟨Z1487,(R Z5336 u90 90),Z1487,Z1487⟩,⟨Z2454,(R Z5862 u114 114),Z2454,Z2454⟩,⟨Z3524,Z7294,Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z4985 u114 114),Z653,Z653⟩,⟨Z1751,(R Z5453 u91 91),Z1751,Z1751⟩,⟨Z2669,Z6782,Z2669,Z2669⟩,⟨Z3725,Z7507,Z3725,Z3725⟩⟩,⟨⟨Z887,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z887,Z887⟩,⟨(R (R Z1919 u69 69) u103 103),Z5586,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5140 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u110 Z1968 110),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z3031 57),Z6940,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z293,Z4746,Z293,Z293⟩,⟨(R Z1203 u8 8),(R (R Z5255 u56 56) u120 120),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u44 Z2262 44),(R (R Z5771 u56 56) u120 120),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3386,Z7113,Z3386,Z3386⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4901 u56 56) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2561,Z6715,Z2561,Z2561⟩,⟨Z3577,Z7342,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z722 7),Z5038,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1819,Z1819⟩,⟨Z2735,Z6812,Z2735,Z2735⟩,⟨Z3775,(R Z7594 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4331 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5172 u84 84) u114 114),Z1023,Z1023⟩,⟨(R (R Z2054 u8 8) u56 56),Z5667,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4778 u114 114),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1296,Z5293,Z1296,Z1296⟩,⟨Z2334,Z5828,Z2334,Z2334⟩,⟨Z3446,Z7164,Z3446,Z3446⟩⟩,⟨⟨Z575,Z4925,Z575,Z575⟩,⟨Z1659,(R Z5399 u90 90),Z1659,Z1659⟩,⟨Z2623,Z6737,Z2623,Z2623⟩,⟨Z3632,Z7403,Z3632,Z3632⟩⟩,⟨⟨(R u72 Z801 72),(R Z5062 u84 84),(R u72 Z801 72),(R u72 Z801 72)⟩,⟨(R u44 Z1835 44),(R (R Z5518 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 Z2781 62),(R Z6846 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R Z7738 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5706 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7054,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4809 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5316 u90 90) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2404,(R (R Z5847 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3501,Z7233,Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z4958 u91 91),Z609,Z609⟩,⟨Z1718,(R (R Z5425 u91 91) u114 114),Z1718,Z1718⟩,⟨Z2656,Z6763,Z2656,Z2656⟩,⟨Z3675,(R Z7451 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u108 108),Z5565,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u120 120),Z6890,(R (R (R Z2875 u87 87) u103 103) u120 120),(R (R (R Z2875 u87 87) u103 103) u120 120)⟩,⟨Z3873,Z7788,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4663 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2235 107),(R (R (R Z5740 u56 56) u114 114) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨Z464,(R Z4862 u114 114),Z464,Z464⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5341 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2472 44),(R (R Z5869 u56 56) u120 120),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4990,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1761 u114 114),(R Z5459 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2676,Z6787,Z2676,Z2676⟩,⟨Z3732,Z7520,Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5109 u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5604,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2955 121),Z6916,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4231 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5149 u84 84),Z973,Z973⟩,⟨(R u7 Z1986 7),(R (R Z5647 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6954,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4752 u84 84) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u72 Z1222 72),Z5264,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2295,(R Z5777 u114 114),Z2295,Z2295⟩,⟨Z3413,Z7127,Z3413,Z3413⟩⟩,⟨⟨Z547,(R (R Z4906 u84 84) u91 91),Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6719,Z2570,Z2570⟩,⟨Z3593,(R Z7353 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z761,(R (R (R Z5044 u56 56) u114 114) u120 120),Z761,Z761⟩,⟨(R u44 Z1823 44),(R (R Z5495 u91 91) u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2744,Z6821,Z2744,Z2744⟩,⟨Z3782,Z7603,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5176 u84 84),Z1044,Z1044⟩,⟨(R u72 Z2069 72),(R Z5681 u114 114),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u62 Z3188 62),Z7004,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z387,(R Z4787 u90 90),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5299 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5833,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩,⟨⟨Z584,(R (R Z4937 u90 90) u91 91),Z584,Z584⟩,⟨(R u65 Z1689 65),(R (R Z5404 u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,Z6741,Z2637,Z2637⟩,⟨Z3642,(R Z7413 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z811,(R (R Z5067 u84 84) u114 114),Z811,Z811⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨Z2825,Z6858,Z2825,Z2825⟩,⟨Z3833,(R Z7743 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5198 u90 90),Z1088,Z1088⟩,⟨(R u44 Z2140 44),(R (R Z5714 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3263 u125 125),(R Z7058 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z446,(R Z4832 u114 114),Z446,Z446⟩,⟨Z1461,(R (R Z5322 u90 90) u91 91),Z1461,Z1461⟩,⟨(R Z2424 u43 43),(R (R (R Z5854 u56 56) u114 114) u120 120),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3509,Z7247,Z3509,Z3509⟩⟩,⟨⟨Z631,(R (R (R Z4963 u56 56) u91 91) u120 120),Z631,Z631⟩,⟨Z1725,(R (R Z5437 u91 91) u114 114),Z1725,Z1725⟩,⟨Z2660,Z6767,Z2660,Z2660⟩,⟨Z3691,Z7465,Z3691,Z3691⟩⟩,⟨⟨Z869,(R (R Z5089 u84 84) u91 91),Z869,Z869⟩,⟨Z1873,(R Z5573 u114 114),Z1873,Z1873⟩,⟨(R u57 Z2936 57),Z6894,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3877,Z7809,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4697 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5227,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5746,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩,⟨⟨Z479,(R Z4877 u114 114),Z479,Z479⟩,⟨Z1557,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1557,Z1557⟩,⟨(R u110 Z2495 110),Z6029,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3547,Z7312,Z3547,Z3547⟩⟩,⟨⟨Z679,(R Z5006 u114 114),Z679,Z679⟩,⟨Z1765,(R Z5465 u91 91),Z1765,Z1765⟩,⟨Z2686,Z6795,Z2686,Z2686⟩,⟨Z3738,Z7539,Z3738,Z3738⟩⟩,⟨⟨Z919,(R Z5115 u84 84),Z919,Z919⟩,⟨Z1931,Z5613,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4263 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5153 u84 84),Z980,Z980⟩,⟨(R u7 Z1993 7),Z5652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6971,Z3071,Z3071⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4761 u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u57 Z1242 57),(R Z5271 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u46 46),Z5785,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3424,(R Z7135 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u44 Z553 44),(R Z4914 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1638,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1638,Z1638⟩,⟨Z2581,Z6726,Z2581,Z2581⟩,⟨Z3610,Z7374,Z3610,Z3610⟩⟩,⟨⟨Z777,Z5050,Z777,Z777⟩,⟨(R u44 Z1827 44),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2764,Z6832,Z2764,Z2764⟩,⟨Z3787,Z7632,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4399 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1054,Z1054⟩,⟨Z2083,(R (R Z5690 u56 56) u120 120),Z2083,Z2083⟩,⟨(R Z3232 u64 64),Z7038,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4793 u90 90) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z5304 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5837,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3470,Z7202,Z3470,Z3470⟩⟩,⟨⟨(R Z594 u108 108),(R Z4942 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1698 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6750,Z2643,Z2643⟩,⟨Z3649,Z7420,Z3649,Z3649⟩⟩,⟨⟨Z833,(R Z5072 u84 84),Z833,Z833⟩,⟨Z1851,Z5544,Z1851,Z1851⟩,⟨(R Z2847 u56 56),Z6869,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3858,(R Z7754 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z161,Z4551,Z161,Z161⟩,⟨(R Z1097 u30 30),(R Z5206 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u110 Z2180 110),Z5728,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3322,Z7068,Z3322,Z3322⟩⟩,⟨⟨Z456,Z4845,Z456,Z456⟩,⟨(R Z1471 u30 30),(R Z5327 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2428 107),(R Z5858 u114 114),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,Z7266,Z3517,Z3517⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4973 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1732,(R Z5447 u91 91),Z1732,Z1732⟩,⟨Z2664,Z6776,Z2664,Z2664⟩,⟨Z3708,(R Z7491 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z879,(R (R Z5095 u84 84) u91 91),Z879,Z879⟩,⟨Z1894,(R (R Z5578 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6899,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3881⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4727 u56 56) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1145 7),(R Z5241 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2254 44),(R (R Z5751 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3373,Z7096,Z3373,Z3373⟩⟩,⟨⟨(R Z491 u90 90),Z4887,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1566,(R Z5353 u90 90),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6359,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7322 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z699 u94 94),Z5014,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1789 u43 43),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6799,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3752,(R Z7578 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z926,(R (R (R Z5124 u56 56) u84 84) u120 120),Z926,Z926⟩,⟨(R Z1948 u46 46),(R (R Z5629 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6927,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4151 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5133 u84 84),Z943,Z943⟩,⟨(R u110 Z1955 110),Z5637,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u72 Z287 72),Z4741,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1184,Z5251,Z1184,Z1184⟩,⟨(R u44 Z2259 44),(R (R Z5765 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3382,Z7102,Z3382,Z3382⟩⟩,⟨⟨(R Z515 u43 43),Z4894,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5366 u90 90),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u121 Z2550 121),(R Z6563 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5033 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1805 107),(R (R Z5488 u91 91) u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6808 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3759,(R Z7590 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z992 u28 28),(R Z5168 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2041,(R (R Z5660 u56 56) u120 120),Z2041,Z2041⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6987,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z4773,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R u121 Z1279 121),Z5288,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2325 110),(R Z5824 u114 114),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3441,Z7153,Z3441,Z3441⟩⟩,⟨⟨(R u44 Z564 44),(R Z4920 u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2613,Z6734,Z2613,Z2613⟩,⟨Z3618,Z7400,Z3618,Z3618⟩⟩,⟨⟨(R u72 Z795 72),(R (R Z5058 u84 84) u91 91),(R u72 Z795 72),(R u72 Z795 72)⟩,⟨(R u44 Z1832 44),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2771 u125 125),(R Z6840 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3805,Z7705,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5188 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2102 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3255,(R Z7043 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z424 65),(R Z4806 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5313 u90 90) u91 91),Z1439,Z1439⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5842 u114 114),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3489,Z7222,Z3489,Z3489⟩⟩,⟨⟨Z602,(R Z4952 u91 91),Z602,Z602⟩,⟨Z1706,(R Z5420 u91 91),Z1706,Z1706⟩,⟨Z2649,Z6755,Z2649,Z2649⟩,⟨Z3670,(R Z7445 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,(R Z5560 u114 114),Z1863,Z1863⟩,⟨Z2862,Z6887,Z2862,Z2862⟩,⟨Z3864,Z7771,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4639 u56 56) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5214 u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u107 Z2232 107),(R (R Z5735 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,Z7077,Z3328,Z3328⟩⟩,⟨⟨Z461,(R (R Z4856 u56 56) u120 120),Z461,Z461⟩,⟨Z1490,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1490,Z1490⟩,⟨(R u44 Z2459 44),(R (R Z5863 u56 56) u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3525,(R Z7297 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨Z1753,(R Z5454 u91 91),Z1753,Z1753⟩,⟨Z2670,(R Z6783 u28 28),Z2670,Z2670⟩,⟨Z3726,(R Z7512 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5100 u84 84) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5588,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R Z5142 u84 84) u114 114),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R Z1973 u118 118),(R Z5641 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3033 57),Z6941,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4748 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5258,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u44 (R Z2264 u43 43) 44),(R Z5774 u114 114),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3388,Z7117,Z3388,Z3388⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4902 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1606,(R Z5371 u90 90),Z1606,Z1606⟩,⟨Z2564,Z6716,Z2564,Z2564⟩,⟨Z3579,Z7347,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1820 44),(R Z5492 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2740,Z6813,Z2740,Z2740⟩,⟨Z3776,(R Z7595 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4339 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5173 u84 84),Z1032,Z1032⟩,⟨(R (R Z2055 u8 8) u56 56),Z5668,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z4780,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5294,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,(R (R Z5829 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3449,Z7166,Z3449,Z3449⟩⟩,⟨⟨Z578,(R Z4931 u114 114),Z578,Z578⟩,⟨(R u1 Z1663 1),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z6738 u28 28),Z2632,Z2632⟩,⟨Z3633,Z7405,Z3633,Z3633⟩⟩,⟨⟨(R u72 Z802 72),(R Z5063 u84 84),(R u72 Z802 72),(R u72 Z802 72)⟩,⟨(R u44 Z1836 44),Z5519,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2789 62),Z6851,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3824,(R Z7740 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4469,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5193 u90 90) u91 91),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5710,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7055,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5317 u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2409,Z5848,Z2409,Z2409⟩,⟨Z3503,Z7240,Z3503,Z3503⟩⟩,⟨⟨Z620,(R (R Z4960 u91 91) u114 114),Z620,Z620⟩,⟨Z1720,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1720,Z1720⟩,⟨Z2657,Z6764,Z2657,Z2657⟩,⟨Z3677,Z7456,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5086 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),(R Z5566 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),(R Z6891 u28 28),(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,⟨Z3874,Z7789,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4671,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5220 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5741 u114 114),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨Z467,Z4863,Z467,Z467⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5342 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5870 u56 56) u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3533,Z7302,Z3533,Z3533⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4999 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1762 u114 114),(R Z5460 u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2680,Z6788,Z2680,Z2680⟩,⟨Z3733,(R Z7525 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5111 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1924,(R (R Z5605 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4243 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,(R Z5150 u84 84),Z974,Z974⟩,⟨(R u7 Z1987 7),Z5648,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),(R Z6961 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4755 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5265 u56 56) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2310,(R Z5778 u114 114),Z2310,Z2310⟩,⟨Z3415,(R Z7128 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z4908 u84 84),Z548,Z548⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5376 u90 90) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2573,Z6720,Z2573,Z2573⟩,⟨Z3595,(R Z7357 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z770,(R Z5045 u114 114),Z770,Z770⟩,⟨Z1824,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1824,Z1824⟩,⟨Z2757,Z6824,Z2757,Z2757⟩,⟨Z3783,Z7605,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4367 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5177 u84 84),Z1046,Z1046⟩,⟨(R u72 Z2071 72),Z5683,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7013,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4788 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1352,Z1352⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5834,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3456,Z7183,Z3456,Z3456⟩⟩,⟨⟨Z586,(R Z4938 u90 90),Z586,Z586⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2638,Z6743,Z2638,Z2638⟩,⟨Z3644,Z7415,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5069 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R (R Z5539 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2836,Z6861,Z2836,Z2836⟩,⟨Z3835,(R Z7746 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4523,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R Z5200 u90 90),Z1089,Z1089⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨Z450,Z4836,Z450,Z450⟩,⟨Z1464,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1464,Z1464⟩,⟨Z2425,(R Z5855 u114 114),Z2425,Z2425⟩,⟨Z3510,(R Z7252 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z635,(R Z4964 u91 91),Z635,Z635⟩,⟨Z1726,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1726,Z1726⟩,⟨Z2661,Z6768,Z2661,Z2661⟩,⟨Z3692,Z7469,Z3692,Z3692⟩⟩,⟨⟨Z873,(R (R Z5090 u84 84) u91 91),Z873,Z873⟩,⟨Z1876,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1876,Z1876⟩,⟨(R u57 Z2938 57),Z6895,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,Z7810,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4699 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1139 7),Z5231,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5747 u56 56) u120 120),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3357,Z7090,Z3357,Z3357⟩⟩,⟨⟨Z481,Z4881,Z481,Z481⟩,⟨Z1558,(R Z5350 u90 90),Z1558,Z1558⟩,⟨(R (R Z2505 u108 108) u128 128),Z6031,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3550,Z7314,Z3550,Z3550⟩⟩,⟨⟨(R u110 Z682 110),Z5007,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1768,(R (R Z5467 u91 91) u114 114),Z1768,Z1768⟩,⟨(R Z2689 u56 56),(R Z6796 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3739,Z7547,Z3739,Z3739⟩⟩,⟨⟨Z921,(R Z5120 u84 84),Z921,Z921⟩,⟨Z1937,(R (R Z5614 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z6924,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4271 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R (R Z5154 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R u7 Z1995 7),Z5653,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u44 Z3079 44),(R Z6972 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z4762 u84 84) u114 114),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u57 Z1245 57),Z5272,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2319 u46 46),(R (R Z5786 u56 56) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3425,Z7140,Z3425,Z3425⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4915 u84 84) u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1640,(R Z5380 u90 90),Z1640,Z1640⟩,⟨Z2582,Z6730,Z2582,Z2582⟩,⟨Z3613,Z7375,Z3613,Z3613⟩⟩,⟨⟨(R Z779 u8 8),(R (R Z5051 u56 56) u120 120),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1828,(R Z5502 u91 91),Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),Z6834,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3789,(R Z7633 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4411 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R (R Z5181 u84 84) u114 114),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R Z5693 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),Z7039,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4795 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5307 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5838 u114 114),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3471,Z7203,Z3471,Z3471⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4946 u90 90) u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1700 65),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z6751,Z2644,Z2644⟩,⟨Z3651,Z7436,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,(R Z5545 u114 114),Z1854,Z1854⟩,⟨(R Z2848 u56 56),Z6876,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3859,(R Z7757 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4565 u114 114),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1101 u30 30),(R Z5207 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5729 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨Z457,(R (R Z4846 u56 56) u120 120),Z457,Z457⟩,⟨(R Z1472 u30 30),(R Z5329 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2433 107),(R Z5859 u114 114),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4974,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1734,(R (R Z5448 u91 91) u114 114),Z1734,Z1734⟩,⟨Z2665,Z6778,Z2665,Z2665⟩,⟨Z3710,Z7494,Z3710,Z3710⟩⟩,⟨⟨Z880,(R (R (R Z5096 u84 84) u91 91) u114 114),Z880,Z880⟩,⟨Z1897,Z5582,Z1897,Z1897⟩,⟨(R u57 Z2942 57),Z6900,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3882⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4733 u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1146 7),Z5243,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2255 44),Z5752,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3375,(R Z7097 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z492 u90 90),(R Z4889 u114 114),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1574,(R (R Z5357 u90 90) u114 114),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6363 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7324,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z5015 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),(R (R Z5482 u91 91) u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6800,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3753,Z7581,Z3753,Z3753⟩⟩,⟨⟨Z935,(R Z5125 u84 84),Z935,Z935⟩,⟨(R Z1949 u46 46),Z5630,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6931,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4167 u84 84) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1957,(R Z5638 u114 114),Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6938,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u72 Z289 72),Z4744,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1187,(R Z5252 u114 114),Z1187,Z1187⟩,⟨(R u44 Z2260 44),(R Z5768 u114 114),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3384,Z7106,Z3384,Z3384⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4895 u56 56) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z5367 u90 90) u114 114),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u121 Z2551 121),Z6713,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z7337,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),Z5034,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5489 u91 91),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2719,Z6810,Z2719,Z2719⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4311 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z994 u28 28),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2052 u8 8),Z5664,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6992 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z4774,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R u121 Z1280 121),(R (R Z5289 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2330 110),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3443,Z7158,Z3443,Z3443⟩⟩,⟨⟨Z573,(R Z4921 u90 90),Z573,Z573⟩,⟨(R Z1657 u128 128),(R Z5395 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2619,Z6735,Z2619,Z2619⟩,⟨Z3619,(R Z7401 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z796,(R Z5059 u84 84),Z796,Z796⟩,⟨(R u44 Z1833 44),(R Z5508 u91 91),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2777 62),(R Z6841 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,(R Z7734 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4441,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5189 u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5702 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3256,Z7044,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4807 u91 91) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5314 u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u110 Z2396 110),(R (R Z5844 u56 56) u120 120),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩,⟨⟨Z603,(R Z4953 u91 91),Z603,Z603⟩,⟨Z1712,(R Z5421 u91 91),Z1712,Z1712⟩,⟨Z2651,Z6758,Z2651,Z2651⟩,⟨Z3671,(R Z7446 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1865 u108 108),Z5562,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2872 u103 103) u120 120),Z6888,(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,⟨Z3866,Z7777,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4647,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1125 u118 118),(R Z5215 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2233 107),Z5736,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,Z7079,Z3333,Z3333⟩⟩,⟨⟨Z462,Z4857,Z462,Z462⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5338 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2461 44),(R (R Z5866 u56 56) u120 120),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3527,Z7299,Z3527,Z3527⟩⟩,⟨⟨Z657,(R (R Z4988 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1759 u114 114),(R Z5457 u91 91),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2674,Z6785,Z2674,Z2674⟩,⟨Z3727,Z7515,Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5101 u84 84) u91 91),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z5595 u56 56) u120 120),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4195 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5642 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),Z6951,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4749,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1206 u8 8) u56 56),Z5261,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u44 (R Z2266 u43 43) 44),(R Z5775 u114 114),(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3390,Z7120,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R Z4904 u84 84),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1614,(R Z5372 u90 90),Z1614,Z1614⟩,⟨Z2566,Z6717,Z2566,Z2566⟩,⟨Z3589,Z7348,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R Z5042 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R Z5493 u91 91),Z1821,Z1821⟩,⟨Z2741,Z6816,Z2741,Z2741⟩,⟨Z3778,(R Z7596 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4343 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5174 u84 84),Z1038,Z1038⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5669 u56 56) u120 120),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4781 u56 56) u120 120),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5295 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,Z5831,Z2339,Z2339⟩,⟨Z3451,Z7176,Z3451,Z3451⟩⟩,⟨⟨Z580,Z4933,Z580,Z580⟩,⟨(R u1 Z1666 1),(R Z5401 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,Z6739,Z2634,Z2634⟩,⟨Z3635,Z7406,Z3635,Z3635⟩⟩,⟨⟨(R u72 Z804 72),(R Z5065 u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1837,(R (R Z5529 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u62 Z2790 62),Z6856,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,(R Z7741 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z87,Z4485,Z87,Z87⟩,⟨Z1079,(R Z5195 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5711 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7056,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4823 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5320 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2411,(R (R Z5850 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3505,Z7241,Z3505,Z3505⟩⟩,⟨⟨Z621,(R Z4961 u91 91),Z621,Z621⟩,⟨Z1723,(R Z5429 u91 91),Z1723,Z1723⟩,⟨Z2658,Z6765,Z2658,Z2658⟩,⟨Z3689,Z7458,Z3689,Z3689⟩⟩,⟨⟨Z864,(R (R Z5087 u84 84) u90 90),Z864,Z864⟩,⟨(R Z1870 u108 108),(R (R Z5569 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2877 u87 87) u103 103),Z6892,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5221 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5742 u114 114),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩,⟨⟨Z470,Z4864,Z470,Z470⟩,⟨Z1553,(R Z5344 u90 90),Z1553,Z1553⟩,⟨(R u110 Z2482 110),Z5871,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3545,Z7307,Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5002,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1763 u114 114),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2681,Z6793,Z2681,Z2681⟩,⟨Z3735,(R Z7529 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1925,Z5606,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4255 u90 90) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R (R Z5151 u84 84) u114 114),Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6965,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4756 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨Z2313,(R (R Z5780 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3417,(R Z7131 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u44 Z550 44),(R Z4911 u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6723,Z2576,Z2576⟩,⟨Z3596,(R Z7360 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z771,(R Z5046 u114 114),Z771,Z771⟩,⟨Z1825,(R (R Z5497 u91 91) u114 114),Z1825,Z1825⟩,⟨Z2758,(R Z6829 u28 28),Z2758,Z2758⟩,⟨Z3784,Z7607,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4383,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5178 u84 84) u114 114),Z1047,Z1047⟩,⟨(R u72 Z2074 72),(R (R Z5684 u56 56) u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4789 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5301 u114 114),Z1358,Z1358⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z5835 u56 56) u120 120),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3458,Z7189,Z3458,Z3458⟩⟩,⟨⟨Z589,(R Z4939 u90 90),Z589,Z589⟩,⟨(R u65 Z1694 65),(R (R Z5406 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z6748,Z2640,Z2640⟩,⟨Z3645,Z7417,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z5540,Z1848,Z1848⟩,⟨Z2842,Z6864,Z2842,Z2842⟩,⟨Z3837,(R Z7749 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4527,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R Z5201 u90 90),Z1092,Z1092⟩,⟨(R u44 Z2151 44),Z5725,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨Z452,Z4841,Z452,Z452⟩,⟨(R Z1469 u30 30),(R (R Z5325 u90 90) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u43 43),(R Z5856 u114 114),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3512,(R Z7255 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z644,(R Z4965 u91 91),Z644,Z644⟩,⟨Z1728,(R Z5441 u91 91),Z1728,Z1728⟩,⟨Z2662,Z6771,Z2662,Z2662⟩,⟨Z3694,Z7482,Z3694,Z3694⟩⟩,⟨⟨Z875,(R (R Z5091 u84 84) u91 91),Z875,Z875⟩,⟨Z1879,(R Z5575 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,Z7825,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4721 u56 56) u120 120),Z265,Z265⟩,⟨(R u7 Z1141 7),Z5236,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2241 107),Z5748,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3359,Z7094,Z3359,Z3359⟩⟩,⟨⟨(R Z487 u90 90),(R Z4883 u114 114),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1559,(R Z5351 u90 90),Z1559,Z1559⟩,⟨Z2507,Z6077,Z2507,Z2507⟩,⟨Z3551,Z7315,Z3551,Z3551⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z5009 u56 56) u120 120),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1787 u43 43),(R Z5468 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2691 u56 56),Z6797,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3741,Z7559,Z3741,Z3741⟩⟩,⟨⟨Z922,(R (R Z5121 u84 84) u114 114),Z922,Z922⟩,⟨Z1940,(R Z5626 u114 114),Z1940,Z1940⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6925,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4275 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R Z5156 u84 84),Z983,Z983⟩,⟨(R u7 Z1996 7),Z5655,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6976,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R u57 Z1248 57),Z5273,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u46 46),(R (R Z5787 u56 56) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨Z557,(R Z4917 u84 84),Z557,Z557⟩,⟨Z1649,(R Z5390 u90 90),Z1649,Z1649⟩,⟨Z2584,Z6731,Z2584,Z2584⟩,⟨Z3614,Z7380,Z3614,Z3614⟩⟩,⟨⟨(R Z780 u8 8),Z5052,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u44 Z1829 44),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6837,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3792,(R Z7650 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4419,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R (R Z5182 u84 84) u114 114),Z1058,Z1058⟩,⟨(R u57 Z2091 57),(R Z5694 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3234 u64 64),Z7040,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5308,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5839 u114 114),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3472,Z7204,Z3472,Z3472⟩⟩,⟨⟨(R Z597 u108 108),(R Z4947 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1701 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6752,Z2645,Z2645⟩,⟨Z3661,Z7437,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5074 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,Z5546,Z1856,Z1856⟩,⟨(R Z2849 u56 56),Z6884,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3860,(R Z7761 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4579 u56 56) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1103,(R Z5208 u91 91),Z1103,Z1103⟩,⟨(R u107 Z2226 107),Z5730,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R Z7072 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z458,Z4852,Z458,Z458⟩,⟨Z1484,(R Z5330 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2439 107),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3521,Z7278,Z3521,Z3521⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4976 u56 56) u120 120),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1735,(R Z5450 u91 91),Z1735,Z1735⟩,⟨Z2666,Z6779,Z2666,Z2666⟩,⟨Z3713,Z7499,Z3713,Z3713⟩⟩,⟨⟨Z882,(R (R Z5097 u84 84) u91 91),Z882,Z882⟩,⟨Z1905,(R (R Z5584 u56 56) u120 120),Z1905,Z1905⟩,⟨(R u57 Z2943 57),Z6903,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3883⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4734,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u7 Z1148 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2256 44),Z5761,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3376,Z7098,Z3376,Z3376⟩⟩,⟨⟨Z493,(R (R (R Z4891 u56 56) u114 114) u120 120),Z493,Z493⟩,⟨Z1579,(R Z5359 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2544 121),Z6371,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,Z7326,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),Z5017,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),(R Z5483 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6801,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3754,Z7586,Z3754,Z3754⟩⟩,⟨⟨Z938,(R Z5126 u84 84),Z938,Z938⟩,⟨(R Z1950 u46 46),(R Z5632 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6932,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5136 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u110 Z1959 110),(R Z5639 u114 114),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z3029 57),Z6939,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R Z4745 u114 114),Z290,Z290⟩,⟨Z1193,Z5254,Z1193,Z1193⟩,⟨(R u44 Z2261 44),Z5770,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3385,Z7107,Z3385,Z3385⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4898 u56 56) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z5368 u90 90),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R Z2556 u114 114),Z6714,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3575,Z7338,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R Z5036 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z5490 u91 91),Z1818,Z1818⟩,⟨Z2731,Z6811,Z2731,Z2731⟩,⟨Z3763,(R Z7592 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R Z4327 u91 91),Z35,Z35⟩,⟨(R Z996 u28 28),(R Z5170 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5666 u114 114),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z4776,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5292 u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2332,(R Z5826 u114 114),Z2332,Z2332⟩,⟨Z3445,Z7162,Z3445,Z3445⟩⟩,⟨⟨Z574,(R Z4922 u91 91),Z574,Z574⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5397 u90 90) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2620,Z6736,Z2620,Z2620⟩,⟨Z3620,Z7402,Z3620,Z3620⟩⟩,⟨⟨(R u72 Z798 72),(R Z5060 u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1834,(R Z5515 u114 114),Z1834,Z1834⟩,⟨(R u62 Z2780 62),(R Z6843 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3818,(R Z7735 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4459 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5705 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3257,Z7048,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),(R Z4808 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5315 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2401,Z5845,Z2401,Z2401⟩,⟨Z3500,Z7230,Z3500,Z3500⟩⟩,⟨⟨Z606,(R Z4956 u91 91),Z606,Z606⟩,⟨Z1713,(R Z5424 u91 91),Z1713,Z1713⟩,⟨Z2655,Z6759,Z2655,Z2655⟩,⟨Z3672,(R Z7448 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u108 108),Z5564,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z6889,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,⟨Z3868,Z7782,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4651 u114 114),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5216 u91 91) u114 114),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2234 107),(R Z5739 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩,⟨⟨Z463,Z4860,Z463,Z463⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5339 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2463,(R (R Z5867 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3528,Z7300,Z3528,Z3528⟩⟩,⟨⟨Z663,Z4989,Z663,Z663⟩,⟨Z1760,(R (R Z5458 u91 91) u114 114),Z1760,Z1760⟩,⟨Z2675,Z6786,Z2675,Z2675⟩,⟨Z3729,Z7517,Z3729,Z3729⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5102 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1922 u69 69),(R Z5602 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2948 57),Z6912,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4215,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5146 u84 84),Z971,Z971⟩,⟨(R u7 Z1984 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6953,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4751 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5262 u114 114),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u44 (R Z2267 u43 43) 44),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3412,Z7123,Z3412,Z3412⟩⟩,⟨⟨Z546,(R (R Z4905 u84 84) u90 90),Z546,Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2567,Z6718,Z2567,Z2567⟩,⟨Z3591,Z7352,Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z5043 u114 114),Z758,Z758⟩,⟨Z1822,(R (R Z5494 u91 91) u114 114),Z1822,Z1822⟩,⟨Z2743,Z6818,Z2743,Z2743⟩,⟨Z3780,Z7600,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4347 u91 91) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1041,Z1041⟩,⟨Z2067,Z5670,Z2067,Z2067⟩,⟨(R u62 Z3181 62),Z7003,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4786 u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1312 u28 28),Z5296,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2347 u125 125),(R (R Z5832 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z7177,Z3452,Z3452⟩⟩,⟨⟨Z583,(R (R Z4934 u56 56) u120 120),Z583,Z583⟩,⟨(R u1 Z1672 1),(R (R Z5403 u90 90) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6740,Z2635,Z2635⟩,⟨Z3641,Z7412,Z3641,Z3641⟩⟩,⟨⟨(R Z807 u79 79),(R Z5066 u84 84),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u44 Z1838 44),Z5534,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2792 62),Z6857,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3830,(R Z7742 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4487,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5197 u90 90),Z1082,Z1082⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R (R Z3261 u125 125) u128 128),Z7057,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z440,Z4827,Z440,Z440⟩,⟨Z1447,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1447,Z1447⟩,⟨(R Z2423 u43 43),(R (R Z5851 u56 56) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,Z7243,Z3506,Z3506⟩⟩,⟨⟨Z625,(R Z4962 u91 91),Z625,Z625⟩,⟨Z1724,(R Z5432 u91 91),Z1724,Z1724⟩,⟨Z2659,Z6766,Z2659,Z2659⟩,⟨Z3690,Z7463,Z3690,Z3690⟩⟩,⟨⟨Z866,(R (R Z5088 u84 84) u91 91),Z866,Z866⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨(R u57 Z2935 57),Z6893,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3876,Z7801,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5225,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5744 u56 56) u120 120),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3353,Z7087,Z3353,Z3353⟩⟩,⟨⟨Z477,(R (R Z4865 u56 56) u120 120),Z477,Z477⟩,⟨Z1554,(R (R Z5346 u90 90) u114 114),Z1554,Z1554⟩,⟨(R u110 Z2484 110),(R (R Z5872 u56 56) u120 120),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3546,Z7309,Z3546,Z3546⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5005,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1764 u114 114),(R Z5462 u91 91),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2682,Z6794,Z2682,Z2682⟩,⟨Z3737,Z7534,Z3737,Z3737⟩⟩,⟨⟨Z917,(R Z5114 u84 84),Z917,Z917⟩,⟨Z1928,(R Z5611 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4259 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,(R Z5152 u84 84),Z977,Z977⟩,⟨(R u7 Z1992 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6966,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4757 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5269,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u46 46),(R (R Z5783 u56 56) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3422,(R Z7134 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4913 u84 84),Z551,Z551⟩,⟨Z1637,(R Z5378 u90 90),Z1637,Z1637⟩,⟨Z2579,Z6725,Z2579,Z2579⟩,⟨Z3609,Z7365,Z3609,Z3609⟩⟩,⟨⟨Z774,(R (R Z5048 u56 56) u120 120),Z774,Z774⟩,⟨(R u44 Z1826 44),(R (R Z5498 u91 91) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2761,Z6831,Z2761,Z2761⟩,⟨Z3786,Z7613,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4391,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R (R Z5179 u84 84) u114 114),Z1049,Z1049⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5687 u114 114),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3231,Z7026,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),(R Z4792 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1359,(R Z5302 u114 114),Z1359,Z1359⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5836 u56 56) u120 120),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3469,(R Z7192 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z593,(R Z4941 u90 90),Z593,Z593⟩,⟨(R u65 Z1695 65),(R (R Z5407 u90 90) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6749,Z2642,Z2642⟩,⟨Z3647,Z7418,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z5543,Z1850,Z1850⟩,⟨Z2843,Z6867,Z2843,Z2843⟩,⟨Z3854,(R Z7752 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4543 u56 56) u120 120),Z141,Z141⟩,⟨Z1095,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨(R Z2161 u46 46),Z5727,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z7063,Z3319,Z3319⟩⟩,⟨⟨Z453,(R Z4843 u114 114),Z453,Z453⟩,⟨(R Z1470 u30 30),(R (R Z5326 u90 90) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2427 u43 43),(R (R (R Z5857 u56 56) u114 114) u120 120),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3515,Z7260,Z3515,Z3515⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4966,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1729,(R Z5443 u91 91),Z1729,Z1729⟩,⟨Z2663,Z6774,Z2663,Z2663⟩,⟨Z3696,Z7490,Z3696,Z3696⟩⟩,⟨⟨Z877,(R (R Z5092 u84 84) u91 91),Z877,Z877⟩,⟨Z1893,(R Z5576 u114 114),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3880⟩⟩,⟨⟨⟨Z267,(R (R Z4723 u56 56) u120 120),Z267,Z267⟩,⟨(R u7 Z1143 7),Z5237,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2253 44),(R (R Z5750 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3372,Z7095,Z3372,Z3372⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4886 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1560,(R Z5352 u90 90),Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R Z6131 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7321,Z3563,Z3563⟩⟩,⟨⟨(R u110 Z687 110),Z5010,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1788,(R Z5469 u91 91),Z1788,Z1788⟩,⟨Z2700,Z6798,Z2700,Z2700⟩,⟨Z3750,(R Z7568 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z924,(R Z5122 u84 84),Z924,Z924⟩,⟨(R Z1945 u46 46),Z5628,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6926,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z5165 u84 84),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5657 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,Z6977,Z3106,Z3106⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4768 u90 90),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u57 Z1250 57),(R (R Z5274 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2321,Z5819,Z2321,Z2321⟩,⟨Z3428,Z7146,Z3428,Z3428⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5391 u90 90) u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2585,Z6732,Z2585,Z2585⟩,⟨Z3615,Z7391,Z3615,Z3615⟩⟩,⟨⟨(R Z782 u8 8),(R (R Z5054 u56 56) u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1830,(R Z5504 u91 91),Z1830,Z1830⟩,⟨(R (R Z2769 u118 118) u125 125),Z6838,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3800,(R Z7688 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4421,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1067,Z1067⟩,⟨(R u57 Z2093 57),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3235 u64 64),Z7041,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4801 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R (R Z5310 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3475,Z7210,Z3475,Z3475⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1703 65),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6753,Z2646,Z2646⟩,⟨Z3663,Z7439,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5075 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R (R Z5548 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2850 u56 56),Z6885,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,(R Z7766 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4587,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1108,(R Z5209 u91 91),Z1108,Z1108⟩,⟨(R u107 Z2228 107),(R Z5732 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,Z7074,Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4853 u114 114),Z459,Z459⟩,⟨Z1485,(R Z5332 u90 90),Z1485,Z1485⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R (R Z5861 u56 56) u114 114) u120 120),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3522,Z7293,Z3522,Z3522⟩⟩,⟨⟨Z652,Z4978,Z652,Z652⟩,⟨Z1740,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1740,Z1740⟩,⟨Z2668,Z6780,Z2668,Z2668⟩,⟨Z3715,(R Z7502 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z884,(R (R Z5098 u84 84) u91 91),Z884,Z884⟩,⟨Z1914,(R (R Z5585 u56 56) u120 120),Z1914,Z1914⟩,⟨(R u57 Z2944 57),Z6905,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3885⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4736 u91 91),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1182,Z5247,Z1182,Z1182⟩,⟨(R u44 Z2257 44),(R Z5762 u114 114),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3378,Z7099,Z3378,Z3378⟩⟩,⟨⟨Z499,(R Z4892 u114 114),Z499,Z499⟩,⟨Z1583,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1583,Z1583⟩,⟨(R u121 Z2547 121),Z6395,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z7327,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5018 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1793 107),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6804,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3756,(R Z7588 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z940,(R Z5131 u84 84),Z940,Z940⟩,⟨Z1951,(R (R Z5635 u56 56) u120 120),Z1951,Z1951⟩,⟨Z3018,Z6933,Z3018,Z3018⟩,(R (R Z4131 u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31971 ok31971)
