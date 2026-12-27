import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 7969849215037097885734) (lf 155653)) (node (lf 10994520702001000833058) (lf 131955086458956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 127557845983428) (lf 128656283091016) (lf 127557845983428) (lf 127557845983428)) (node (lf 131407277777063) (lf 828744804203675660) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 3391859) (lf 8781695110963702595632) (lf 1433759)) (node (lf 132503030833297) (lf 7822284272944942678060) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 1080992568731861164) (lf 693635711173345300) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1543675913) (lf 7896044218846057807900) (lf 8560262135479863541828) (lf 1543675913)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 5682263782215928414216) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 792716002487304214) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966595743) (lf 112161729380396) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715075) (lf 8265042170506912530496) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025162959) (lf 792708305905909768) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195163) (lf 7969849211738563002400) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7010555475006696325162) (lf 1409359877)) (node (lf 26941055131661) (lf 128657222615126) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 8412697194487219961932) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500755017) (lf 855760899175383052) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 3416479) (lf 12348686406) (lf 10805715085)) (node (lf 12282388627) (lf 7896125292435443646508) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 125359358771296) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407411994831) (lf 765693305211404308) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404368998033204142098) (lf 7527172387765978988572) (lf 8560262138778398425162) (lf 10404368998033204142098)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 828744803935240200) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905708339384) (lf 8191210135125922136086) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 87046201075363972919820304) (lf 117659958689846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 8043744292016778559552) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517664) (lf 855758700689211400) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162407) (lf 855775192826560548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989885118226436) (lf 3244383) (lf 972870983906623530) (lf 1188989885118226436)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 13758980237) (lf 131955086458956) (lf 13758980237) (lf 13758980237)) (node (lf 136905372803273) (lf 855785093665898508) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403111059) (lf 125354795368476) (lf 1071984267011932264) (lf 10403111059)) (node (lf 105015777091763) (lf 117659287601196) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 9150666050922397696102) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 972858889278636052) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327646) (lf 7527136375461634375738) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 104576584825608357357961242) (lf 8559982879317617229832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 7010483408616565243930) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 128655746220096) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 1044909887320539144) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 882809985133166628) (lf 3244337) (lf 3244337)))) (node (node (node (lf 95118293049477) (lf 3359083) (lf 8781505959779352690736) (lf 95118293049477)) (node (lf 16040583343) (lf 8855256905078282829868) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 15772246187) (lf 909804095912099852) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 8855211860285916020764) (lf 1071961172301447230) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 128654404042796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 792721503602212896) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603))) (node (node (lf 86321998758028) (lf 119857237147676) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272032) (lf 8855392020763685584954) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321741) (lf 1044909887320260616) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 765699902281170976) (lf 3293453) (lf 3293453))) (node (node (lf 1324087980348203042) (lf 116561655005256) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 48933703852101) (lf 8265105225299742343240) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241507) (lf 6272559594774731063308) (lf 15638241507) (lf 15638241507)) (node (lf 3408193) (lf 828755801064947750) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 882796791798988838) (lf 548883)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044953874296242312) (lf 8043735291414593568844) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1108016365787996386) (lf 7010456379322219577356) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1187857) (lf 3252619) (lf 104465953325118) (lf 1187857)) (node (lf 1080961229026328720) (lf 8486367059599694495788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102157552558725185994768402) (lf 136353804124246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856897071) (lf 7010483405318030360596) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972877321) (lf 8855274910680699322396) (lf 1044946171204288582) (lf 5972877321)) (node (lf 104466155454634) (lf 8043699250522946633782) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973385289) (lf 6493920521460625080328) (lf 5973385289) (lf 5973385289)) (node (lf 16577650871) (lf 855785094336987158) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708973774) (lf 8560081958509419560968) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391773) (lf 882793493264105504) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 101166478917674) (lf 2483134469)) (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212802) (lf 8412724216084984234060) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 828753600296828940) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 3539325) (lf 130854232637510) (lf 11879587985)) (node (lf 1507506) (lf 9150503889449974857772) (lf 1507506) (lf 1507506)) (node (lf 102762974708232082422267924) (lf 131956428636256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8855513644349823500462) (lf 792714903646765076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120407194837147) (lf 8265042150715703230492) (lf 1044957166320730192) (lf 120407194837147)) (node (lf 35738356211743) (lf 8412724203990356328502) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008925627905638600) (lf 7453160220494521352200) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1007723) (lf 7969876227838769135638) (lf 1007723) (lf 1007723))) (node (node (lf 106113677893777) (lf 126456051843126) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 9150548936441364922432) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101313240) (lf 8560145008904202862600) (lf 15101313240) (lf 15101313240)) (node (lf 3309863) (lf 93463857414180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109960827576452) (lf 3440993) (lf 855785096081817648) (lf 109960827576452)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 117661971955796) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425608) (lf 1044936278015803404) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161240211) (lf 1277980) (lf 8191237178713918963774) (lf 14161240211)) (node (lf 105015777091735) (lf 8412724198492798189612) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 131957099724906) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124957360) (lf 1044916484390387732) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 18143888187405) (lf 8855392004271011168284) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8412580091001303466042) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 7231844327605877866504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7969714100451206758426) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854511682) (lf 7896125307828606435400) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15504007363) (lf 999873890375827464) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 1044939574134423588) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828891648401540) (lf 3162479) (lf 8560172052492199690288) (lf 918828891648401540)) (node (lf 62126769446957) (lf 7379535393577343860780) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 128657088397396) (lf 53331750395977) (lf 53331750395977)) (node (lf 129207851638955) (lf 8560262104693537964044) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3691241495) (lf 7084369465202851627036) (lf 8560289153779092930622) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068054) (lf 5460866824533992112136) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 135255098540210) (lf 855766396733521942) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214846487) (lf 123155772080156) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 6241755165) (lf 7231871349203642138632) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 7969786161343779700768) (lf 3244303) (lf 3244303))) (node (node (lf 10847144912193109418018) (lf 126457259802696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 8265123239698251857992) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 855785095410728998) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 972868784883286054) (lf 1335429)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12175328513094859710530) (lf 116561923440716) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1108016365787996326) (lf 7969687071156861091852) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5435957261) (lf 3449251) (lf 1071961177267748926) (lf 5435957261)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143666798638) (lf 7969714097152671875092) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5972959241) (lf 7527136358968959959068) (lf 127550328799302) (lf 5972959241)) (node (lf 855786745484361882) (lf 112162400469046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 7453151213295266594824) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264583272) (lf 972878684648833046) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846493) (lf 131952938975276) (lf 2214846493) (lf 2214846493)) (node (lf 55531042021381) (lf 8043735284817523802176) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926440472734) (lf 101164197134344) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178785) (lf 1044923081460072480) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 855777392386883626) (lf 9463472261)) (node (lf 11879686315) (lf 126458870415456) (lf 11879686315) (lf 11879686315)) (node (lf 51132458688581) (lf 123158993305676) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404901) (lf 8560054939110678544396) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 102265050841116) (lf 118759604551760) (lf 1812111379)) (node (lf 1507476) (lf 8265096202707324796972) (lf 1507476) (lf 1507476)) (node (lf 119311307530389) (lf 9150621013826612281444) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 855765297758978068) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 109961632350236) (lf 8781695136252470034526) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 125356540198966) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117015867454554312) (lf 8781325793804024987656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007677) (lf 1044917583901933590) (lf 1007677) (lf 1007677))) (node (node (lf 864779649745649808) (lf 1490998) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7822338331541218279556) (lf 8412724209487914467392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101264032) (lf 882780299124572168) (lf 15101264032) (lf 15101264032)) (node (lf 3244331) (lf 855780690384781348) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3424613) (lf 972878686393663536) (lf 1155085)) (node (lf 11879702695) (lf 1917034) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 9150566961834990714964) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 855760900383555596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5704491029) (lf 7379472334386467536924) (lf 972881979022819390) (lf 5704491029)) (node (lf 135802102669463) (lf 123156845821996) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 666609718516678668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 828747003898052630) (lf 974899) (lf 974899))) (node (node (lf 85837127663781805736230924) (lf 8265105201110486532124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187619047702560) (lf 9150449853951027707962) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122060489179290) (lf 8560009900915381501960) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211529) (lf 101165405175834) (lf 3211529) (lf 3211529))) (node (node (lf 1017911383730471075) (lf 116561118134336) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 57729259987013) (lf 8633995070778330677320) (lf 57729259987013) (lf 57729259987013)) (node (lf 8634112179769926238370) (lf 8781623031379431981064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178813) (lf 1044942872669356068) (lf 3178813) (lf 3178813)))) (node (node (node (lf 647185) (lf 3342703) (lf 7969903263730184568880) (lf 647185)) (node (lf 91882494649641645491191824) (lf 8412553061706957799468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553310987325458780586000) (lf 8855419057754612645974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1925325) (lf 7010438369321756573716) (lf 1925325) (lf 1925325))) (node (node (lf 118209782145171) (lf 7896026204447548293148) (lf 972885277557702724) (lf 118209782145171)) (node (lf 16711688377) (lf 8855274924974350483510) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348821) (lf 6272523563778688778248) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 7010510428015306260502) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 125356808634426) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001951) (lf 7969741112153366380552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925))) (node (node (lf 126455515504802) (lf 1638472) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729796874249) (lf 8486529204579442917448) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365639) (lf 7969660049559096819724) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227973) (lf 101166210482214) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597603) (lf 3293521) (lf 972868784883367974) (lf 1597603)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314784459) (lf 8855401037858544992332) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 720652910891106316) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3187075) (lf 972885284000301124) (lf 3288604689)) (node (lf 1466531) (lf 8265042159511796252716) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 9150639022727563657306) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090831) (lf 855765297221894164) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1261056276323008520) (lf 8412580074508629049372) (lf 1071978764487606342) (lf 1261056276323008520)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043093) (lf 8781316786604770230280) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775456441) (lf 7231979443291280621590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4362346525) (lf 105565330604086) (lf 4362346525) (lf 4362346525)) (node (lf 125907571876035) (lf 8634031095177303195712) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018337) (lf 999900281473581064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 8560262115688654241824) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 882798990151155754) (lf 13221601413)) (node (lf 1433647) (lf 1835104) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 8855491109851092566092) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789404873) (lf 792710505600253964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 116558702215196) (lf 1044953873154637912) (lf 10134659219)) (node (lf 34638307581975) (lf 8043744281021662281772) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761551708308) (lf 9150666049822886068324) (lf 118761551708308) (lf 118761551708308)) (node (lf 62129454063665) (lf 8560145015501272629268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983952629915) (lf 8265060165114212745244) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911309487) (lf 128655075131446) (lf 105015911309487) (lf 105015911309487)) (node (lf 51133398278171) (lf 7010456377123196321800) (lf 51133398278171) (lf 51133398278171)) (node (lf 3187075) (lf 8560262110191096102934) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453062800) (lf 116560715481146) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172896167501956) (lf 123158187999296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806339) (lf 8781532959386884407304) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 1044931877552914468) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9887797121270329483268) (lf 3359079) (lf 855780690921766960) (lf 9887797121270329483268)) (node (lf 12819226795) (lf 6863008545114027376684) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 13355992209000575352874) (lf 882782498147827724) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14295408787) (lf 8043555121041219354652) (lf 7969903271426765963326) (lf 14295408787)) (node (lf 105015642742935) (lf 125355869110316) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 675621316220600340) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 6493974572352735019030) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 8265123215508996046876) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 8412634134196832010298) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869909) (lf 882780298319003656) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 972865486348124192) (lf 3178765) (lf 3178765))) (node (node (lf 1315106069256880132) (lf 125357211287616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604255219359170628) (lf 5682263784414951669772) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277119) (lf 127550328799268) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1216014783430770704) (lf 3482023) (lf 1071953475720052784) (lf 1216014783430770704)) (node (lf 132503030849709) (lf 9150422824656682041388) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 1974445) (lf 8559964871516177481748) (lf 1974445) (lf 1974445))) (node (node (lf 117659959222418) (lf 100066027552796) (lf 8560199085085080240196) (lf 117659959222418)) (node (lf 34638576050203) (lf 105565330604086) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 7453115184498247565320) (lf 6510288983) (lf 6510288983)) (node (lf 7986798679) (lf 765694404723032086) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 131953878499386) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 765686708812726280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326231) (lf 972878685319921696) (lf 3326231) (lf 3326231))) (node (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 8855473093253559795784) (lf 128107668906181) (lf 128107668906181)) (node (lf 108203214782563847118798886) (lf 5903633720499123699724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8191210143922015158310) (lf 286725)) (node (lf 10994736874783114616866) (lf 136353133035596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 118760746287240) (lf 9150666034429723279432) (lf 118760746287240) (lf 118760746287240)) (node (lf 135805324288167) (lf 7010438364923710062604) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695903) (lf 3424627) (lf 882809992917844030) (lf 1695903)) (node (lf 132504104607889) (lf 7896071249239915102252) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151171) (lf 9150639020528540401750) (lf 5839151171) (lf 5839151171)) (node (lf 1957999) (lf 693635711844433940) (lf 1957999) (lf 1957999))) (node (node (lf 5972877333) (lf 8043618171436002656284) (lf 8781695121958818873412) (lf 5972877333)) (node (lf 105015911276699) (lf 109963377180726) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 5903624711100845686792) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 792716003158392854) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579287) (lf 116559775957036) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 9150485886046581620800) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025162911) (lf 7453277314084833198088) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244315) (lf 8191210140623480274976) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 7231916403891613597738) (lf 2483101701)) (node (lf 33538124898341) (lf 131955757547606) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053955576194228418) (lf 8855419052257054507084) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66528037642341) (lf 76971182948364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 3441021) (lf 118759604551750) (lf 11879456909)) (node (lf 12550824099) (lf 8265060173910305767468) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 126458870415456) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411994799) (lf 7453250299084138692628) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404369013426501156891) (lf 7822320292945868685340) (lf 8781650089261079969866) (lf 10404369013426501156891)) (node (lf 35738356244535) (lf 8855401025763917086774) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930389) (lf 7010438362724686807048) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708208312) (lf 8560145016600784257046) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 106113677910173) (lf 119858981978166) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 8265105220901695832128) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600452128) (lf 855758701360300040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 792726996127137828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499205) (lf 3277151) (lf 8560262121186212380714) (lf 110510650499205)) (node (lf 3154468903) (lf 1867876) (lf 3154468903) (lf 3154468903)) (node (lf 13758931085) (lf 136353133035596) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063176) (lf 882806691430170636) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 126454307012636) (lf 882809985267433534) (lf 12013723795)) (node (lf 101717107957927) (lf 8265123224305089069100) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 131956831289446) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194289) (lf 1044916484390305812) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143888236557) (lf 112160655638556) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 7822284280641524072506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 104576584816600607743361050) (lf 6493974564656153624584) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7231844337501482516506) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (node (lf 12027664488512367419458) (lf 131954281152576) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15369789635) (lf 909801896888844296) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 104458302767140) (lf 3309873) (lf 3309873)))) (node (node (node (lf 112711552966797) (lf 3391851) (lf 882802288686039088) (lf 112711552966797)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 130856783569098) (lf 125358553464916) (lf 130856783569098) (lf 130856783569098)) (node (lf 131407411962059) (lf 8781559983183671934988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 954848892909928580) (lf 9150359765465805717532) (lf 8191327250706466537534) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 9150666019036560490540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621101266) (lf 101166210834470) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1859795) (lf 8560009908611962896406) (lf 1859795) (lf 1859795))) (node (node (lf 87971467526284) (lf 8412724189696705167388) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115624206496) (lf 116560715481146) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510321693) (lf 1071931485487136776) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 7010555469509138186272) (lf 3326221) (lf 3326221))) (node (node (lf 1324114368627269666) (lf 117661166649416) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 57729796874309) (lf 8412679177889687191624) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425541) (lf 6493920523659648335884) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 828759099599880230) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 7969876236634862157862) (lf 548899)) (node (lf 102816082649251) (lf 123159530176596) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7231817308207136849932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 3375481) (lf 972881985465417790) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 8633941012189639344172) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150867) (lf 8412724223781565628506) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833871) (lf 7231844334202947633172) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214764553) (lf 9150422815860589019164) (lf 1071967769371164742) (lf 2214764553)) (node (lf 104466155454618) (lf 8265060179407863906358) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901717) (lf 828743704423596040) (lf 8120901717) (lf 8120901717)) (node (lf 1117028512710705334) (lf 882806692101259286) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8412634137495366893632) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265145767599913156766) (lf 8781442887394336833544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440925) (lf 7969876233336327274528) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 999900283755282474) (lf 4630618117)) (node (lf 11068316686594672508964) (lf 136354072559706) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1679437) (lf 8634085144969901506636) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 7010510422517748121612) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 792721505079361672) (lf 3383707) (lf 111063023091786) (lf 792721505079361672)) (node (lf 12349489300) (lf 112161729380396) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726246480931749908) (lf 136354475212896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913600174) (lf 855785094202769428) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 102814874558611) (lf 8486403079600620503068) (lf 1071978764487606352) (lf 102814874558611)) (node (lf 34638576148511) (lf 8486511180285328752694) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117015867454570708) (lf 675614716265152520) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007707) (lf 8560172038198548529174) (lf 1007707) (lf 1007707))) (node (node (lf 123705863938193) (lf 128655075131446) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 8781505937789120135176) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326247) (lf 972870983906312228) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13422895236) (lf 3490145) (lf 882806693846089776) (lf 13422895236)) (node (lf 7449468967) (lf 1884262) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 8265123246295321624660) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664621465800) (lf 1071957875780075532) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7748434236364146507923) (lf 6715389547731715719196) (lf 8560172060188781084734) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8634085127377715462188) (lf 135802505339063) (lf 135802505339063)) (node (lf 65427317907527) (lf 136355146301546) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007735) (lf 8560262109091584475156) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477261) (lf 9150539909450900865052) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738356260897) (lf 8486367067296275890234) (lf 35738356260897) (lf 35738356260897)) (node (lf 120410684874907) (lf 720650711867850760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 1523770) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 8043699260418551283784) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 1044909887320621064) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 1071961172301299748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918828892453732493) (lf 3244399) (lf 96762392526896) (lf 918828892453732493)) (node (lf 62126769446929) (lf 7527109346167288709164) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 131955623329876) (lf 62127843418185) (lf 62127843418185)) (node (lf 1071985919098699946) (lf 8781695091172493295628) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5838725143) (lf 7379517370382741323804) (lf 8781650082664010203198) (lf 5838725143)) (node (lf 12953526455) (lf 7379535399074901999670) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568621101206) (lf 5682227753418909384712) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 991349) (lf 82468069998614) (lf 991349) (lf 991349))) (node (node (lf 4228128799) (lf 8486529180390187106332) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 8634058113476532584506) (lf 5033730115) (lf 5033730115)) (node (lf 105180088500219139439820828) (lf 747672309632122888) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260687) (lf 8191147090228696973344) (lf 3260687) (lf 3260687))) (node (node (lf 127005875298467) (lf 128656283091016) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 119860189937736) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616135) (lf 666609715362562060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1071947978161831974) (lf 1597573)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12175328519692063694914) (lf 8043744298613848326220) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1108016365720846502) (lf 6125039685380314759180) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731785) (lf 3473785) (lf 107764488126532) (lf 2214731785)) (node (lf 3959873587) (lf 7822320301741961707564) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 125358956118106) (lf 14698602707) (lf 14698602707)) (node (lf 13503521126143398363182) (lf 8560009907512451268628) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1261056276323024916) (lf 7822284264148849655836) (lf 130849266335814) (lf 1261056276323024916)) (node (lf 4362575931) (lf 8043735279319965663286) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 666607517010395144) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264583256) (lf 999900282413105174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4362346527) (lf 136350985551916) (lf 4362346527) (lf 4362346527)) (node (lf 97926090784102505085681668) (lf 8265096213702441074752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 909828288926007304) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211553) (lf 1044923081460154400) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 855777393057972266) (lf 10000343173)) (node (lf 11611234445) (lf 128657893703776) (lf 11611234445) (lf 11611234445)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835916005) (lf 828759097855049740) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 105563585773596) (lf 122058139484240) (lf 1812127763)) (node (lf 1499191) (lf 8412670155297269645356) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 126459138850916) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 855765298430066708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073868947) (lf 7822338307344378200092) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 8855473083357955145782) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 5903651732698609958920) (lf 1794139) (lf 1794139)) (node (lf 761917) (lf 1071939182068809750) (lf 761917) (lf 761917))) (node (node (lf 1008894837821505680) (lf 105565599039546) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412634141899923931268) (lf 8634085138372831739968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 7969876220142187741192) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 882802288551657508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217805837) (lf 3457381) (lf 1044936280431722544) (lf 42334217805837)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 119860995244116) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 7969849200743446724620) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182981046450943836164) (lf 7527046286976412385308) (lf 999903577189695550) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 8486529189186280128556) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215052822) (lf 666609718919331852) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007715) (lf 7010456384819777716246) (lf 1007715) (lf 1007715))) (node (node (lf 88521223397525) (lf 8412679153700431380508) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187618913386528) (lf 105565599039546) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 120410617757850) (lf 747672307484622856) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227913) (lf 1071957876719599642) (lf 3227913) (lf 3227913))) (node (node (lf 55528357404677) (lf 117660629778496) (lf 55528357404677) (lf 55528357404677)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 8560289124092278980616) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 5369282596) (lf 3162431) (lf 3162431)))) (node (node (node (lf 385055) (lf 3375473) (lf 8781560002974881234992) (lf 385055)) (node (lf 11216124835161333678096) (lf 8486340038001930223660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901283135817486237712) (lf 119861129461846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1925293) (lf 675621312663830548) (lf 1925293) (lf 1925293))) (node (node (lf 118209782210711) (lf 8043600157037493141532) (lf 1044942872669372484) (lf 118209782210711)) (node (lf 136352328261814) (lf 102266795671606) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 6493884492663606050824) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 7969741119849947774998) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596059) (lf 128653330300956) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 126456320278586) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 8781397851398063046664) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 882806692772347936) (lf 3211543) (lf 3211543))) (node (node (lf 126456052375714) (lf 116561923440716) (lf 126456052375714) (lf 126456052375714)) (node (lf 57730333745161) (lf 8855464086054305038408) (lf 57730333745161) (lf 57730333745161)) (node (lf 65428391780423) (lf 8191020978444014092300) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342661) (lf 972878685722574886) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 106663500726404) (lf 3342673) (lf 8560262118987189125158) (lf 106663500726404)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 9150548943038434689100) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731273498697) (lf 720652911562194956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 3219847) (lf 1044942878038360132) (lf 5436088337)) (node (lf 1466515) (lf 9150485875051465343020) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 128657491050586) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090799) (lf 828753600833699860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 8855301932278463594524) (lf 1071984262045827142) (lf 1269787)) (node (lf 4362575901) (lf 8043744286519220420662) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 5682272789415183171592) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 855766397270605846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6509830173) (lf 109963377180726) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289283) (lf 8855392024062220468288) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 1044936277747367944) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 8560289137286418513952) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 882798990822244394) (lf 13221666949)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (node (lf 12249052440094493409292) (lf 9150639015030982262860) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835915977) (lf 7969786150348663422988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 117658213859356) (lf 1071975470918910040) (lf 10403094675)) (node (lf 65425170161687) (lf 8265105209906579554348) (lf 65425170161687) (lf 65425170161687)) (node (lf 972894631594852500) (lf 131956697071716) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1657386792662138960) (lf 8781505944386189901844) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 981886983818403986) (lf 8412634117704157593628) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911309471) (lf 131953610063926) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909905947) (lf 7231817306008113594376) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 8781623039076013375510) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 125357211287616) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 74772159971336) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 104465953177636) (lf 3522861) (lf 3522861)))) (node (node (node (lf 86321394720901) (lf 3457383) (lf 855780691592855600) (lf 86321394720901)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 13355992207350703931434) (lf 7969876222341210996748) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 10537312389) (lf 8264916049926136627228) (lf 972881979022901310) (lf 10537312389)) (node (lf 135802505322647) (lf 126455380754476) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 693635714730115092) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 828750302432985110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720662262378037388) (lf 8412697168098940895260) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 112162668904506) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241869901) (lf 74771488604168) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8855392028460266979400) (lf 57730333745223) (lf 57730333745223)) (node (lf 13134604255219359170596) (lf 5903624713299868942348) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309887) (lf 1044953867785797668) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1302673) (lf 3506545) (lf 8560262124484747264048) (lf 1302673)) (node (lf 132504104607919) (lf 102266124582956) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 1876173) (lf 828747003763834900) (lf 1876173) (lf 1876173))) (node (node (lf 117659959279767) (lf 7084387479601361141788) (lf 972885277557784644) (lf 117659959279767)) (node (lf 94905178124558541550665770) (lf 7527172402059630149686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 630578719991365640) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798647) (lf 765694405394120726) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829787) (lf 102266124582956) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 136351925076026) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 8781415865796572561416) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490073) (lf 1044936279357980704) (lf 3490073) (lf 3490073))) (node (node (lf 32438747504683) (lf 125358016593996) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 9150620998433449492552) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407277777123) (lf 675616912335618060) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 7231979452087373643814) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 8560145025396877279270) (lf 548869)) (node (lf 10994736881380318601250) (lf 1671244) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 127556839309448) (lf 131954818023496) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407143526567) (lf 675616915288408076) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 3473779) (lf 104465953243198) (lf 1695919)) (node (lf 864788446912544912) (lf 8265006130714777223212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 128657222615126) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929895) (lf 7969687075554907602964) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214780937) (lf 8264979100320919928860) (lf 111056043720774) (lf 2214780937)) (node (lf 105015911211163) (lf 7822338321638029361206) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 666607514057605128) (lf 6510288981) (lf 6510288981)) (node (lf 16577781975) (lf 7969786155846221561878) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095707) (lf 117659287601196) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 109964048269376) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099727) (lf 792708306576998408) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 8560145022098342395936) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 7969786166841337839658) (lf 4630585349)) (node (lf 24741897609229) (lf 136353804124246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 9150566957436944203852) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129454227529) (lf 972854491231846412) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715081) (lf 3473789) (lf 122058139484230) (lf 10805715081)) (node (lf 12550824083) (lf 8412634126500250615852) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 128657893703776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 765693305882492948) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10404369013426501148690) (lf 7896107269240841109532) (lf 8781695125257353756746) (lf 10404369013426501148690)) (node (lf 35738356244511) (lf 117659958689846) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903762026697) (lf 7231799291609604079624) (lf 136903762026697) (lf 136903762026697)) (node (lf 1121531562716496056) (lf 882787995034877974) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123705863954589) (lf 123157516910646) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 8412679173491640680512) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944727638820388896) (lf 7969849198544423469064) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 101166478606372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9664798852) (lf 3318163) (lf 8781650071668893925418) (lf 9664798852)) (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (node (lf 112713499443340) (lf 8265105231896812109908) (lf 112713499443340) (lf 112713499443340)) (node (lf 1117024664621465828) (lf 909828289194442764) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161207443) (lf 131951865233436) (lf 882809985938522174) (lf 14161207443)) (node (lf 101717107957911) (lf 8855419034664868462636) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 136354877866086) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074417) (lf 1071938082557181972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 51129505521691) (lf 7896161312436369653788) (lf 51129505521691) (lf 51129505521691)) (node (lf 864796144030826654) (lf 7896071256936496496698) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 828750301493461000) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 720660607472500762) (lf 3326211) (lf 3326211))) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106405347394) (lf 136352327729216) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15369789603) (lf 8560199052099731406856) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 104458973855780) (lf 3326257) (lf 3326257)))) (node (node (node (lf 774704907479523460) (lf 3441003) (lf 882802289357127728) (lf 774704907479523460)) (node (lf 62126769446959) (lf 100067101294636) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 126458065109076) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407411962027) (lf 1044912086343876620) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 94568469331996) (lf 8560262132181328658494) (lf 1237015)) (node (lf 9076626847213796245654) (lf 131952938975276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917878962176150) (lf 12349038662) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1859763) (lf 765694402843934742) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 8634085118581622439964) (lf 1302559) (lf 1302559)) (node (lf 106115221553312) (lf 8265105217603160948794) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241820749) (lf 6272640657369000624136) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 792721500045443104) (lf 3162383) (lf 3162383))) (node (node (lf 1324114369164140578) (lf 123158724870216) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 44535120437257) (lf 8855401035659521736776) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 828743704692031500) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 7010555472807673069606) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1161964990027153412) (lf 3391821) (lf 909818389160575014) (lf 1161964990027153412)) (node (lf 129205167055019) (lf 125358553464916) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 8855392030659290234956) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071984270166999206) (lf 693631313126834188) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 2214731789) (lf 3408249) (lf 999903583229689918) (lf 2214731789)) (node (lf 1080969475564880016) (lf 8855301941074556616748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698586323) (lf 8855446081551400173658) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833839) (lf 720657308937617428) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5972959253) (lf 102265050841116) (lf 118753162035270) (lf 5972959253)) (node (lf 104466155389082) (lf 8412634131997808754742) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769417) (lf 7010429355525432049672) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 101165136658454) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 112163071557696) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708973726) (lf 855785093397463048) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3490077) (lf 8560172043696106668064) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 1071957877793341482) (lf 4630683653)) (node (lf 11068316686594672508940) (lf 1785946) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 44535388921925) (lf 8855446073854818779212) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040712) (lf 7010528436916257636364) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 94568469331996) (lf 999910180299456586) (lf 1204243)) (node (lf 12349489300) (lf 7896161321232462676012) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400518164) (lf 8634112179761805312100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317645164718) (lf 101165002522644) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120407060603027) (lf 8633977032190565351452) (lf 1071984262045827152) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 123157516910646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1117012018962530504) (lf 7969669054559328321544) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1007675) (lf 82468741365782) (lf 1007675) (lf 1007675))) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 8265123235300205346880) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101313184) (lf 882780298453483528) (lf 15101313184) (lf 15101313184)) (node (lf 3162411) (lf 1044928579017981988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13422952585) (lf 3514795) (lf 101166881488944) (lf 13422952585)) (node (lf 7449600047) (lf 131957099724906) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 8634058127770183745620) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621449416) (lf 7231979437793722482700) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1220629) (lf 6862963500321660567580) (lf 8781532989073698357310) (lf 1220629)) (node (lf 101717107859607) (lf 8855446056262632734764) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 136355548954736) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 5903651740395191353366) (lf 974947) (lf 974947))) (node (node (lf 51129505521677) (lf 116558702215196) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356162593) (lf 8633941019886220738618) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060489244874) (lf 720650712538939400) (lf 122060489244874) (lf 122060489244874)) (node (lf 3547567) (lf 855785094605422618) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 8265060189303468556360) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442819) (lf 1071931485487497224) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 107756837699620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 918828892453707908) (lf 3285391) (lf 972874282441424944) (lf 918828892453707908)) (node (lf 11215908654132681342992) (lf 7822257251347178405932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 136353669906516) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974507) (lf 5903633724897170210836) (lf 1974507) (lf 1974507))) (node (node (lf 5838921751) (lf 7527091322972686172188) (lf 8781695118660283990078) (lf 5838921751)) (node (lf 16711622839) (lf 7896044233139708969014) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 5903588682303826657288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958565) (lf 972859988789985302) (lf 958565) (lf 958565))) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 119859250413626) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 7453232278088559411208) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8560081971703559094304) (lf 3293455) (lf 3293455))) (node (node (lf 127005875364007) (lf 131954818023496) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 9150593976835685220424) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 101166210400294) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 8560199068592405823526) (lf 1335443)) (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 8265105227498765598796) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 7010483400919983849484) (lf 1908841) (lf 1908841))) (node (node (lf 3288473609) (lf 3506553) (lf 909834889216999492) (lf 3288473609)) (node (lf 1499315) (lf 7896107278036934131756) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 126458467762266) (lf 14430134467) (lf 14430134467)) (node (lf 13503516619794991923246) (lf 765693303332306964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1261056275651919880) (lf 7896071240443822080028) (lf 1044953867785797702) (lf 1261056275651919880)) (node (lf 4094124077) (lf 8265096208204882935862) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509781) (lf 7969660047360073564168) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988130267224) (lf 1044936278686892054) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6509830175) (lf 1409068) (lf 6509830175) (lf 6509830175)) (node (lf 97926681079912863791333380) (lf 8412670166292385923136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 101164197216264) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 1071944679627030560) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 7969849217236121141290) (lf 13221568645)) (node (lf 11879686285) (lf 131956428636256) (lf 11879686285) (lf 11879686285)) (node (lf 44535388872717) (lf 125358016593996) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659657) (lf 7010555458514021908492) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3422740499) (lf 109961632350236) (lf 127555697705040) (lf 3422740499)) (node (lf 34638307680279) (lf 9150539918246993887276) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307415701) (lf 9150639028225121796196) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 7969849205141493235732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402579759250) (lf 7896125283639350624284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691405487) (lf 126456051843126) (lf 106115691405487) (lf 106115691405487)) (node (lf 52233044189267) (lf 6125012661583527231496) (lf 52233044189267) (lf 52233044189267)) (node (lf 1711434936395464764) (lf 972859988790345750) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1008911880453079196) (lf 109963645616186) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670170696942895236) (lf 8855446067257749012544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 96762392346660) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9887652997286160605188) (lf 3506533) (lf 1071957878195994672) (lf 9887652997286160605188)) (node (lf 16040468655) (lf 1966192) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 13355992209000575549514) (lf 8191210129628363997196) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 1044939574134489150) (lf 10537312403)) (node (lf 105015642841239) (lf 8634103141776224976940) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110882003) (lf 720652914045222924) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007699) (lf 8191048005539336503318) (lf 1007699) (lf 1007699))) (node (node (lf 88521223397517) (lf 8855401011470265925660) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 8265042167208377647162) (lf 106115691389105) (lf 106115691389105)) (node (lf 999919527894007962) (lf 765686706262540296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))) (node (node (lf 1315075282931302404) (lf 119859653066816) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933703852103) (lf 112163608428616) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139264581) (lf 8781695088973470040072) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211583) (lf 118753161953316) (lf 3211583) (lf 3211583)))) (node (node (node (lf 647199) (lf 3408241) (lf 972874282441506864) (lf 647199)) (node (lf 11216124835161333661712) (lf 8633913990591875072044) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298487312) (lf 8412724221582542372950) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974501) (lf 675621313334919188) (lf 1974501) (lf 1974501))) (node (node (lf 100066162565266) (lf 8264961085922410414108) (lf 1071964470836248644) (lf 100066162565266)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 7231754255613330292744) (lf 5973401685) (lf 5973401685)) (node (lf 8121147479) (lf 6494019608349008805910) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112407) (lf 131951865233436) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 8855491099955487916090) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 6494019600652427411464) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 101165807747104) (lf 3227927) (lf 3227927))) (node (node (lf 126456052433063) (lf 117661435084876) (lf 126456052433063) (lf 126456052433063)) (node (lf 99135754527527676485877828) (lf 9150611991234194735176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029808136231) (lf 8559955859918876213260) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1089541) (lf 3342675) (lf 8781695105466144456742) (lf 1089541)) (node (lf 26941055131685) (lf 125358687682646) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 117661435084876) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 7969714092754625363980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3375485) (lf 1071964475802632260) (lf 5436219409)) (node (lf 12550856883) (lf 109962706092076) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 131956025983066) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058063) (lf 7010510426915794632724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 50031738724379) (lf 9150449837458353291292) (lf 999910174259544138) (lf 50031738724379)) (node (lf 4094009373) (lf 8265105215404137693238) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930391) (lf 5903633718300100444168) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 855766397941694486) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53330676293661) (lf 112162400469046) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 9150539929242110165056) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 1071957875511640072) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 8781695102167609573408) (lf 3227941) (lf 3227941)))) (node (node (node (lf 882786900221427845) (lf 3178845) (lf 8560172049193664806954) (lf 882786900221427845)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (node (lf 13758980293) (lf 128656551526476) (lf 13758980293) (lf 13758980293)) (node (lf 136905372803301) (lf 8560081960708442816524) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 119857237147676) (lf 1044957171689521246) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 8412679162496524402732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112082825364) (lf 136354743648356) (lf 117112082825364) (lf 117112082825364)) (node (lf 1657386792662138928) (lf 7969876226739257507860) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 981886983952621714) (lf 8486421093999130017820) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7084410014100092207262) (lf 136351656640566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909840411) (lf 693629114103578632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 8781695096670051434518) (lf 3219847) (lf 3219847))) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 126456722931776) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459523) (lf 972852292208869384) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 111063023042596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 95118293082253) (lf 3228009) (lf 7969849220534656024624) (lf 95118293082253)) (node (lf 12819226791) (lf 7379517379178834346028) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 16040943819) (lf 8560172032700990390284) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 8412490002516081475612) (lf 999903577189777470) (lf 117108525670533)) (node (lf 135801968320663) (lf 8855491092258906521644) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 792716006044074006) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 87971467575444) (lf 8855419025868775440412) (lf 87971467575444) (lf 87971467575444)) (node (lf 869299194036617376) (lf 8412670162993851039802) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6241869853) (lf 74772159692808) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8560036935707285307424) (lf 3244301) (lf 3244301))) (node (node (lf 56628540137507) (lf 1572928) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 9150539933640156676168) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134604253569890156580) (lf 666609713080860684) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 1071978764487606308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1433745) (lf 3539313) (lf 8781623053369664536624) (lf 1433745)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 8855464093750886432854) (lf 6107603027) (lf 6107603027)) (node (lf 1876141) (lf 7010456383720266088468) (lf 1876141) (lf 1876141))) (node (node (lf 963870386419851410) (lf 7527109337371195686940) (lf 1044942872669454404) (lf 963870386419851410)) (node (lf 94905178124558541550665754) (lf 7822320307239519846454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 8559919828922833928200) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 828759098526138390) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829783) (lf 105564659515436) (lf 10805829783) (lf 10805829783)) (node (lf 1017928978064244931) (lf 7822320312737077985344) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025195727) (lf 828759097586614280) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522841) (lf 1071957877122252832) (lf 3522841) (lf 3522841))) (node (node (lf 58827831877675) (lf 126457528238156) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 126457259802696) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608643239) (lf 6272568601973985820684) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 855775193363628070) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 882796791127900198) (lf 286739)) (node (lf 102816082665643) (lf 117661971955796) (lf 102816082665643) (lf 102816082665643)) (node (lf 127557845983368) (lf 136352864600136) (lf 127557845983368) (lf 127557845983368)) (node (lf 135805726941351) (lf 7969669056758351577100) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 113261375897744) (lf 3506547) (lf 909831590682116158) (lf 113261375897744)) (node (lf 1080969475564880044) (lf 8412580083304722071596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107586579) (lf 131955757547606) (lf 6107586579) (lf 6107586579)) (node (lf 62129856929871) (lf 828750302298767380) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5972959255) (lf 8412553052910864777244) (lf 999910174259494982) (lf 5972959255)) (node (lf 102816351084699) (lf 7896125297933001785398) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 6272559592575707807752) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781943) (lf 8560081966206000955414) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 119858310889516) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 7896125303430559924288) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245099679) (lf 7969786148149640167432) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326235) (lf 882793492593016864) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 8560081977201117233194) (lf 1409392645)) (node (lf 33538393350181) (lf 1753174) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053962173263995074) (lf 119860458373196) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66527500738633) (lf 1044912086343516172) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456905) (lf 3506557) (lf 127555697705030) (lf 11879456905)) (node (lf 12416606357) (lf 8855355984270085161004) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632852) (lf 9150666047623862812768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 7010555462912068419604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 102815008792731) (lf 8043681221830785957916) (lf 1044953867785797712) (lf 102815008792731)) (node (lf 35738356211759) (lf 119858981978166) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930377) (lf 675614715594063880) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904768684216) (lf 882787995705966614) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 123708011454623) (lf 125356540198966) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 8855401031261475225664) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179297) (lf 8191210127429340741640) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 855777391849848868) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109960827576452) (lf 3408225) (lf 8781695107665167712298) (lf 109960827576452)) (node (lf 7449468971) (lf 131956831289446) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 9150548947436481200212) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 101164465651724) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013756563) (lf 136349911810076) (lf 7969876249829001691198) (lf 12013756563)) (node (lf 105015777091751) (lf 119858310889516) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9150666053121420951658) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 909808493958610964) (lf 16175145137) (lf 16175145137))) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 8265006138411358617658) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066907) (lf 7010483398720960593928) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 720660608143589402) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854519879) (lf 7822338331533634011208) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15772475619) (lf 972852292208951304) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 972881979022753828) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918820095555379332) (lf 3457387) (lf 7969876242132420296752) (lf 918820095555379332)) (node (lf 35737416605713) (lf 7084387488397454164012) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 9150639019429028773972) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411765419) (lf 1071933684510752780) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5838659603) (lf 6863008536317934354460) (lf 8781623061066245931070) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 136350985551916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 130854232744046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 792716001010810902) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 8855446047466539712540) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 828753600028393480) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 792721500716531744) (lf 3211535) (lf 3211535))) (node (node (lf 1324114369164197927) (lf 125357748158536) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 127558718603460) (lf 7010429357724455305228) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506497) (lf 7969786164642314584102) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 91264834388006) (lf 1204357)) (node (lf 129205167022243) (lf 126458065109076) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175256455500821782594) (lf 9150539935839179931724) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1108013067185963174) (lf 693631313797922828) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 3288473613) (lf 3424633) (lf 1044939579503476798) (lf 3288473613)) (node (lf 1080969475564863632) (lf 9150449846254446313516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916739) (lf 123159932829786) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 720657309608706068) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972860937) (lf 7379562406379015110684) (lf 122052099571782) (lf 5972860937)) (node (lf 102816283967642) (lf 9150503894947532996662) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288969) (lf 666607516339306504) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 101165136740374) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 128654404042796) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 7896161332227578953792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708908190) (lf 882806691161735176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 87966299504672) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7231979454286396899370) (lf 4630814725)) (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044872) (lf 7969759128750899150860) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1543675923) (lf 100066027552796) (lf 1071967774337515594) (lf 1543675923)) (node (lf 1458324) (lf 8043735273822407524396) (lf 1458324) (lf 1458324)) (node (lf 119311307530437) (lf 8855473108646722584676) (lf 119311307530437) (lf 119311307530437)) (node (lf 1076488969238724782) (lf 7231979442191768993812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 120409073885339) (lf 9150485866255372320796) (lf 8781695132953935151192) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 8855464076158700388406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1117015867454570696) (lf 8559964864919107715080) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007709) (lf 972859988790263830) (lf 1007709) (lf 1007709))) (node (node (lf 123708011454609) (lf 136351656640566) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 119859653066816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958062240) (lf 7453367386077380771848) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195179) (lf 101166881308708) (lf 3195179) (lf 3195179)))) (node (node (node (lf 109960827576452) (lf 3391845) (lf 101166881570864) (lf 109960827576452)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 8855419056655101018196) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 855760899712466956) (lf 1925227) (lf 1925227))) (node (node (lf 5704425491) (lf 7084324429206577840156) (lf 104458973921342) (lf 5704425491)) (node (lf 135802102669479) (lf 9150593961442522431532) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 666607519896076296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 6125012669280108625942) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736280084) (lf 8043744272225569259548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702576) (lf 8855301948771138011194) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122060489244826) (lf 7969714090555602108424) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178761) (lf 882806692369694746) (lf 3178761) (lf 3178761))) (node (node (lf 15235113123) (lf 112163071557696) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 8486421118188385828936) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 8560262102494514708488) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 972885277557686308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 253969) (lf 3309935) (lf 1044931877553094704) (lf 253969)) (node (lf 11216124826914795126800) (lf 7896044227642150830124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 8265123247394833252438) (lf 62128917192777) (lf 62128917192777)) (node (lf 1925349) (lf 828744804740546580) (lf 1925349) (lf 1925349))) (node (node (lf 10256777044239291965458) (lf 7822239228152575868956) (lf 107757508804676) (lf 10256777044239291965458)) (node (lf 136902151184567) (lf 8412553067204515938358) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 630578717038575624) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 828753600967917590) (lf 958549) (lf 958549))) (node (node (lf 2080595991) (lf 9150620974244193681436) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 123157785346106) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 747672310303211528) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 8781442900588476366880) (lf 3326223) (lf 3326223))) (node (node (lf 100067236438178) (lf 136352864600136) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852041) (lf 123158724870216) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273252903) (lf 666609716033650700) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 909828290939273254) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 8781559997477323096102) (lf 1597587)) (node (lf 1053944578930204834) (lf 1736788) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 120410282221763) (lf 8412679180088710447180) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957257) (lf 3539321) (lf 107764488208452) (lf 5435957257)) (node (lf 1532083) (lf 8043681230626878980140) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 8855491117547673960538) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090855) (lf 792714901499183124) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1261056276323024904) (lf 8265006121918684200988) (lf 1044957166320730182) (lf 1261056276323024904)) (node (lf 4094124061) (lf 8412670160794827784246) (lf 4094124061) (lf 4094124061)) (node (lf 119311441764553) (lf 8559955857719852957704) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775456473) (lf 1071957876451164182) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 53330676293663) (lf 102266795671606) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853827) (lf 8486457142587358347328) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 972878683709308936) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 8191327234213792120864) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 8781505956480817807402) (lf 10000375941)) (node (lf 96768634470540) (lf 136354475212896) (lf 96768634470540) (lf 96768634470540)) (node (lf 12249052440094493458500) (lf 126457528238156) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803303) (lf 7231916387398939181068) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570256915) (lf 112160655638556) (lf 130854232637520) (lf 5570256915)) (node (lf 30239992635415) (lf 116559775957036) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551708356) (lf 128658162139236) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129856716849) (lf 8191210134026410508308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981871590655615122) (lf 8043699236229295472668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691405471) (lf 8855491097756464660534) (lf 106115691405471) (lf 106115691405471)) (node (lf 52233044189211) (lf 828747002958528520) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162371) (lf 1044917583902015510) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079184) (lf 112162668904506) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 9150593972437638709312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 8560172030501967134728) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 972874282441244708) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9887797112474236461060) (lf 3539301) (lf 7231979457584931782704) (lf 9887797112474236461060)) (node (lf 11745452199) (lf 2031736) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 13355992209000575549482) (lf 8560145011103226118156) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 117108525670547) (lf 7895981168451274506268) (lf 1071961172301365310) (lf 117108525670547)) (node (lf 100617327796375) (lf 8855464070661142249516) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 720652914447876108) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 6125039690877872898070) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 117658213859356) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 109963645616186) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321755) (lf 792708304429416456) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 87965628137504) (lf 3326217) (lf 3326217))) (node (node (lf 10773348923200854310916) (lf 123158187999296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 7896161336625625464904) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 5534689831825006821388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 118753162035236) (lf 3244351) (lf 3244351)))) (node (node (node (lf 647215) (lf 3457393) (lf 1044931877553176624) (lf 647215)) (node (lf 106114751783085) (lf 8855274919476792344620) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 8855446079352376918102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974477) (lf 7969669061156398088212) (lf 1974477) (lf 1974477))) (node (node (lf 117658348609682) (lf 8412535038512355262492) (lf 7969903274725300846660) (lf 117658348609682)) (node (lf 34638576115755) (lf 7896071254737473241142) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769431) (lf 630578719320277000) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 828755799991205910) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 128655343566906) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756454942) (lf 7231889363602151653384) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 101165807829024) (lf 3277079) (lf 3277079))) (node (node (lf 1035927981531652258) (lf 119860458373196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485861384) (lf 125357748158536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 1044936279760633894) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 828759099868315690) (lf 872488965)) (node (lf 33538393350187) (lf 126458199326806) (lf 33538393350187) (lf 33538393350187)) (node (lf 129207314768067) (lf 8265123241897275113548) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454243913) (lf 101164465291276) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940489) (lf 3391869) (lf 111063023042630) (lf 9731940489)) (node (lf 12282388643) (lf 7822338316140471222316) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 136354072559706) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 6494019607249497178132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404224882845128286226) (lf 105563585773596) (lf 1071967769371213898) (lf 10404224882845128286226)) (node (lf 11658630518499585654812) (lf 8412679167994082541622) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 136903762043081) (lf 6493929528659879837704) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708339416) (lf 7969849206241004863510) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6510092321) (lf 116560447045686) (lf 6510092321) (lf 6510092321)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 7231979435594699227144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 101166210138148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3162463) (lf 93463857643562) (lf 1122313)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 9150666036628746534988) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 8781442889593360089100) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 123155772080156) (lf 1071978769453793374) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 9150548925446248644652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118761551593620) (lf 128658296356966) (lf 118761551593620) (lf 118761551593620)) (node (lf 1657386792259289136) (lf 81369229738004) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1286173) (lf 8633995046589074866204) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 7379562422871689527354) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 104576584825608357357961290) (lf 693629114774667272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 6125039693076896153626) (lf 3227907) (lf 3227907))) (node (node (lf 2885984291) (lf 123157785346106) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 9150639008433912496192) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 999873890375745544) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 130854232637476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 112710479126669) (lf 3309929) (lf 8560145030894435418160) (lf 112710479126669)) (node (lf 16040452263) (lf 8264961094718503436332) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 8634103163766457532500) (lf 16040714443) (lf 16040714443)) (node (lf 16040943787) (lf 76971183226892) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295474325) (lf 8633850931400998748188) (lf 1044939574134571070) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 9150638997438796218412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 792721503199559712) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 720658409120333846) (lf 2023635) (lf 2023635))) (node (node (lf 87971467575436) (lf 9150566931048665137180) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624272048) (lf 8634031091878768312378) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321749) (lf 972852292208590856) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 7010528447911373914144) (lf 3260685) (lf 3260685))) (node (node (lf 56628540203047) (lf 112163608428616) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 13134604255219358924836) (lf 6124985642184786214924) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375425) (lf 1071984262045827108) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1695889) (lf 3359091) (lf 8781650074967428808752) (lf 1695889)) (node (lf 132504104607917) (lf 7527136367765052981292) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933395) (lf 125358687682646) (lf 5704933395) (lf 5704933395)) (node (lf 1679533) (lf 7231817312605183361044) (lf 1679533) (lf 1679533))) (node (node (lf 2214780949) (lf 7822257242551085383708) (lf 1071964470836330564) (lf 2214780949)) (node (lf 94905178115550791936065562) (lf 7896107283534492270646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901719) (lf 5534689829625983565832) (lf 8120901719) (lf 8120901719)) (node (lf 16712130791) (lf 7010555464011580047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 109962706092076) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 7896107289032050409536) (lf 1613893) (lf 1613893)) (node (lf 123710025195679) (lf 7231916385199915925512) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 855771895499833376) (lf 3162395) (lf 3162395))) (node (node (lf 58827831861283) (lf 128656551526476) (lf 58827831861283) (lf 58827831861283)) (node (lf 128107668906121) (lf 9150639012831959007304) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805726957799) (lf 6493929530858903093260) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 855775194034716710) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p36909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4402252bba3ea016295bd2b701e94ae607b92b7801e45c295ac0a7010d013e01a804ea42b00c490a52b3801e03d2958c3cb00994abe35b8472a55b169c27452ab8d0a2952954c3c3254f1fd43a752a58e8e49fa43ec87d0fd61fa41a952a38f021fda950c4c10b254a7e3ff83c28ecf01e44028766a4e70dbc93951f9a3f201e28eac24323a94a763fb88059136201294dc24f010d1d9603c876511321d3c020800324cd0a061408086a53302a40d952978072019a94ac2d9068d4a4e051928ea5231adc52a528f84a2021a946c3e508e14a260b89288a5170d34487528981660ae43ba528780460102942c07f05194a0e00f8058a50325cc4b8c68512e149fe224836f24fb0f641e247698ed201e293dc81308e549e612d82188ed31da493bc75300811dbe3b78078a4eb12d429852738ca2104a938d25b078916362cd858ca4df087453d42bb85760ad48ab526d84d22772935c76500f149a62cd88bea4cf476c0f15255a4aa01e2932c7a511121f5c1975263899a115c1e4526181be12f2440c8a111021b6a92fc7530f8149761a68272a4b717a40f852598b3611da92bc16500f60204349832f0d620d2414651f9a3f2079a92ac76b0fb321b43ec525384a6487a8f4c00d00f247a439d525181720aaa3d9c8450f65493e0c584db01ed493606682ae8fe322243f8524b8d8a45a2924c0b923b9491e17c8330a48b0fe41d847ff8fba1ffa8fad1f500f147ae17c807923d6047a2c6c07908ee16343b25243a45e0d4a920c7530eb948fe17c8200a47b155c240856f0a8148ee2b78ca0a473054c15747cd91421f3291bc03322e148d617582e2a467206c3ee8762a4631ecc4228760a45f223c3f147438e86206a916c1c704ae0862915c2eb055548a612881eea44f1c44912c735111a228444f51cda39a0682911c07b23f51c4e375847d0a161564389474b8e96209a41ac8a11069223e448888e8edb1db403c4821914220828c2c0a723f51eb63d6918504d948860d68362a43f06141a351f3814247ca8f8c17723e11e8604f87a0a43b01ec8e551dd8312477290dc07923d21eba90cc8990f59485e44487a48ea722243a95215813e01123bac0790eea03ba3e5c8ab0f95484e0418346a42300cc023475b91361d6a8e7d1cf04dd455e36d873522ae21fa907c89b0f5d47e68fc87a4a41b06b41b2520b82ce050c03c805723eb1d9444c87588f5300e403447a1806201923a3c7ff0e8701e43a3876e8e731e843d487390e861d3c3fe91f4a4131da403c51f5a3ea01023fcc8890ff1481e3d488450ff948160e081e2a4070dbc26683c8a403096410c51f7a3ee01e28ffc05504da1d6c8fec89b0f7d47ee01980448eeb1dd48fcc8890ed147de3b682710f871d0c3e151f5800a0f128f9c159239547c626680ee8f0b21b43c251ef843a47428f6c8990f411e0644d87808feb22643fa51eb8f0247a644d87668e7b1e0439e91e78ece01e28f2c3590685473603c91cd0f21478e03d8284a3c302e407a47778eee21b43d351df8e861ea2431c8a110c5477616480f4a3b71ea403c87430ed9476612c8214a3af0fec02551d5838207828e9c0c10279474613691cf80f21ef48e6c8990ec9472e01b8064a39301ec43bc07d068d1d2635e83418e9221da19fc34101020cfa8e3c08306851f261cf84b68e9b1d343e451c58a321c8a8e1c1c903961ba28e0c63b0e3d1c4e25388270e261d2e3a58894a37f158c0cd85a0a37b04740a751a5a34a1f2a8ddc295055546e638182ed0e4546de2d086ef08f6212441184a6a367122c28c91b2a36b122c8d9c0df09711f7e3ef87c791561f1a8d8c0850b2146be2cf88211142211a8d6c6eb0e2546ae07682bc9107220c36d51a98f16208e44888228ef71d2c3bd51a7903e20ce4558832a34b22ac44551a38c6e1c7a8d0c6410e3d467e0d685b0905722ac415430d86160c341518212a33b0a0c13d808680bf017c0d5815ea33706a402f815ea3331bf427c80ed099d465e12c8210a32b095c10951938a461c7a8c8c88f112221228c7c00f002e0ec28c6ce5b0452419a8c5c0a7008946268c48dc707ae36f28c4c3ed1b960f6c6dd51878f42461644c87bca30701ec03f858e8fa722643e9518180fe020c0d943ed87da0f546e04047814a011a8bfc7fb22fb21b43bb517b852e0aa28bcc73510a22244451517788c2021a8bac0bf093945ce0c0858aa2e30294022516f814a0fec023483f913220fa0dcc0b901c506d60dc807b036945b62938726a2d70ff4024516981520d6c146516788e245963fa858d9132204a275c2550d59139627586df09c916262c680830b11458e37382a8a2c31cd41a7889f11421f828afc6f70a221c4a8aece03020e394a8adc53f22b31cd441991579156227232fc65f04b608528aac1c704211966395840d0cb1454e37587110bb64546446884f9142213a3dcc7350f7221e4452514f8e56156c2068542a29b155c2a0514b8dd61bd427f8712a293032409b51478dc61b7c3078609228b097c0f751438dd61bdc3894909a2860c4c18d8908a287246c18b8b4ea2830c6c18e8a8ca27f246c18c88e0a27b123c248801aa27709a435f51398e5a0a4c191831305f5434e87590d30bea400a89bc1c704ae07da89ac5570e5615bc240853e845709a4115470f8dd61c3a617c46b08de30ba899c3bd07e9) (ReplayFast.packedGroup 6 0x21a9d5c25d03dd02be05780b31bb14ea6063813ca74f1cec3a853a58b924e8e38386e8a4cb0ae493281e8a74301fc03e86aa8f5f08ec13687af0401080e11d81bf043a080a9cfc4590bd60f129cec6b704e54e6e0c180c101f94e660c2830504b20cf2147c235014601a2143c28f00fa0a1a9cbc333053a0c229cac253068d4e4e23084eaa36f23fc18d8b4289e31ccc27891b6a723124c2a7538f817604d29c6c39f097d4e2e24687c8a71305fc9c3c25906894e1624684b6a707148c9be43b990a221921d7c3af00260ee29c0c83d06821afa9bfc827110d4df624684b8883310649905289825e4a229bdc821109e176436b84a4a6f3123425e5377852e0aba9bac063025e05829b9c70909d94dc61d184bea6df208c252536d907a218432d536b891612e23dac8590f691f3e41187cea6d306b41b0536786420c2a3c6c78d110d4d96423859ea6c704bc2a75361874612da9afc827112a46b29aec823094d4d6e12c8342a6b31fbc40a5357833e16929aac37f0bb14d4e2e285c300354d4642c887e850312342a6427984f20a022a1c5590a8548be9178350a69f06ac0d28086a69b02a40d8534b81be0aba3c5c78b0f1e223c39a86cb23594896912870ea6930a5c18453478a4a46829a2c88f10c94d0e44791aca43f16dc32d454388fa150a7aac259060a487a790c0a1010d1f462fc885b0fa13b5676a816f1e413b5676a8ed302ee3d5276ac17502e205e476a4f2182e605c479053418eb61fda71cc0970116025471c533f86de0f7c99ec3c526774a9c0205339899a22148bf80eea66f009404a83eb00814cd611f834d0eda1f5c19653338062019a998c0c1256d4cbe0c180c102694cb62a39148a65701fc03e92a50b8e1aaa994c6b30bd61a3a993c0c7052e04d2992c0a722d700d48b55323830603d2990c4930af6153298fc0bb02f6054c09a531d812200ac21a8058a63704d409c80c90a994c660be8359036d4c5e0c68590a5b3173c96c5105a62e113422b9104a62f44742259106a62b08d48f94205848a08143b7800b253d47ae12291ea840b091417c8204a40f45041d841e5a40e0792989c29505514c4617a83469cc7113c731530f889a2132986c189010d4c2e0c580f4a613003c02253078aae2072982c2550d8a0a22981c08103614c0617c8171023d4bfe1a18345053a0c3a97ec337010d4bee0c69176a5f3038c05e82a8a5ef145c24587c8a5eb167423852f386d20f0a34cc699010d4bc643687aaa5df45041da52ed83c6002c1e252eb88c24a928bbc26122ed481e90383c6a5d3171c3075189844a4622973c43500ad4b961fe804aa5c71c7417952e180fa01ec1a152df80320eca96bc84d0ede1d3c3ff8041000a0f0a93dc84d24f54a9613086aca51b13042c55289852e0c3a93ec2f5023d480e90180f4a4d717bc92ec369078949660c491e0a4af16d48a9520b902611c2901c0c3055547fe3d98202a31300a40df80552462080a3d6c21d037e1eb28a6c7350fd20d428a0c37706ea1ba289fc173109922ae13083449153221c425859e914f08f40478029045247fa3e9c2e701ed0cbe3e9832e914b00dc0ac92d685cf1c2417042df85be1b8417348a3a40e0f12450c45b24ad1eb611d87ac913f0234905489d88a24a9244dc097251922662269258912308fc92e488984924a22442c4532405220e30a918890f3112c93e43ed87de0fb232dc7290cb5195e39486568cab1ca432a453f8e5614fa2eec6ed0bb912a637784a8895b1bbc25644ab8dde12aa253c6ef094d1c46375871085f71cb417d45438e56150a2a0c72b0a8121c6395914c85ff1cb417f42fd8e5a0bf238ac6eb0e29129637784a490df450489f422b863208aa2efc6ed0bbd176637685d88bb71bb42ed48699122220a417c891105d2146448885090cf2284442480d914220323c4c8a10f111cfe444873e90bb222442e479d91121e723b8c8890ee1213644c926a8e6f226439b4803913221a23f5c89910051fa63f587e88f771fac3dd478f8fd61e3a3bec7eb0ef9212e426884a9073213441c4831909a20c2413c84d104d204642688108f1b21343c6486190f2219a42dc87910b5203e43c880e900321e4400485390f2214a3a2c8ab0e89216645588608fbb22ac42c44898fba1222436c7dd10e1206e3ee881a8fe71f743f94845908a21ba42fc84510bd1e7e422879e908721b4421479790da1e5a39dc89b0e751fbe44d87ee8f37226c3cd473591521cd2443c8a70e69221644f873490ff227439a483d914a1cd240ec8a30e691b6e44386da8fa3221436d474590fe1b6a2b5c83d0ad5122640e8488863f1f4418f400d8e8a00323a0c74100191cfe39f800c8e771cec00647378e6e003296ec2f902e20914196523d8e5648f28e2c7012389468e37f91a2a2df00d48b747ad8f5a080a96dc17d23c14b662e6801aa5af0284033867f00c94ade0be80f4a3fb147c380871e8f5f47f43d7525582fa4ada198c7d7066115ce2b9925506614b5610e81d4a5a706042d381b2a5a3169c0da52cf8302164a966c58f0b221f6e24985528faf21143ed47a58f4a22243eb48098fba20223bfc8990efd4b2e047822900520152964c017076d4b1e02292c580660aba961c17d010d486e95e9228840b486c10252c18d6a17b466152bf84b61aba3b5c0b9055d01e63b58078a57b)) (q (ReplayFast.packedGroup 6 0x279ca87c629148154361c7838d13bd2fce30b86250c462fea5f8cbf517e62fc2a39c0c928e545de04f9176aa1706f412481e0a667027c99941b9806606e2a84c48d0a9d541e0c3938eaa0b024422792baa37b15748de55038b96006aa80c36b085a103aa7fc30f068d53f633393e2a32b071c8ca54fb814a523aa7cc02f07c6175c1ca4d3388ba34caa7bc0c123b953d605494f3850a19e414654f185ba0b5c8e186e906f6006a353c18906891a9635280850d4d53be36e86e3238653b612881f083b306f40f081d929d71e6c3d154e987c210d4015809108960da4a7494830fee1fe43f788170726141423854e987c210d4015809109ea13e41c9935908e147a6059816f23d1316e27a84f909fe316aa73c369089610d4015931d25761d7407587f907855396053948ea9c71bcc2da94550e2151862fa9460a99b0524a66479d8eba1e740eb54e185e6537e14a82aea9bb156423e84a4a9b706f4a4654d98e3a19329d7d3af0b49535e2a48136a7d708043d993eaa9ab0d541a254d384822132a68c49d0dd138460a481411c21533e4018692a15b1b7c37382e8a05742fc8568651205553361148054a9970d5c9bb833ca99309a418c8352a1e743cc1f283eb222143ce87783f121e5531e0a4808d00ad531638482e8a98735246a683cd1a9552b61f18dba9adf0f346954d6b87ae52b26b4cd6b1ad20f346b754c184520162a5fc4b5055d52f63a18474a97706f40f054b983fa44e2a5bc74b0e290f9e37a91ac87b70f6c1f38daca22b445487883f321e544561f483eb222944061e983df07ba4402893c3dd07b20f7c8935205848648123dfc79b0f7d52d66e083cf1b6d52ce33c864ca963370c2198cfaa90b04bca4254058ab250127c4cf8707b23e220e2c1c507de0fc488a41c5a21a0fcc88841c3838a070c3a254af8e8a222aa56c3d11b6152ae37186dd09d152a62da85d88c230f4c87e460d8c221b743064f4582d2375a79fc1691e7d38661e990969c1b38347a281471c3138360a481411c1934ce2a4858e8ecf1d9c2074ced86de103a675cceb1a0633a40a18d0099d733ac67681471a6533ae0a4814119d5529ea528d90a67b002c001933ca94b0f641f29092a9474d0402b4dd387b20f5c6e954a188f612927acd25f04dd3bb67768d5f020a3d62a4fcd97020e3482a4ec0ff1a413a1e7438105021639ba743ce8702023b6aa4dcd2b01fe344aa4cd0a50bea42faa4bc105021639d2a4acd4d1f1e0f7c7c9549381be0ac2a48c5bf0c1d523e1ff804c8cd3199c3348608a91b08f4933548b8e72078a3efc7df06a1522637186e703a1521e10c9485853a0c2aa41c369079e0f0aa40c1bd28c3092c0f1527788e249dc40b4031806251828ebc03523ad51fe041807f036d51f612b81c7046246543368288a52b097494a547b80fe01f4357547986e61082a3bc0b1028e0482a3ac241011e4822a39c547027951c68e181eea8df14f4092546d82de02cc077546b86ae0c22a34c49528cf0dec3745465848607a2a31c17501dd518604f8048a8bf067ca2ed22f0e29516e9a785aca8b320f44308654a8af03dc1745455911a213c2ec54538de61c3aa28c48b289f1c24374544d8066012aa25c5250f9151261c694478b6e1762a22c38b0c4e1762a21c55f0a0218941c6937aa883057c0ae803700d150fe38484e2a87b0a6c06c82aea8771a142dd8654a8730e641d3801aa593003c9645437807201b2a1acd671fd60f4c7f654339fc23fbc3288ff8a8633bf47f182b9209150be41584cea85b159c0689402a2af1bec2dd9156a857033425354298a3e4dfaa13c6ff0e414dbe1bf936e915311b4454542585120d92a11c6e7055550869d785a0a83f14749bf46db8db6507641384a4a837103489a54198a4212daa0bc51526d5505681082291c59504e22a94118d2621143b6540fa6862072a05d40b281b089410e8e34a81738841108fb0a81316dc2ed5407868e0d8aa02c47d094d46ae37e91aaa80711ec27a84a6a803103432d53ff891a154a9fec5fb0dd14fee41e83410d751d263a4883ca7ef20f442985d8a67f114499f535183fa4d4432b42fb8e5a0c5417d4e158dca0aba704ce151c113a2637b93fa9c2b4fdc74481471c2938267048f40a7f70af48d6874d8e9a225a9fcc74b094d4dfe38087229c1f05240a08e0ea6bb4d7440e4e7da6fe1292704ce7d029238229fbc1410286379a70ec1471c394fd612b81c703e14fce1f585d713cd283650689f30f970e2c4f042fb83fa21fc3e582faa7e307340e786e8a7df1ba40e7830ea7db20d442385a0a7d708ec3b653e98b4e164239bc1bd0e6d4f9e054835b05094f962fa83c6a7c74e4421453e188a621329efc1bd03a94f7616a80f4a7b700dc051822f00d14f6605493d782fe021a9eac0a927a706040435099a1320f948584bf98c4e188c5fc4bf38c3a188430c8bf2a7a3454438853cf86320d429e6c49326c54f2e28a91b48bbb16dc2ee53c9885e10b46f453c7863209a48b053c5a68a195a9e1c6bd27830d0444953bf904621929c4c33f052e4e2419f817f036248e418753bd9be204246eb53bb8cd619c4210533b814237ba731c44b07b24cec1e34e619cc6399c22a8e60a773007c2178056a76f14f42074e638892398a9dac75900a94ece3c2875f00ad4ec61298344a75f212c44353ad84b2) (q (ReplayFast.packedGroup 6 0x59a68ca9667ac8a0c22b32c1d10416021ab31c6f70de62cd2b30d5bf0666049cb2fc0f705bd597691e856f26c9596e2dd86850cad5966375940eacaf0a5c9a5565581be594e25e86e7055d5946b1d830b2c9f05fc0ae564dac8a0c2ab25d645003659260959608a1bb13fc2898be08b1701fc2c54f7f9efe43742ce8f829eff16642cb8f7eac8f3e0486d859b21c5591615182a50035590e2e281d0ac831bdc37a8af6ac7f06dc0af563d810a01fc144563b82ba058405081b6ac731cac3948c98ac6f09a41a75635849e084ab19c87f1066453a454c561115158c615185c50dd158be2b79365226958b6b0a91acab8f143cae3562b83520d8ab14c11b229d589e0f5860eac4b02040c6830cac471b3432a54578e060a74184830b232a049c09594568f6f1edc3f1834f06a60c840c7830902c607e4028822cac431cac64d561f831e0572b0eccb7071e30f2af2c72b2bc9586e43387e106a531362af8557189924fe2b18561127d58661b98426ac2f20bc41b56158dee2ce2b09c0f509d9053e2b1814eac2315bc592560f8e0e172c374560da32a0c22b00c6e30dbe5802a2cc29d28b202ec187560b8632571ab04c30f061609641095607ac0e155c2b08c26ac0f30c42ad8c8eac0b11a42cf5603853a5142b00c1eb0c2548963759224abff0dfc9e855fda2a21c3aafdc03b076557e63798c36abef1c143744c29985215842b1893aabeb57d45c48569122d57d62b08563122130a6614856912c557ceaf98c310ad225a2af9c5610ac6250a9b3c11b26cd57c6629855b182157be14e87030dd124ce2ad8932abdb53cc36453d1a7a2511aaf5d447283b507442a55e9871e39f2af3c5590aca309aaf2c47d1cf9578e1c7937aabc30c6444355df8ab215942af8c1eabbb1c24a3455db8c821c9aaecca652baf03b456055d581420192a2cc29d061e516409b55d38e021ba2ae8c4cd1be5486e053921aab9f07e490f55cd90be1ff2adcd5b910a957261de862109f657248d655cb8fba222aae4c89310b617daae3c19f275d571638382e4a87f124ca1f55c381524c0c1424e7d8dde39f2ae0c6370e4156d61908308a6db189ca2448118de656d22eec38f0dde221c40e936d1022214421c82250bb9519e1bc9466ab7f0a74199830aab7b11e4253494b929615a460755bb833a4532adcc827095956de37a8baaab6b186438855b38e0a1822ad8c29d274956be86d90d1079a431aad6c401006a101aad5cbaf226a2eaaa2cc29d06760c222edc7290b6e45e42ed4e6b8e5216dca2c4e679cce38fc35c8e6aaa5354a427255a98dfe184aad3c621147556963828612ab47066c48c55a181060d12432c86510a2511aacfd31f0b5556761919560aaa31bd4aa85365906a4d92acdc5030e29566624a801aa487490c8d6559790b221caacac6cd0e1d564e1bd8428ab2312acac7c82710a94d1637993452875514e30e9452ab1b060c0608136ab17185438a558989e6503aac3c6232b0b219cac1c88d0e294efe9df84a6ab0351a421455778c6616fcabb557f8f1a0542abec5b50c2e4fdaabdc8632af321d435d55778dfe1822abac01b054a0fb624b86e8838b07141f6557388fa150c8d3d1a7094955c624b80f126e555be9bd888ca133027493d4d97a132365aab6c0d10e254d7e9af84acaad702040db5191a3221c52ab4c68518c9559e1de85f690d321a4432865a9d8b0ef47625565999211bc60055638a4e16a2ab0d22f2285557e0ce93aeaabb0ee42ed555b849e0a32aacc88d0e1d555e376936caaab1894a24414f833a053a9b6c7290b6e4db2aa9c25b0d55554627b940ea4ef025c93b545f8a22517a3c5c6eb0f1547ae0b891eaa9fb117ca7e54e38c32538aa66c0992999553e052804ca73b02749ce4e63812e398a99cc1772671491e1229246a6531164994489d812e2272a60c6e5061546f618b91bca63302a498c5115805253026b5c3df1ad544068809114a8df05cca3753df80464f7a9f2c45927c92fe630c8bf8a5cf024497353d984a64f629f4c18127d148fe122923e9133026c44c489181322242939c45124e50b0e0e482c2aa031124a804d33830e34caaa6c18729ad531e01394c6a4970954925554b82fa03da94ac189252922ae0c688aaa6470304991528381164a0a8afc6eb22bd51ce0c39472a9df17f4a77532d830e4cb28aac25722a9552633084410466550a81dd03f20760f4c6bc5543aa76550c0345547884a108c246837309795516212842300320de49b18216aa8700440098213010a108aaa0c5f5291554fe0978550aa7b04bc2a786e7061d54ee03e807f04260064211553988c254de12d8086aa6b11b42cf55338e96452aa98c5210b5154be4478710aa5b06b42d647b98f7208b2a95c29d05c154a6a1f92daaa4f145c25b5525807e0dfc202552384a207d2161c2c303e54d169a291acaa431b94307551f8d7e4f0438a551d812a522a9c4c3572711546e14b830aaa33117c12d86670d51522e99e948aa8cb11840c6858ea36f0704a324913a36e0c4c18b8912aa2f0c4c18b89149e93255c18b8b669c3b156470e45dd871e177270ec5670aca24da708ce111c3a3d22a87c6252a1d32c6312861f0c5232c2a8ac3d921e5544e5fe86851801449e38385bf0c11220e4f7861d13d107160e2888287db07146e583ed1b9d071689381c4aa23) (ReplayFast.packedGroup 6 0x54fa3f2c3410fc92eb606280f88b3f28e433d859e958712541be459f94a219d451696571812167c5619621142e2eb46258a050a06103423693452c5e566c62686351495313628182972d76289c52595650e0a457c374860f13621254b349162989711f414b8c41189a20dc625811b2b7e2cec15786f7019a1c4a626c503111e208c8af84a7167603349154bad8a060a5c3758bad140a140c375840d08da4d14b17959b189a18d45de960b15b5313628193450e1a1bac626960b15822b6c0cf85a52b66211c424868310c6588c9a14c4d852e5aec5de8bab0e0a1ba4307849522c659a41794bad88fa31045728bc3063221fc4438833104e312c64684a68b3f167c652867b0b3e332c33a9657189a588414b8c6915c230f466486ef08da1414b058bad1781167e2cf8c8f0cf6167c64f9657181219d414b962118a62b1c6138c9d0dde11b4282960b175a2eba2cfca390b3e295a29fc55726ca14fa2cfcbb30cf6155cb1096570b3e2f145738c6d06321bbc43f873510661fa4b3e811b2a3619d419096371999167eb2b8a170cea0a5c5028ac3050e2954acd96210b3e15bc206850520e1566e14b96bb2c9541c64ca89dd144e09a4380851f0dd241c424a84268b3f1bbc2ab859f171a2aac18c85052d69167e23e8557081a11b429f8835108e14142cf559788ba1092561ca51145a19ec5615565852e11f42ab8bcea95f125437451af8e2a2f3e8a7888c95872b0c5e78a572cae46bc6188bef18ba10341c4850729ba55cc413811b112a56fc8a18b2ca35f595c60489f1140a5a2450b514f90422fa692684a6979f19ecb2b8bcf18ba2f3c5618cab15a22ee418c9676979f595c6048ac32c422fa4b2b8c092c422f3c64d847d187a3004b5f96870a7a46ba5e7cbcf0c2a595c6048ac32c42453c6138c9f175e2fac56383890a1a0c64b3d9224a29f1bbc5e786152cae3024561914f2d122e346218aab0632566a8a7c6ef180e5b04acd4c8d819a046cb404bcfacae30245619621179e2fa66088c6d156e2f7c5cf84690dd60c64ae34bcfacae2b0c33a86ef052e59c408d8c092c422f3c6138c9f175e2fac5638c9d08d218a45f44bcf8dde2f3cb5f8b8d18863104555862908de2fa6134831927012f3e37796c12d062f52561cac317670a5c5d6c2f105511d261348748958719ecb2b8bcf18ba2f3c5d9863d2cae302430a96210dde453c5f48ac3175a307c646831908d659aa8a7cbcf14665ac408d8c31295e2fbc20685092ae52f3e5d9863d2cae18cc5e78c692d3e565cb504bcfacae5ac408d8c09176618f431986150dde2f3cb5b914f2ac92f3e37796212d725afc6208aab187a2e3418c8bcead731bbc60096c1229d5ac614b96a7aa3645ec176969c976719ec5d98c312cae2ecc6088bb3184e5884b588bb32cae30245ea85010dde5a9c5558b8d183a0c642b796b5833e50825d9d6b12cae10ac14b967102365ae462e842b2cae3024b108bb317d22b0c5d683890a120c64b5a4bb388fa2fbc1c485092ae639f42068bb306322b2ab5cc42b2cae5a9c14b967102363024b5c96c317be11a4b6256a7852e5aecb2b964b2d7a5a9ab62c50f2cba3122b61d6212d62595c2158c09052e59c408d96b92d7e1bbcb4196c1970a0c6454e56bd892a5af2b41d68310fe20cc62556bf88fa1bbc1c48501094a55cc413840d110e2f0418c8ae0ad73595c62996b917d55af6380964b0dd15aee06d82aead7310acb2b96b118120e2428096b52d6f2ebc18c8ac6ad6b1bbc14b9621110e209cb59d24d09595ac6b2b82f10e421c9c3808528a35f0e242348501235e5372b41d683180121ee425887a97b711b42348bdaad5f59fcb56c03902c15aae240856f233150ee23495c6979f1ca443f885910ce21d45e7840d08da50ec89d898c979f2604134913b0d7a11bc3428bcead530e2473e5671ace2582400880192d4f0ec42f3569f98ca2e7c55b8c6b2d3e2f7ab52d1952d470b1c1845565989a588443388751992300465f861f2ac95a7e30f969ead4330446298c6518d61034a1d569da70e01ec0bf9440a29f1ca4443883910ce21d4b4e96a12d465a7c8a756a3971a312c5d756a19882312c64e569dad3a2ada9c3c30f270e0c2ab4fc26922761af42379512ad3b1ca4433887518ca2e7c635969b8d0a5a6613486bcaacb2b84ab28bc122763322439c3a70bcd1f763ee8872985b15946165697931209a44eb52ffac4a057ca20807d00fe0c3497f954325995a561a2830cad271ca4665563189261c24b18569188ba108ab47c72910cd5a362df95b2ac3f046cb0f568b837e1cfc3d88200abbf16fc2f355898dea5622604d5df18115a2623e840d2d0f14041c48469094a10dc4078824ad0b09a41a956838a020e24af247418f0a1d02b40d609002259fe0ae8161014201a2b3ec54318861034665514f95562b1c625c47d229d302e00880190761302660585610aae3022605cc0b0ab6312ab3dc6cf1cf9566eaef96212b354e8e2df93a2acf32f1c2b08bd8ab37219cb3b888d2b3558863949620acef577c5f78c8f295e141caf254af98620e245f753c5a78a1c42a29c6eb0de616eca579452aceb31742868bdeace7144462e47a58f4a0cb2a5bd4b70951592e2e285c32c9559c637285c52c1159be5c9850d16f959a61639668acdb11742c8566b84d24e02ab9c5592ae5)))) (q (q (ReplayFast.packedGroup 6 0x313c55793c717211056186812f00be021c20a857d2a7d58fe2208c5298a331442ac855b181d31466288565184958ce1c68bd2abd30e3430d95ea9877319c5df8c3b063257a2111c6170d0a088a63ac4ff18e958be8ca9348a8d34fbc157847928550c361869468989704bc2498c4b2c120c3c38493f0aaa31bacaa8430d852e0c32b16c84f288958568ce8364ac1b13bc8a156078d72473aaaec7290ab658caa81c705285f1ba49cbc5c92a054daeb07801aa49b04bc185523d873612f2186c30d147148ce27b85031559466ea17888a989704bc62593cc8b0b04bcb04830f232a1612625c587270d0c369a5830c8bb7145c9b5449d89025572186ca17061a12742ed822b1896326cb0a924d0e25312e62596071459312e2818623145a550c43aca050bbb19dc52a45db942e0c3424e812f10ea0c2c18796090cee466c19b91950b0a4eb4b1f841508f21b7ca9f85db25f6185430c8623247a330a186c49d061a285c2ee8c4b0a065884375881d104628b423e8be89897277418c8994861b294424e8a170abe140c625812f2c120c3c185917b05964fc418684790d06176c30a8619247a292a625c12f061e07e4185849d270e58940bf93630aa2057423c840b019a129c412882710c2225490f962c8b0b04bc18781cf00320c2c19b93cd092616142a996652336108a43ac297025e546c1878c4b22f508ae14b915904551ee624a85c92bed127624e8a568caf12549d2422ba72e0ccc175919527da1c24b3041d38632555c2db86ed10fe216432b8455103a21449b6886710ea188c134822b0f7245e435f81d301224b9c1c79161a46611c23ddc6ed22c108ae31187bb0455581e23e85daabdf0e3cb59523d852e4fbc18786e3232a182a8d7c297061e0abc0fc80cd2479176e28182970abe46ba113d3f90e29088e376822310ce21fc2ed887510b21af410e96368447089c43a884f10c65024111963690cb2194b1b53eb84764faaaf0c09d0d6e09048e751518e1e4544a044bcf979e1c3aaaec6fd01da5572ae0c2f30555559637e9564aabb15bcaae55ab85e645eaacdc6ff2b815596076955ca8370e3ca0d555dab361502a0dc38d1799468617691a0a7db0a74b06952aa33318941c685092bd5456600a9648991b1bb49e3482f85da0aa224ec49d147117762af855718a5167e28c936a854b0a94b04449d9766167c24e8a428a7f0e34608449d8a7e12746469621105e46648ac8a0523660a5caae91b30aae1bb418c8a55107650ec6008bdf081a17729dfc70305da570289ac55709f24fb489a51598dda45642ab86ed033e289c2b784f92842168418c884715c220d4a0d51a181be0aaa8acc557183a2aac2b79158a33332345165159833e13e4ab2482f852e127464695ef105d20ee380851f234120be41d849d191a0a5c5c68bab1782578420684810ade037cad582ab106e0bb4417919915f120ee6468bae8a7f1bb424e8c8d0a7e4efc8d98c0923660a5c376962110764564555955d95c2557455b53bf893a3234b1096072ca24efc5558ae1158211b420684f92c5d4efe35896210632592c08d93bf2a3559466398ac7184e0c640cf84f9275f11b49d7453f852e14fcaf7d1b32bc32e345d78bc1173e557628295428a7f2e345d58baf178211b4240840d0ade13e429f449d893a51a62cf8a42893b19dc24e8a54a77f0c849e347258a3e1c92113c5b70d7a087c113955d2c6d0c36186830f27de03340fc8479247b4efcb1b4ad986fe111224ecc8d093a277456c9621132a155c37691598632219c3f0965095b31bb4b10883b958e067c18c91b318a6157c43387e12d09127624e811b0cee32342cf9159177632ec56c8c7f19260c6491e883b0fd259428acc49d02363234b10915915822b1c54884f90aae48f42b7819f27d9456614b86ed0cee57bc8ac964b0abe155c6298c9d2bc2067c1348beb0c4a51a2b25c86710fe1f84419964b2ca3067cb42564b993a48f46435159975e2eac2ab9159247957be3998319175e2eac5e1923d0ade120427c88372cba208c417846f23325b0457c95e105da2e7c15580cd280551a6237887c893b0a5c24e430d82ba58ec040817f061912761859609061e073c24e95ef270e05fc0af93ef2ca20044b25807b22f61c64022844328d259a60e289f0ac9712749f7871b0551127664696512c12006400a80df093958de2db86568f771eeca045469a446100a9f7d3ef2c1132360979637191a1c049e684930b0a154c211829728d13236b1f86e7191958fe09793630aa65894b364c8d825e0c3c646917b2c4a0bb49c351798e5245e4a2347bb8f76215a3dcc31904d21ee2b1bc44105da45ea220c12f052e546c9c3962502fe1544220815e90fb21f435f563184d244ecb11c7e5069d585e0768f06ac170e34af25579814a058aa21d4432af1578629280df2719573e41c8c4cab8f037c0b1559bac2e133aab9c45f28ce10a29ffc12f27fd559618c9420aa8710341c794dd2ae6209408d88612b9e0c3aa9dc38f2bc94d96b04830f002a006424e93f0a1ef0e3caf54e5b871243ec87b842f1cb54bfe12f9470a457143c27c8bd697c3142427a8be08b3f19ec2cf8297025e45ec18796092a36312c646962525fe4e1c0db963120e301fc2c84c8d8aa25514aa1953b010658fa626c7292bc1312e097833706ae510403f953b259a) (ReplayFast.packedGroup 6 0x13a498584e29847101cad68044979f16dca224bc18dea321a5d7c6f716752e460978552964f06940a99386961348dc2014ae180fa01ec1a24add9f4a3efc3288fbc958b16dc32a41d3acae074a43ac61b198120e6313862313d9208e14b80df2b81074e0e98a508457598c38741d3852e208c0e98a17145a550c111c6771409074e41181d304461a0450b822b061a06b441c8b270ab211f459d8bcf2ce21bd45818bb3164920e650b842b0dee28b42ac847d179e21d2411c1d3061a06b4111812f191a0c2c187815f0d020aa41aa95490d62285c2a984790dbe208c2b28874904746bca348683104e1b2444a958a8f6f15642b28b088f6b03b478841d3852e29440e98223142e0c3433b89dd0f6e2ebc39486ed0632208c41c85592bca20741bf838d26861bd4afc8bd5183a18e43da48398632309c411c7290dda159441147b7861a04bc41b830b05525a7416587b713291eee41096b28f6b146c20045438e5231a20e9c2230f6a150c3dd95e71072074c5628c3915ba314c64b4ac5958a550c6204ac58dda308c5628b911899074eb10830d0b2a2b8409f81d3175f2b1caa18aaa90732ebc5e0954317191eeeb1085432be2312a2a1ca170a861564516454393ba1eec66489dd0f762b944ee87bb2c421bb41868c4d0632209c41c881d193a57949a1837f0de21bd4a349159190e146c2a147bb8f762b86570962118751eee3119621061a165409f81d3158e11f4b388bcf2bd61bc437a837f153a2b0428d8715111a208441a854328d1074e18c81d304d207e4ada87ba979f188c5e74c4b956e2e7c6358c3b86322fa6376958695bf0dfca7147b5844604bc185830f055e0aa412c80cd0f6a330cb4a82cb27de11e450b8adf1992587431194b695bf04bc154830b061e0964661969505964fbc23c830d106e1edc5728aab0c462b6e2b290f68f6f1bb43db8ad98aca28123dbd469104e225462695b723591ed609782a906160c3c12c870d082a0cec1794223852e088a2c2c38f2c651506342956684470c3411185410f6a20dc56c87b715be326423e858515b52ece28d85b095b720dcb1c8c5118751ede11185410f6a2b6418688370f6d208e40e88232bdd2b6611185410f6a31b241bc57b27991ed6186851d0b6206b491c96a68a83088c56d85408b0b161464c847d0ab20c340d6952d0b6215b426a84d90a364fbc5ff811b15b115063da8c6d0b0a327c23e8559061a06b4a9685b10ada135426c851b27de046c2a08837104653741c68c068f6b5a4c3768c4b18da1ed456f8bbf19320c642ac847d103a208c5f4454388fa156408d85410a8615b420585af02aa11123dac67718da312c64f847d0f692b6e5d98ada988746347e74adb861a507c1768adb061648e4186851d0b612b6e186851d18862b6c9c385b10356054c9c482aa98871474a0f85ab03564e223dbcc9f2a86310a111c2230f6e295a661c30d010615fcaa2953e8f6f2ecc3db4c53863254ea3dbc7b714a12e4641395ee8f6f5a9c417812f145a1edc624954318391edeb53812f061a285caf395431622120408d95650ada48e42d6422384461eda56dc1272c491ede3db8c8d061a06b46448c6d193e54b42b68adb04562cf256dc55908f61bf40769565099e046c416815d104250aa3dbc7b7199520ce17982a88f6f3224636847b0cee1ed65738bc506321bb46668269045a327c2ac93c6845b0c34097830b061e07e412c84150afe0694a9f815f0816014490f87b50459088e5d9822285170bc41b0422384460a2c2ac8a168517088c399828a8577201440a428b861a0aec33b8c7319362b1c6298baf193a11ec134828b17d60e34aaa885510a2209c25480cd0f6d0a2e64e8ac7175e09a429395632cba06040d58593010a1184145907d0d0a3254220c6ff2cc90aee097844106160ce419d8414844729441868b91057606b4b2e86770e5614cc419847d2ca21bfc56d9671153a088c5fe4833861a31acb3086ff2c7d0aee5c882bb061a31a4419870326de2f045708f3b180120ce1868c690a664d9408d847d0e561bb45e08ae1063221fcaf28833071a1504b248c0095b73014af48cc295b30e348d3854085770c3433b8b91142e2b6c56c86f10e060aea9b7c47d0a66558cb2e856d03024e1c2c9811b02aa11742a0844526de20da15dc47d0b6e1cac3768bc3190e2b948ac8b3b06323134ab1965d10ce20c42b6818f0fc2133c15d93ce95b30c3433b8b9115b6285c23e853326ca049c56c915997862b946028f3b8632582a56dca1708fa1cac186867722b259c4ae786ff0e061a94b0d8a9d15b6149cab1965d0d0a060407b95d91e75586e376822317fa2ef4b2e82690632063cb0d55cf942e11f4299830d26ca046c0938ad908fa59c4ae78a9c95b3149cab1965d0e3e164c0aa861508ba2b64af555cf88fa59c439586ed044659acab196650ada2ef4ae78540ace30e3431295eaacd711f437693c71709599629391c0acc32adc1118c6497232e446468a2cacbb149c2d85651861a58fe9b28127035a0bc41b08365066a0a24a96945780fe164a646c12f06160cd419b8414972319dc5c8945706420ce419d84152c422ebc5638c8d19392e462208c9b08822e445d7963f2c9711ec639563fac7e2b1ab24c56d2ac558fe37693c7989a209c5f44b918cee1bb4b1f945706420ce419d84152c42)) (q (ReplayFast.packedGroup 6 0x67c0cc8968a5eb0f5497a572986e65a42b93c45b0d295c9605c80f8ae47097c0fa5721831203eab8fc57d0b515c7628585672cb1495e37992569eb302547ac8040ae375284b8cc74b07cd5c5e22484728e4b1c0439257158b92183ab89d32309d90dee371854f0aa60decb48571188ba1082273c6e70dc2139a55acab50a0a2b3a64bc5110a162ac255fcc97157d468614a91a0ae1f171c305570d892e13a2b85c2eb23755c2618b8866ae0f0bac98951d1813a11348e8570584fe0d8aac2c6eb0ad20c6cac2557baaf61952b81c5270e3d5c064f489eb0d0a27b288fc453089a116c88f56ff8bea17b4853551d847a5472106c20d040e0c32b7ec17b02695bee33b867f050d4abe04e92aea3cb05fc8f256f990361f12b7bc42d29f15bd622b9482ade7112c2639482ade3095c04356ef88a20dbc1e156ed81825532b75c369079e128c1c955538cce554aa21c46f28851f763ee85f6add3025402056e78fe20e52b72cf09099a4212b71c56110cd077e0ef85f8adc342442fa9084adbf11640de88a2adbb199c21155358ac254d29e0d3c10e215b6e08096d981fe3542b6bcd670bea3642b6ac2910e894e9e9d38040a7f34fe438756d38dd212c415756d18cee1092a43c25b27e2521a0a7c31b029d533601394cca73b09049ce524782e2491ab61c7012d8545de0c69176a22b023c88a56cf8172552a8abc72922ad08160b882049143093445056cd85460c22b65c6ed28414cd60b59334914717d44519460ad931bb4433427784fa09dc04356c78ab62072b62c03b231e038ab61c51d0e3d5b060198048ad7f00ec1d856bd85360aaa917d22f0e215ae630e9224a353157423e80d1094e46a48de56b784aa4f52b5ac08101061aaaadad1011b6656d46e756b381e213a2172c0f105c95ac6a349542ad4f0b2c37456a18d3a56cab4fc6df0dc2032ab4ec10b01fe347ab4ac6070dd15a260d68162ad0f06341a15679acf2157c2b28bccad0b1c1c30755518ac25542ab5c07d2ad55a0e0bd813cad030a8409e55cfab9e2f12b3ec01b02565932a82c02b2a0952be38494aeacf7054cb3bd51b02fe4e1aa4ec29527493a1e2bd93909a173a1c6a2949d1a1559d6396872916ed2db6395872d16d94f361d693ccace30e74b37c48f09790fb638283ecacd751ec364536f8dca170c2e2953ea043502c8108e2d04523e9a812d36f18ba15946184fb79f8e41741148e529f5706341854e2f8abe285a712ce25204a38ec1128fb69c4b389410e82291c5d389671282211f555996a34944eacc326dc2b289b8aca302a40db412d81aa04b40b056498dbe183a692c12d1a49513e249944e850b0214142563f849e0842b1cc035009558ce0c180f6ac4b412472082291f75478e04091e2ac3b0c641898a7a850b01fc14252e780564b9ab0dc29705553b861ab951a9cef061409e4d2d86e6006a68acd2d1d2234540828e7698cf2aac6338a9c9a5b353c696810b1dc1353e07f81011a9d582eb319224abe30de421042e185ca0b840c480f6a8af01eca2b55ef84ba07c2af5d66d0aa557a613086aeabcf3e646e795e5820a3ce2ae7cb7b06462cf2adbc13d02b954feb5d953ea0d71bacac25065852a513a3e9c7d305bd36166c2906507a641aaadac3d11b79561e24d812d2b0e562eb488552ab0f153c096801a825304a42a75239a4723ad2ab3c31506322d4aab2c70728d21ba2a5bd4b7142d55864d889cb06462772a1dc5612875437628890dcaaab41747e3821d206955261729129818a1ba288bd1171ba644a2aa2c3d707e23642aa1c70907d954fe157953b81aa006aa70c2990536006a9e6c39d2799503e3759663281d51a614f946889bb137426b86e8a98b008c0ec4ac795a22b1c2b78ac0a8d30a8400d542b8d5e1b229e7c25f03e14f1e2b093c69f4b3e94b1d53cd81be4dca9e3c4690b494dcea1e82af0532006a9b7c55f0ac230429b2d43d00352efe19183132ac12ea65df8ba8a5fb1c2424b82a10dd12ede97e850b2ce92e76a32858f0b12062ca624b83a9c20ac2280d36517062e742808bb6a6cb59bc283850317014bf66038c6d0a0232aa91cd2391e3d44ce2359132a47304046d2522b8a0a48aa8d7c03b07620a548a051a781e64dca8c6c70321ed456605e80bf0dd143de15082e09f9f06042c84fbd82fe0d0a7d2c18102b93cee44189ec9e4f030c2744c6788d2319a02ec05d02bd3c9637a8a269a4b126c2a74cc78e22326637a86f31901323612a828c98cf0e2428090fa971f0cd497e4b7d96fa14246334b7d971e13f45be4c83abce57c25d4cba917392efe2858bbe98cf13d45bf422d83a608b41868b2789de467a116c677045a2c9c629c29d269508b60e9822d17ff142c50b422d964e08b40e94bbf89fe2e3a116c4ef23722b9c2778c53061a46e4b4986ed045a319c6638bbf19320c6428484f50ab22ffc6928c82975313d45d44c53825e546c6468339082908b6277830d23725a4c14e86ed178a3334636831904d2314c27a822d1912327c2ac8d258e6a1fa4b42818f1765330e285851315253306289850b17bd325e28584ff155932361869625034a16ba629c509180d312e6298c4a98a33144629c50909ea2f9a628cbdf09fa3122625cc4709fa2f72593c1d309de0c342d88297061a2c9c1574abf956a13d455f4c3b9e4e34941ec8f249873) (q (ReplayFast.packedGroup 6 0x4ebe2b093aeae9311b42d2574788f613cc25351a588fa03442535139a286469489c4e11881a555a60dce1118355d1629085b0ae870e8c69853718a424dc2b9fc52109713a5e11282211d2d39ae3768e6aa1e71b8437286089c1b3dc40828f089aaf04047554cf38c2a0f7c879482f852a20ba451ce0d114533c66788d5719de08746794d57844208946ab555f8ac6557aa90c6e12a4135ce6ee85d71bd135966b286511ae55cee25a83b4a5471fe41e24d558ffe344a442c885254651ba678ccf11aaa08a46ba56eb892615529c6c52527195ade37082a8ad631ca42b48866ad3b005c24c95fd8aa65d1c2a64e17abfa511a5b4c6271c2d240eb4e8b690ac6240ab4ec55d0aae2412647c9610ac6323aadfd5bf0412599aadfc01b02665932aa0c5610ad22412a6cc0a300cd528e3949658a93f0c742b18866a8ef15248b94489825e56fa006c48900194f1611e81e2a783002c0f1537b8fea1fb29b6d1672ddd4c6e04896ef085e528a917c6f7245d315e2888c56a5d303d400a81f6805b00b4b7547a584920ae43d281e6a5bf1c1c174525f8b761a1430e93c4a39b05ec94c4f279e4e30e2884c03b1705405e12e81ef03920aa280ac25d28e140361bc854508513eae8ac801a9e874decaac4ec38dd2184c8e18ec29e2308241874f0580224b7a761c25d05a607ba75fc03700d90d3e18c834e9d4748a4748c29905513a360668b829d170ea425b4e85ad62006a740c4612d6d061e0c38faa8a83187c2a047bf876e14841d941d5812a08ec0df8023043a09b43df81d49cff025435c973a9ceb166c0d04e17a6da141cafe4e0ba82e145469fc03b096d34f623087709a731b14a8c4d358f461e6c0ea4d318916549a695d0850bde3fa2694c24903cd347e22c95409a37022c0204d1382d6026c3b74d118716176236cc6d909a1341e377856710cd34166829015221217d48924d059a0a40342f590169a0b17bc2f6910a9a0334040a381411c2d340670581491e85228e4518dea999f1aac97486ac983737c474281431d21255673f81431d15228e74681431d011e766f48ddf1bd611640de8369079e228a3cac7951482294c30b8a488f334f0435f47958f2a28fc30e8a3a8f2b18643118a468f2700a4114879d22291dc613086aa88cb527c08881051e210eee1dd8111020a3c121ddcd1f020e361a167c1f503e20b3c8e1414d9e0a347c1ee8f00829702cc09040d3831e034c25a85b081cb4fc410840d3831e16c4072808d2e86052c013849f0b2a0d2407f814d282e0eec2329633161e493c056879302ce06843ca877101a51e4e69e8d371a7e112c16482cd1a7234d40b58249239911960468051031e0d242ca8d2b1a4e342c225846502d6059c6918d1b06aa02acb4e87931a5210bca638763103611d435b92fb1a611e4e21e845d0a9251e2232c027011a06843c987810eb6015c215842f1a521174a3c85330a9251dc68d43bb831e16b20fdc185060a4c6a0a6c10b01cb063c0469743282e052c1a485950b62148492f80e5003e05340d087930eb6015c0289689003e053404683490b2a06843c9875b00aa07ec2328ebf077622ea0a6c16702d23404b19814d1ce907ee10d842b031e16b42d8808d069216540d087930f221e044268239199e58cc587924f1a0256fc00a80ad023e084409081fb1d4614cc76940e79d920f6476140e5811a5d0c0a59417031e16c4290925f0b5a0144b4483490b2a344c687844b07ae345c0738cff02d203940d097450bca1e64215842f08d634444aa83730cda5a42073cd131a1e112c04683492c662c3c9278d012b7e0054056816703421e4c3c887810eb6213408f80e700aa00a468240e78472086c0fd8d0681cb5d0c0a5818f0b62148492f85ad0b2a0d24046816903421e4c3c080e51a26343c1eb8d170896039cba285e50f3210ac2178d1108ba51e42998549024234023ccc7991036306c23a525f80a25a244984ed388ba51e273dc1c70c0207c2739c533026d0fce1f983dd1e61346692f826c9a131c343264c1b8d625362531c16b1da50646205854c8297063c2d885210a46052c6039743031e16c429084b50b5a05240a1813f00a234040c381910cfa19fcb9f4191ae86063c2d884b50a421454291814b028605246809633011a0d240c88e7b199e343c6898cff08960f5c68b85e50c9a1ac433b86c10d8e298c68c8d0900a609048fb4a63983603b41758a62999f0414a4b814d87b239ca0a5c18f0b6212d428a8149029605340a197431cf6333c2d885152e921bdc37a82eb16495d262d884ef2cb15cfeba48cdb826a3366007973e999f333c66d81052c663362680ce811d060f6468042fd85260bf273dd7452c6639eaba4c1870cfa19fcba583b3002e5d22ba5c187001e5d2609b857d04ee02ac5c783629a0f08446835747830e04d2587c18b01f5298e5318053161d5d160c78d0aae87063c01a85b10a42012aba0c1bf043a1eba751cea5085e3a8ab9fc01707655cf607f8de4a3df08ec8f7573b847609cab9cc435298e53e43f9c7f30ec55cde74e8e991d5e3ac475c85d70bde28eab23d6470bde3f0c2eb90c2ac8f3e842eb8ffa9eff3dfcb235735838e095c0f757338172488c07a563bac765cc60be815cac670304b19572f81f603e403d800f00915cb63a383c524cf002c933572bae562ee40cd891eae57) (ReplayFast.packedGroup 6 0x1fe41e285e9013639ec0278df302da166c426881311325dac35886b72ee14a363568df6809f1fe4b7784c1009e05a40b38dd72c663762027ce7b0892026c8f38805109a204c1b787f9078a17a4946809b089237c497a975d27921ac435b83fd009e5dc66fb976f80fa01fc356528d87fe37acbb7859523ae01346f4807b00fe0f34a8096ef0a664a32bb7c4491026475c6f493c9079a11c273dc239047608f41208de11bbe39ec6fb548d879a37a401a83cb0095217e0de823d0896027403f846108be37cc6f6885f1bb605b42cd948d109a17bc4098df52ed60f348b58de8aed7112c238916b2791217e22592f110be1ff43fc91df241207840bb81730566375c9988dd890bf0dbc42f9761878a17bc6fa52e9a5e2378c04e802300821d3c3fa91ed25d2377c11e81bd101e07846fb82b308c2117c6f98ded27c25bbc0bb81730982375c9cd8dd8a5d34bc46f1809d004601043ab881b0eaa1f0c3a787f5088e5dac2f4976d1bee118422f8df31bda5bbc26084cd1bae4ba4b1982d91bb2379c0b89760aedb378c04e82410d6e4fd4137821d1bc15dae223809d24fe37b422f8df70d6e087e10f8476aed3029499d8ce925e2008cb7655d186aa37929ccc0fd1bad4d660e482aea5ab45cc6ef823d014a53ec8b58df11bd20da46f291711bba00740de8def08960274b7991e90fee1ff46ec879b23be078415982b91bce4b541ab93991bc145ce6998df704be18040f8801122e134ce3418d331bae45cc9ac8de2a2e74c946f4845922e653ec6f894830ffa477c052804d008a377400895d104a207c431c96f7a2d23792ae8cddf049617d40de81e91bca0ae41ad8de72b9b094ca7a5359814a0114052916b1bd245cc22c80131bba4d646ef94fb009a37c41e594831bde1fdc3fc86b7013a483c40b847308ee10ac76385971be6060422e96912de2193c1018de0a6b35da42fa87fd23be5202699cdef1bee02948b5817d1a66378ca728df11bba4ae404294f526530d6c6f252b9a51e1e72699cdf708b245cc052916b1bd20da497883c30ff2205c0be93290d6e02749578df108ee3b1c2ca8597036637cc6998160a2e7130495c9172a66f0da46f452b9898e37c4a728de3265237ba42fd6ef098253ec6f884c722e518b6260862d10be45ce6eb817d2571217e26084c7099a37c46f9916f07fe169c8b993790a5118b6260808308c237cc26184cd1be2375c1ff80f7001e011a315c36925e2112c31595cd0bae378c04e86b923ee17bc6ef825f0c5a0f0c42f845f1bda5c5c9ac96f690bf029496180871bae0604ae8462d8bae00bc1b487f70fde5bdc6f687ff0eae1ff442f92f12dda33a431595cd08be378c35c93370c595bb604b8040a66f17ac6fb85ef1bbe097c3ff87570ff2112c04e933719d20294043816502fe482411f8de6a3ef47dc1e255cd9bca18ac12a835b29e918aea678df122de37a41b492f11bee065c2f5939f0d66378c3fe885f1ae618ac3868de506b62e0aa67c615014a13bca6784010099533e01a9170a843027435c8476a653065ca7d8df4a5e30f641ea83cd19d249ee6f8916f1bd115c610e826e88730b346f2421f87b2116443c927f078e087c6f68571087237ca8fbd5cd0c5921ae22e900c90bb0b1c6f2480f813a092c405c3d91a3d200e0c08df28ecb112c6f74691813a37ba347c5ed0ec9196e0c7816902ce375c317cdd902c65bb221cc44b0c5e21ac40187f910260f14957836700160da421584391bd118be0b282410d6e0274225868f0c9e18bc1e287f9102e4abc23b842b0b2a5a4469980171bb205c40b78de71bae0b6407a462f86ce0da4b48843d1bd110e612086b708963b4cb4885490c9e37640b8816f1bce375c21c8ddf0bea1a3c97881e288730b641b8d76b1bc9087e12086b7013a112c3b7927b103621b423b86910ac20dbc1b48371001602742258cd119a610e4405880f10b220f432d821f23ee0c4c9f54197a99e4e742f583d704821adc22581970c5e0f120cbc6b7048217ac1eb844b032e0f1c317c7fd108a1a4a0cbc6b7048217ac225819710d61a4a0cbc00b0d6e090404e94cf04de0c6410d85eb07ae112c6688cd3242e21740f1862f1bbe377410e8de1232a193c994886d10061dbc40992af08ee15840cb857109ee5082a67c5eb04821adc22594cf0f795d6613097592bd15daebb58ddb256e03046ec81711bce0d5c5709388aed7059c9918dd8aed317d41b4845907914b560df92d4a55b4ab427653fd8bfe4ff2bb3c67728815d96bb28db307b243eabb2c3cd07a6371a5b5c72916d53156285851118a92cd65de8b7306462cd2bb1cb3117760c8c5b84ee7952229941918a7a9db73de46a281091db539b68a18b309bff042408781111cd937ee6fd8225043a37fa6fdcdfb04423b9a55acc9715692dae395872d16d53b1ebb18ec7086637babb1c435085a37b27d1d7631f4608fc7d35763847609147d85761847e1da2bafc6130c915d76225859d07aa11dab8bc42d2e2d1d961258764aabf0c6caaf570f8d2e5c3abadc30f030a0c22bacc6e50cca53fababc6e5054e0a6414d837d007a006abaac0c702692516baa89450a122492baac4fd09ea248aba9cb1916c60c8c5cf4bab96ce2c941918baaaea30c6418d88d0ae9f041479b574d87b20f346db510f814e01326e4cdc907be443aba5c48b2bed))))) (q (q (q (ReplayFast.packedGroup 6 0x48243fc810519d20cbc3d3c3cb07fe0fec6fa926b1bd1001e6f787731bb6026c225816500f6041467487a7000e48243fc92b1078d001e3d38def0ee6376c0038de7031a37cc2cd844b0136041467486931be202546ef80830496090c11e8df71bc2378c3ec83cb07f60f1c6f487f9102e11c423b8ec70d62554a3ecc7731bb604148878ce88f4f1dcc6ed810519d21a4c6f880951bbe01ec3d340079bde1dcc6ed844b0136041467486931be202546ef807b0492001c3d3c5ef291e37d23b9cdef089602546ef862b02f606040bf8ce91bb237cc6f38097099a2222349cdef089602546ef84c7020e376c315817b02fe33a46ec8de7012e2222197c07b00990c469f88218815f376c3158ce8812b025421c97a4812b02546eb807b0c56376c3498df52f4a02bc6fb93590cd2378c35a8de51bee09043158ddb056605941638de7069a224419787bc839321746f34095815e37dc04a8ce8815f375c03d8081039207c40f785e90c020acc6f5831119d204146ed8de502f606040bf8dd9015e37cc6f3877323e10c466fa80450cd2013401a8de3079637a46b983691bde1ae422591f6839301ec008804519d20c446ed81c910050c46bca8dd68393377401181c71bc207240b28ddb02f605fc6ec83111bce0be412287a72f4637d46f783f1012e11343b447a79bc237746f1823724dd1dce3b98779241e1ffc3d381bb038e37746f0923f043608749f38de28f4f07c42f486011bd637d422b83df22d11a4e083804d07fe37c20e5c4c32dea15e442187fa812b02546f893bd022205f46ed4095812a072c6ed4095812a37d404081051bae37943498ddf059a07d43ce81ef0c06135c8e14693af0a02546fa81051bae379438e8deb012605940c48de7049a060c03c88430eda211490492170ff2062c6f9868f2e4e193c3d384c10d260f2c1fc933707891e9e9e083c88d2737cc6ec8165010614bc29685952a1215dc29e8ded08520dccb37468f8bea37aa0e5d78502fa05ec0c0817f1bae37646f98de70d26377cbd3927b111102566f297850c2a1a0c04080951bbe1a4c6eb82cd03de07d43ce81cb2b6502562f68165012a375c0be8ddb01264b543474095849605940828ddb030205fc6f98de70572079c8fc87a70f5602543ec886d1142378a349c1051bb6379434997a7812e37ba8b4c4cd078d1a4e0bf8de7049a06046f9845b02f637640b2808100f21dbc3ec886d22d21a4c2f481f527ea0acc9238de0a2d3020435891691bc61adc6f757a581024d640f757a3810601ec04086c50c024c1433986a8a99f0acc0f752d587e237ba95ec0970ed140362a293bb201949560e38de1048e37dc92a92fb1be649ee2668deaa4ab08ecbc98de28fdf062407e4669814e09440f880450e0e375c3158ddb2f3e37d4009801d006a35cc6f282c71bce37a46fa8def07c618ac6ed809b014e37ac2258369257a1fdc3fd87f90fde210cbbc83951bc210ac76386692d22109c6f985330b3613342ba5173a9de112c128809707b245cc925cd33004637728b9c74f0ea61fd41e285e927ea07c40fa8de1002a072416c82dd0dd2379cbbc816502f205c46f98dd90a8e5b3409e4d3387b25bb23cec1ef002a03e21b5c44906d61042316c62b1bb6026c1e583ff07fa37c46f4879d0c5a5d7435b8de31a66041c6eb4d338872486a316c02f06d2026c225881710361fe4b799483078a375c26084c30bd237cc9fa818b1bc206fc123873f0ede02b4bcf80fc8c5718b46fa8def1bba18ac6f5462d9bd634cc6fb862d1bc6492c6f2462da9f637c43b280a522d637a48b98ddf1a6637dc73d862d29064b543fe8dd723be495415997a28c5718aca67927aaf4752ec6ee57a18bd237bc1288de304be37dc11c809d089e1adca08400782ea0ae49048775242e001c0f450998d6e4262bcfc16902d65e5e6eb87c585b2379a137cdeb0c0237d4044807f00f601f4bcb8ce9014a4ad46f78ddb1bc6112c35c823b043a473c137816d0f8a37cc40d958d2eba37c2bcbcdeb0c0237d4044802307be01043a787552f2e1f0c6f1823b043a09bcbcec6b91bdd5e5e6f79797089637aabcbc0a91bb637bc044807b004617a46f58e6309825e5c12282471bce37dc30286072f325e6e0828dd6af330b6407e9129818644a2bcbc105109a375c0b3816b1bb2379c16c939aaf2b04146745793814e5e4667480a92f1f04146ed578d820a5e2e07a8dd6af1313042669398a66305dc0b9816d1bae37649988ddaaf0f097400a80c72f0e1ba4aa1870503ed5e1e00a825d0c0a21740fb51378fea217489b8deb0bd218041e383df1be91636226858caf0b113c6f75783831a199c2a98592af03193c10c577f8bd217bc35686c51be95df61ec8deeaef705ac11f884caef3091490457779bca0b346ef576b9bca4e7e1668dd6a57b0f149cf85e90bde37dc6ef92bd279d013ea46804eab1b05940b481671bae376426d80c101ed013e04d818f06de1124bb58de31cf6013c4038817241205ac0b6816902ce379c6f98dd71bb20304ac6975d2eeb493c6f8558d88921ac435b8df725f64e8432784130a66058cac6577388c21aaabb5d76b1be64c949e48de9014e026c22494e5008a37c400792f5102e1fe4b7796f30982375cbb8c18b01ed5dae99293c9013611242cd8471102e1fe4b7784c329ca37c2027c44906de) (ReplayFast.packedGroup 6 0x37bc150956505c633a489e871d24fe14b46f683f90bf50cb69588dd70bd2379c9ac8df50c0237dc2fe81251bd611640b7826f0eda211496e8de1023e0bd434a922c823f37ac9588dd702de02b41378775098e37c42668df30eda1f5c8f38781266a0cb408f8ddb069204fc96852dd9bd64ac46eb816f015a09bc3ba84c71be213346f9876d0fae479c3c0930105f24b7409f933506924b446ed41259bd637dc22c92b11bae05bc13780ad002e005400382b326b6378c34881ef2e6a479c3b780851bc21e043ff82f9024a14cc9dd84291bda0dbca3783c9254237ca9accdeb0eca4ac408d86152782097c8b986051bae05bc6f5826f015a005c0078015000e01e48be935923e251b46f984c108c2164c24d956503dd4f06b4f90f30c121b8c06551b7add2000c0f047778eee46da9c9c087256a5e429adc25126b30054a6753398eea4cde15981f2a6531a442fa9311a9b6377234ac64f0d294b569788d1f19d14ac606182ae8ccb111c056801508c2117c6f58df31bda14f4a37836f0cc94a562a78428a50f1d946f55173812a37ba0f4c1e9037a37723bcc30b0431199620982f52f0109be11c80150cca07bc8b98df71bd609bc3328077015a001c15982a1250e17a430086050d4222146fa9543018a126c6eb85931be647c43bc87ff22d20f5c6f752878cca08e48bfc01503e145ce3328239002a07bc1268de710ba1992137c6650472005413781ee8d5f51bc6f6426f8cca09bc6fb824d039103be8bf80ee84df199411c80ad002a09bc230845f1bde37ac6f98ded0d5e07dc159927b22e6375c26691f122ff45fcb775173802a199411c86af03ee030406282dd05b2379ca439172a4f70f64a468ce88d5f09bc6f5845f1bda0dbc2308df31bde199403b80ad002e003c2f486011bea0f5c1e287f70f021abc17a964528de22140648dd88d5f09bc2f4845f1bda11846f98deb0cca08e40568015000e08646f082451bce0d1c94a82b32672375a137c6650472005400380870d5e08646f081f104de3772357c2390cca005c00780152c8a1abc8f2c1f1110b1814b4a46af802e0bd411c80ad000e031424d80c9092e375c2148dd91bda1abc2f48deb110a164c6f94665847200540038ddf049608f41218df71bc637848f28665042609e435546659bbe090c6f082491bce49ec1828017001e59148f2824b1bee00540038665250e37cc94684972aea1384065528daf06126c2c952879bbe090c6f0824b1bee199c6f6864f0492379c93d83051bb20bd403b80ad0a7a51bc3c3880908260dbc6f5527b9bbe08f46f18007047247941248de7010e090c6f08015232e09f49ad51e59bbe090c6f0823d1bc609246f3824b1bee08e400a800724f60d1c8f2834304320a846ed83550cca552416d973d1bad49ee1258df708be37b46f5836f08c237cc6f782431bc208f46f182491bce01dc05682f5060a376429e946f0f061e1c3fc88092a0237a46ee81bd0e7e008c6749325291a5d82937c2390ada001ca7b82c923ba376407d80ad098237ac1ec926f1bda5bbc3fb8781262251ba937d1dd002e001c16480fb29ee08e49378de306aa1a9a937c241047637dca7e8de0a4d7001c07b51f781ee375a2c6c16d0b19473e14f96012c1d45ce1228de09a27113c12692088397166c0b68deb0896344c2f581ca9a27166c0b68deb06d2112c1e583c50ff2205c44c86b3039737d41ff81cb1be117ee6f48deb06d2112c1e58095000e11742fd8df7239e376c68980a7256a4a3c94d82531bbe37846f385f502d64a8cbbc4d1388ba17ec6fb91cf1bb637ac6f483cb000e33a420284031a2617a42fa8ddf04a24a3ca77803d27ea548c0f8801500325e4c80694f11bad344e1b4844b078a04143ff8de51bae136c8b98b0f1bbe0b241258d131bcd473e003862b0152100c2d39329036d17ee22e8deb1bd20f2c0038255256a101420186c50bf65bdc6ed45fb8d8a001c22e8255256a33a48e781051bae136c9278b0f001e005c06285fb2ac9473e012844b012a54649758de11bce05ac12287689d8f095495a4693812a18ac6ed85e90bde37d41ff871d23ae192c6f486b10d260f342c68df29ae70984450c00729a91f663ec817902da379c6ed95d12b991f661ec809508b2091c426874f0fb121b6177845d108737b493f87ff0eae492a401c0950fb34a1c6ee42ef8bd21f646ef82512a460a34144867d0c8a0bbc6f247d98bd217d49c98df68d2718ac6ed804f1bda117400386931bc6029c94786c51bbe17d46fb46938c56376cac68ddd1cf61ac42f4862b1bb6013c6f6844b012a1a4c1978de10fb237dc2fa93f51bbd1f66333947a8d2711742258095000e021c3498ddf0bea37dc97d825b1bce37841a691ee8d27001cb78825f1bc237dc10e95e0865f08748e740af800e08e412092b51bc5025604b809b015d001e6f580951bbe001c6eb81891bce09246f7817d1bb6026c1978ce907b2112ca4585f51bee37bc0038dd702fa376c04d8165012a377c0c48de70492062c6f9832f19d20f642c686b1010602042f486ac865f1a4c1974773879a4bca349cdef0896001c6eb8165012a377c0be8ddb013606246f3824924121fe40c58df3010602041e5858d0d621e9c6f884c3078e4f942f4928c800f37bc22580951bbe05943498df10ee6376c04d8007099a37cc0c68de70492)) (q (ReplayFast.packedGroup 6 0x18b66f5862d1bd219a601a92e48ca718ac6ed80c70b361674bba8df28c5b0da41e6844b1cf60254063800701ee13043a383c28997112c1e6925c8993112c02691d7009601f46f48011079a0da4938432f8c56376c225845f08c237b46f9804f291a166ca108df485ef37ac03f8ddf1bba0bdc6fb880f032e33a46fa862d00990bde11e826308c237cc93d8095088e0214003885f19d2008c974876902da376a0e3cdf708be37b42308df324f60dbc0dd8095088e031c0038cd119a6076c0e38ddd1bc208ec10e8669065e1db490493eb0d721ecc3fc820307860f1432997890996132426687d11bae0bdc3e24669a66219960bb81792f2d09be003928f03d3548c0f3c0a91bb604966f282cd2f35047e0118089008103f606380070982131c6eb82d901f9032e26084cd23ed03260b693e0818f37ac3b28def018e047c6ed40c79bd6031c6ef92f1019637dc0928df31d02378c3158ce92a3a17bc6fa85e92562375c13780c922e64b5c0ba8de703931b04975411fa2e6031c6ef8deb2562375c137800f02d204149048ce9020e1fe433240cb9bde37ac0638ddf0bea45cc06492b11bae09bc08f81691bb618ac96a40c9a2e637ac9588dd7098e37c426080c71bbe04946f980c902d205d46ed8de70c56169c3578ce91bee032c6f7880f1bc64f541ac947e819702149f440c9a562375c07681e71bce37ac9588dd7098e37c426080c71bbe04946f9826f0192032c6fb84610d5e4bec0e48def1bb65dfcb9e86930155079e9588dd7018e377c13782b92412485ca858ddc839309bc9049217018e07a46ef40cb818e377c6f5826f0bea482490b81e88193031c6ef826f2412485c0648df704b647546f040c99bd609bc2fa81e6818f031c06492b11bae09746f381752f4103260928df3018e095c6f0825f1bee09bc1288de30d224ac46eb825d1bce05d43b78809019202140568015000e4a8499c40c9819637646f585330a9249cc6f640c7824a37cc0658dd90192031c9588dd704de02b400a800722e61a540e48df7110a11840fb808705661dd40b481751bb6379cbc394570b2204cc0d7834283931a546f78deb2562375c05680150cd233a41ec917f0bd20f1c3fd917d03de0acca3181c88d2b37bc0928df3019637646f592b11bae09bc00a84c1098e37c407587771bee19a467481051bb6169c34a8ded24b622723bbc0cb1bb20324063801523c919a60658dd9019237ac9588017001e00540f781f12aca17f46fa8669032e378a357c46127d11a5622e9476824b37ac05692b11bae04940bb84cd04de1a52092c1251bbe0acc9588dd702ee00540f997a103dd04969588dd70d5e0ae40928de68d5f37ac9588dd702ee133413780ad0d2b45cc3ba4125824a378c6f586951bee17d43578007056653546f246af9bd64ac46eb80ad049e094c6f08de705721ddc8f84695824a378c9588dd702ee37ac26680cb1bb209bc056800704aa45cc3ba869505660ae46ed8de706b202a419e812b03611a560928de322e64ac46eb81771bd6133413780ad0eea5cf415982b91ae6379a092d2b11bae05dc6f5826f001e1a440928ce90c56376c3b781070ffe19966f887a700950b8e3339278824b1a449588dd702ee37ac266826f023e17bc6fa92b11bae09bc0bb8de51bd613340568775020a4ef415982b91bb6379c1ab92e2823f1d1c93383c8819737ac3b280cb1bbe4ac46eb816f024a378c348811f0bd24c42092c1251bee4ac46eb800704aa45cc9c981251bee4ac46eb816f1bd609bc223845f08c21dbc6f68df31bde1ffc171411f824a37dc9588dd702de37ac1378de30d221a543b787ff023e117c2308ded1be637bc171c36f099a49ec1e1411f9bc64ac46eb80cb1bbe047c15c8de705660b8c08d8017001e001c33292b11bae001c08d969f024a37dc6f182e3023e0acc0658ddf0572379c3eb8df3010e1a440b7826f0d2a479c3c080ad000e51ec1a3866705ea1aba3ebc087002e003c00a947b2eb20d1cb229575251a0c3a34ad2b11bae032c6ef811f0572379c1598de305c604946fb811b1bd6005c0078007088e11440438ded28f6199c332c3472c8a53fa08fcdeb0eca378c08f8de70d2204946fb92b11bae05bc6f5826f015a1dd42668df3092f4bec975832d8cda51ea08fc2e30d2204946fb80cb1bbe4ac46eb816f1bd609bc00a8007250e479c44492dd023e1e0440284c1099a378417a8df30cca0864043864f0cce37b41b784130a66515a171c691024a37dc0658ddf2562375c6f5826104b6379c6f082b90eca4b72092c0cb1bbe4ac46eb816f1bd6116419681250196377c9588dd704a6379c15c917305c504968b98deb08b2032c6ef92b11bae05bc092832da652378a092d2b11bae032c6ef82e31bca0ae46f3812511410b8e6f584592562375c0b7826f0eda477c0658ddf0bea07a2092cdeb08b2032c6ef85f52562375c0b7826f056645cc8fc40cb802a0494065869129da378a065c11b024a032c00a82e304ae09741288de11bce378c99b92dc85c704948bf40cb9bd64ac400a8007088e116422b8df71be6097c0fb80870542032c24d849728ad049600a812504ba21740f74125a2e617a46f393591bea17f430081251bd637dc22c92b102365a7c6eb816f04de02b400b800f002a1dbc3ba87ff098213342638df31be20cb46f1922929ca) (q (ReplayFast.packedGroup 6 0xacc063800701d25e2a04acdef012a065c6ef804f19d2001c40782f71bee02bca9b8de0800748243b492d7242e000c07681e0815f065c6ef804f19d2025411e844b0d220f64a4585ef1bea17a44078df705ee02bc6f382610196071c9868dd6838f05dc0e48df28197065c6ef81c10896013c67483d9012a08f434880c7000e482496b92170982078407691f6815f065c6ef81c10896013c67483d9012a08f434880c7000e032c90492d7242e130405781e08197112c0278ce907b202540cb8ddf047a031c00381751bae032c0f087ab23da1d3cb74800501ee130494f40cb82ea032a0cbc0950d22013c67481970472097c12b825d1bee37846f38def1bd60f646ee8023043a06fc020874f0eaa48643e182030402072c13683250d0e21320cbcdef012a013c6748007043e37d41f8808705a637ac0cb8df7038e118422f81f71be637b415986652ed6133407796ef00021ffc3ab8d3285a737d46f585e9088e013c67483f1012a1ae43488007032e37dc230845f0d4237cc6f6927f0ffa1fe43e18817284222642ca8ddb036e0d2473f82751bc2086c8ca421f812a37ac16985e90c0237dc10f804f249633a210fc6b70896013c67483d90d221d3c3ab87f51036087a169cdeb012a098c0278ce9000e37740118d330eaa1f0cbb681f1038e021a0e5c23b0ae1025604a8de281970acc1b88dd6812b02546f740af85660ae49cc4095815e001c9478ddf1bd602546fb8255010d0256125804f19d2025440540af819637ac0278ce91bde02bc22f8842815f111c6f5804f19d2032c6f7809507b21ce499e8df728c2377c0578ded08ba37cc3ec947d1bc102be6f5804f19d237bc0578df50816118c363886c819702bc6fa80cb03ae37dc0e5868f1bbd075e3628c8c8197072c6ef80af1bea032c36281d68197072c6ef80af1bea032c98281d78d1e37da065cdeb03ae0f2c05781cb1bbe37bc04a821b0bd237d40278ce9018e001c2fa844b05de37dc6f982d31bc234e46f68ddd004601043a787f501965bba169cdf3012a090c0e095d11bce05e4352876d0c9e47fa0ebc0af0396377c6f7821b0bd237d40278ce90c8e174c6f583d91bba06f401196ed03ae1e7c3aa426fa55629420e5cdef0bd202bc6fa93f51bc2072c6fb8deb009e33a43ec8df30d8e0bba0e5c6c5260a19cc35240af809e33a40638007015e17a40e58ddf04de45cc6ee80231bd617ac1ef8df70082117c230874f1bda37cc3fa96ef1bca13349cf9788839702bc2f78dea815f02bc30a81cb0c1a001c169928e8397013c67481cb1bbe09bc169cddd22e637ac0278ce907be008c22380c7000e4cfc0208ded0e9e11743fa8df3078e45a4bb59788839702bc6fb804f19d2092c8b98deb08b20f7ca4540af809e33a400382551bde021c22f8ded1bd649fc3ff875707e2200a027c1cb0bd20b4c027862d1bc5013e6f782d3039617a46f580af1bee013c6fa800708960f5c35c865b04be021c22f832f1bda205c1b792a285a7072c0578df70c5e377c3038605009e37d40538de31bde1ae46f583d7089617a43158ddb000e0b4c6eb86532842205c40c87f90f860f1c44884c12f32379a169c62f1bbe013c6fa80a71bc637bc35c8deb07ae112c04481cb0bd218ac6ed80c702d20b4ca1088171032204c3fc87c3078a132c1e3889106de37a46f3884d1bda00d492a8d2c85a7072c0578df70c5e377c3028def014e378c044807f1bd6013c6fa862b1bb6001c2ca859b1be61a4c11d823f1bc2379cb9a946505a6513c2c8469382d2112c42686b90f7a067c139462f9bd6013c6fa8def07ae112c0538de30112072c2f4862b1bb608f434984c8839737ac0278df50c56376c0e58ddf0bde18bc04480a71bc637bc264823d08960f5c349c6531e8a5cb2317cdeb009e37d40e58ddf0bde02bc6fb862b1bb6001c317865b1bc609543a38def010e37b422583d708c20dbc6f983c522ca226232dcddf000e196c04382f71bdd196e0278df51bd617bc0578df70c56376c12d82611bc2379c9029187112118be6f5804f1bea072c6ef85ef0c5a5e746f1462d9bd602bc6fb804f1bea18ac6ed800704aa1d1c6f780871bda025422583d708c20dbc6f983c50b361fe440b8471279217ee01a8044839702bc6fb862b1bb65c8c9fa93cf2f3e37840088ddd008a37ac0278df50112029c6f18def047608742259606815f013c6fa80af0bd637aa057cdef1bd6013c6fa81971bc6443c0578df11bd6013c6fa81971bc60f5c35980950c56376c1fd8de90996072c3fc8df3102e17ec31640af9bd6013c6fa83d70d66025422c862b1bb65d7440b881b0ff20f141e3836f0986131c6f68df31bae18bc22e80af0edd18b6b8b8dec899308f422583d70bde508440b87f9242e4bb2027cdeb009e378c73d8def012a18ac6ed862d1bae05a422581071be20ffcb9e96391bd248243fc84c909961a4c6ef404f8cb6013c6fb465b9bde18ac6ed80070e8e1dda027d10f264a37a46f7862b1bb637ac0e5804f1be617ec6f6462d9bde18ac6ed862d02da37cc6f5804f0cb637b2316c695000e18b46f19325014e1e9c3a387651bee37cc26d845d1be24ae46ee47a78c56376c3bbcded009e37aa3b2c62d1bc6001c3a38df70c5a378c9928de9014e18ac6ed81cb00991d1e22f8ec68d2b031c935462f9bb605b40b3862f1be5) (ReplayFast.packedGroup 6 0x4e5a8b9c25d03e93d0e2b0838f0a063d0a89bc511232246fa69cc6eb103a489442886cd288921262868d39108e2124427888f2b2a511289ad56f0e2944362b09748a0970c8c7635027a8961b7c9a3468f81da1a3a7dcc5d30c893eb6912870f0da651527a2c63b284d3bd6292938a8873060421c4ee58b7e5244304825f2ee53b6e14888809d8f0a4c8d54ead8dde4d72745c52301ee02e406284b89cff466c3874e7ba7861c4271ec64d038938c6066868e9c4f1594af146538dde194a271c7050916138a70ac0d127f1383618e881c8f6b13fc3da4e01863620726fec56701a254ccba34dfb8b6a186c2fb437186e244326fbd02d1c96088482a4df5998a33343428cca9be738346c64d35837a08a40148d349be31f4c07a41298b0e04a2622c50b18912f869158be117b213f46224def80765cea668ccd11bf637f26f6c48d282e14542bd95290b5d37ae27480b9187137a6b9a81f504ba0c226f3c20f03a1379609796089bc7094c144807b272937867ad8eef020a359a6efd73526920c3c12e8185068937762f286469bb70bc443dc2a90dc21c8a35ec6bd10f616826ecc72d052622026ebc2f1285136f622584728fe700ac1c987f300ad36be0c585909afb301c5f784f717cd35ce8ce83628687136cb194333a5f609840c6815f02c602ec2308333068e04bc181859328ca125c3828d730dd213542d84333a5f6057c1a1816301760ccca3984970e0e35cc14a86e89a731584b0248ab88f61bd49fc434388c20d0c975866d2bd10d0e97d88ab08c20634130815f068604bc2c9870902c604ac14e8d731a721ba26b9d397265600cc36180aa9a7309840c6815f11560d0c097812b060a058c2308593053a195c69c80db003534e60f5948899d307ac0e84b0f89b62c3a66bc6012e4523ee47d88cf0626233247dc319062a23ea66ac31d06362a12669c31d062e29e25fccdb1085e36ba506cbf9141a27ea668c0511bf63b941148ef49973007c014802b1ab132c6008801501c5323603e930298b70064605867b076928365068bf90712279a62bc0db01aa4e5a623c03b25dd2fe6a868a0c97e71104a264bf1814201aa571c72d2e112b3e1918b848e8306fc3a093009553114c9db48a19a66112c954489d82be00dc0ae489183fa596a444c81d0da6176243ac0bf2b3121ce2c085ae90db4afcaf4830890bf0a5442ed49d26d5211618b878d2379210e05d8136903302ec0bd813690170284033c03700cd200e2b78a388ffb1ff430b861f13cd1ff64f4862514751fee30d8a3e800f001c65887fb0c4e188465747fb996232e42e98cb110e91f6628192248faf35f482783e520951f46015808d02864ecc09047c58cf25d9a3dec72d062e59623d9d3530bcd1e9e23686ba8eef036c9bb469b8646066491746998d361a623b2d4e1055d1ce670a85e68d5f0e3c2ec43ab875612f234ac5bf0c6a21ca349c19928b91a4636786cb0ace4d72347c71502261dec44a46878a36101a332d6230d79194e2b386528cb709a41a7465381a24d72317cae3159e11b455445df98b6177c2858511188918b62858c568c5711749e946078ade44d203bc0771c7a389c10e8e308bbf316c63c8c5b0a0a311a2bccf0f1d5a04046ca45718ade321a232c29d2d0110e68c08590878b09fc1af4371aeca0f946de432f99aa335cabf432588ca3b6a17bc48b1d150bbe14e821e85a713cc12bc47b071e1594252421fa6c62e440c3966c83ef189c2ef41e986325b220f3c00f01aa59fa0e4c0e126ed049607082ae823f19c433f830c81fb11340bc884c818f09849eb40af9da2050c7004095889a0244217853d02421e1c3c288090ebe103c002805680ef01dc81382251f7101de11482211f59013e04d930e800f2fc45fc8bf31805000e08f8dd7009e33a4bc78003012a02a46f1823f1bce08ec6f082411bee08f46ef8077023e375c0278ce91bd604943a79137098203f42668df10d5e37ca001d287015e377c001811f1bae025403e804f19d2001c0828de51bb60b1ca6540af9bba06f4063874f23da078404a8089015e2132063cddd009e33a4011811f1bae02540828ddb267634cc6f540038006047c6eb8de702ea013c6748095011221343a780c7000e5e346ed812583923772001cde7000604946ef41c983920252092c11f1bae05d40278095011221343a78125015637740e4d7691bd5049604a804f03ce33a2001c11f1bae379c0ba80950112013c67481051bb64cec6f583d90005047e04a8089009e33a40638007039202a46ed811f250e5e340928de51bbe0b246f3816b049221320e5c59b0af1047e04a81c90d2a013c67481cb1bbe07a4382811f1be2135c8e1922903965dda08fc095009e33a43a78def07de047a0e5c095039202a46ed8def0d2a13040278ce9022237c426d8deb1be6112c0b681cb049237949378de6839337ac34a84c103ee1d3c3fa821f1bc607246ef823d009e02548f680c71bde02ac22583c30016078415992b6843f013cbbe8ce883ef031c00380f5009e33a46f181c91bbe1a542608095056607dc6f984db1be20f7408fc11f1bb907de11e804f19d2025422b81cb02da376c99d92f11a6646dc002929f0f55072e04a8089009e33a46f783d925ad07260638007087203d20e3c5e9078d025604a8dea832f00941f28768819700941f296ec815f)))) (q (q (ReplayFast.packedGroup 6 0x55f60c484ecaaeb4c8cb1d555b81be556aab7c6e30c2554a60409528830b0614b27555b8dce5702aacccb1055d554e4219376aa9306bc2d85543835e021aa9ec6f5244d01ae051806aa68719e433681d294fb1bd42799342921f5d44487831d14f954ee33f8671045954de18a9658aa67159c2b28920aa53020ca2d541d9cfa1b3cb2c4f438aca0e3c7a186cd0d9e50742ec4e279c4e5562a88c50b2a21469637b96588f9f142c32942fd823a46943e782fcaa3b0a4415455158dee1f625edc6f7244d27a630c89e8877310341dc4bd997b62f62a88ce272b05543e3799226a5ff0c4c97f550d8546083c184550b80da00dc9bb550789fe2f9a9dec12f26ee4d8c06d93bca9fb185c3f2458597ba16145fa54f7a5b21ba2a78c26912fd53be3bb94ee84af1abcac782568fcb53243f29698a9df54f49b182090935539eb418162a2b71cac8ad54d582f6054c0d8523f873612da918c029044a06fc02a9231247d533e1ac94f4a997036ca9d54a78152556aa46c0b901ed44a689480f6a2ab171c339866b22aa56a25fccbf919e9522e18b8652a0130f4c80445418b761502a43c369072551f61b496de8d1f13fc34754778d961b549fc546f88f63ab2851d0a31fe617d485d546d88f6376276cc0df1db24d2aa31c66d061951860669376a8bb3b6415754558a16034496a545381c60abaa22c3171a0d510e27a94a09db31b9c25c4d439a863b640848f68a327464c29186df0971509e05994269cf7187473d54278a66048229ccd1d0206340a006c539001939ee37986851cf5508e39596c6a82313cc9f3c72928a54f0e27997190ace4f0a9f2c5b527ed4f861898f6ea7af0a5c92653d381be508c25e46bb8d0a1aea9e4c55d15c54f0e27994a0a78316d430b85d8a77b1b9c24d93bb841e0c3a9dbc03b2d594bfe376957c860f1ba418380e4a43327bc520861b1491184690c8dcb0c224442879c6e50dc21b9c30792ff21e54ece12c9266a73f02141a353998cf220e290cd515243237029c9c63f0a4a1c7a9bdc71f0dba179a32ac6850caa1aea9b0c6df0a4a4d829b5c56701a25d1a919d233157613cc558535d885e4a0a1dcd44707722b129adcf7b1e2a04146cd4e1b9c36051c0a18e8e9c37000c0a08e1a811f023c723809d1c65023e0478091209d20e69ad88392a2228fa9adca532a1e27ba88ec44f08b6115488e43b1876a19ec1d85359886a00ac1e6836909964dec1ca4fb59f6a132a232c54908c94d1e2a2845d2be111962328309027903262cd80c888b311641e3533f8ca20daa99dc70909d252ac3738e84a673485422252478dea2cf2783c70d0bbd3b8e29084be9d0b52bc74247d59dc63c8c1a68f06824705c492382f90faa1e04091533789863c3299ac6e90937126c24c801aa663140c509532b86f25272994c8fb10cd4c9691b82aaa623294c4c9826913b54c3e22786b708ed497e05c922301ed3d767ce8f910bea3d7292bc5b1030216a279fc51d0b512c2658485b09daf159427991f690231bcc34288111d9e495c73d88932e820d0404e86ba9d9f1bcc92f4ecd9d9a059c0b78ed69d9b3cfc7674a6394c605bc0b481751e81298e531816702e23b72531ca631d99355e6ab8d8ca44f1bac913530d88be5b72905c7731f6b4d0498e4fa9804649da064c449013603249054303830a0c0cbaa4f679ece2432711cfa91c4608847da53038ade2f9a32ac42d0ca93eae0198faaa603283484d49238ad2159449152f1806a0eda977c0070c8642e24a5c94b0ace15944a045518b9a107c335441d883a1542976c31d14d94ba6246849b01c5426622790989d2f3a5c0014c6d98da141465552e5a8d25a9a2a8c57d0aa14b8e0c4817d06c2478a96ec23b24114b5e4d289af253b140c4cf478d99da4a74b77414f829e158c3c652d58aca0e3cadc86aea5a3130c2628f1aa57f186c2da8d10a2f31bb48bc52b98c4a510a958c46d0d7d4abe0cd872d0dd6211269cc6271a714aae4b485031299343668681091ce133fe0838cfe9ecf3d9c48f52a3885e4a8a954c48b096d4a8e22492baa543158cadd529f864645327cac72d20d53dbe19182fc9ecf0c8c47c4e939d265b6c77146b59ede3d9c35a8f949edf1ae43598f6ea52f422482486b721214a36635855f19514a1e16284e8a4f73aac7b880ff1e11091612482451fc149e694b823685830b0419f52739d0e15ecb7e85aca4e3136c9979390a4df02941b8526b9d0e15ecacf52678dc21b9c18847ef81861fba92ec6e50dc21b9c9f8922d24f2182a92dd5072dfa16ba59ec6f716491bf637e8b3ca4ab1bd463951a58ab246923fdc61f0ff5492e31c96a0a2d3115c8b4522b81365d7290cc3d72e99105e20b969ca40b113c95751bd802a46f28ffc6e32c9108b62e9822c83a7174c0e94ced88a233b21b5c42d06d51dce22587729a37007c68d51f98e0a5c52405c159101520660a988189c17122c70551d38306474a8fbc6f32d7147c637795888db71bbc36d51ed879a539a8f2c2a12a912e762308b9ca3bf0c64b1851d58dea57228dec00f2b0d353e0818d4e9897330462551b7853e583a8cdc6272b4d46462cb9088a30f028494b50f180720dcc21f83b2a1df05e4a08437186e25d941ee83d5079e36c21b8c37121de0fa41f08dbaa1df43bc1f78dac86e30dc4878517fa94e42828bec0dd01ae) (q (ReplayFast.packedGroup 6 0xb4cba585892e8a4b3c042869d2bd9138e994812d0b0e151c070861509c6011420244e38e0e04b414a858701c203649cb932909c6151c06f80cd2a62185497096030dd212c4204803f2d3e3c948d688952e561dec08c45478e0e0a5407080d9272e12cc37444e3852a04b438384e30a8e161c25886e88b230c6c4804547825a17242e5967f0b0d138e994812d09c6151c14a87070c2a161c07086e9096644f420481eb24be0ba22c3c70d1705151e09685cb2dbd0b4e24686e8850b0474aae4279a27a55920f3c31b2d6104b6b4a8615025a1a743648285031719e4b4a412d83ce062c994870d0c2a04b4295859100f6308a096c29526520b4c0f3812d0e0e185430481eb110a3a1426a95ac825b0b4c94786152d2a4ca416986050d92079c2e381ed0316161c3b585c72cea1c3430a86050d92098c2a384ef0dd64ad494982790b1e10141bf9109272e04b415780cd13ba5cacb63835324861f84367882109522adc4a6949f18b9161e0c3830904f24652169c1e703160b4c98b82950e0e36bc17442d38c2a5a54383970f26521834b4295210d3e2e742c385cb010e227496f968705a64e5c09986792c110b4e30a82d2913b185407884db0f8b56b49cb41e783161c340f3852b2d2a4ca43838615052a1f140f58547113a1004ad69335110a45048ba8b82913b1c1c30a86088f8b5a540c5870d03ce4ca429587c50c2a5a123e2c6150b92101c200867725e11dae33c91e28a8f181420383a1ab5a0cee8c586c885af0ce416b42d9853a04c419d830a85af0cec04341e7ad2a4ca438386150a8e1854994876b2d2a1c1c16b82d90c0a07ac0c581e70d2e2274742944f2ae60e843e2849508f213bc92596750dd6387444691ad13ba285c34888c8a497593c15743a1874211148d3d215080938764108c0910ce0abc06694cb094e244a4a3d5671329227616b84ed059a0aa216cc7070c2a0b64ad942d78dce0b5c27647c58c2a56b4742476bad2a4ca4ab8870d0c2a1834b42869f0dc64e5c8d380870086442420241e78e0e18540f38547a4965a8416cd6b9059a4c4a0f3c29d2ae2195c16c81eb0036079c3028885289e0aa430a82c72dba546c8a4807b26ee47ec01d840483cf1c1c30a95b303ce0b34b5c42d9aae2185430696850d3e1b8c9cb91a7010e0b4e021840500764dda0f3c7070c2a56cc37185c72d72469c16c86c904f24fb20c5d3290e0e5a5430a933b03ce1a7434f829524a2062c0f586051c3a13bc2d38547110a51cc3b587c50afe4cd40438043080a0e8416947c5ad2a1c1c994933b03ce0a54928818b03d6181434e869f1c3a169c34b8547110a51cc3b5867909de19dc4a389dc8ed71f1444e933528ad151e34b869d030e19e42a388848317494414a969503ce1a7c994933b0e0e4b24b4382e903161dac07b52c9a4a25a540f39329267619dc96484ef05a64d0c52152c98d3a1a7c70e5251ad2a4ca499d81e70b5213bc34e869f28b619dc1694e1da676185433b8407080256b497892c906e601141ba807b2b625b6a4a3d675128e0f9c51341e7ad2a4ca499d86150d9219b433c87070cee478c14281e70b5a4944b1781ed256a4a4c2c98e1d0dc6182270ec1eb052a1c1c30a949d0dd2101470e837b259204d2b17d62f251f0b1c98952518c2a18326fec2950592494407b42d3944e37f41f3888d142e281441082d283cf0a549ec80a9251e06c4174963303ce03da2a3c5930a8e582299dc6150a36101c20095ad0cee4bc4964801923f2125499d82d72a055b7e37185c92cfe12e2b6ec7772cf958be33c962eacff0384b3f55ed80fe57b2b6dc593010e16c40d595fcad8f0c6c47d532993e2189c5214e1da996058a348c31b0d21251e375888d111e38744f98a1112265ac4a1189469c3b38745e59328ad731b8c2764d3f9a7e12e22c3c5830b0e2e72b56c51317cd311627f8c44ad4f4d3c2d84dfd98c637f44b656a18d3a1832b4fc4ff0a2231ea348c0d10d215526aa48086ad3b02ec09d569594865a0e3118a54abc71cb4af14c778a2213fc63b568181e24ceaa1fc57b287d59fe06c801aacdf11ec329566d853a0c2cb1982e8ac9f0a5430a80db18ae21d4b24c1eb2d0958ee24d885eabef1ca465b5533a3ca0b825e5c31b1a0d21d643a95f6978f1254a8149278176038a490cbcb1242249a491d53312462f1a5eccbd9178d24b65e88569125958c6288819b2219588e03083b29c2b142c70a560f825e0a5c9eb94ef031a4e1ab03c17f10ee06cab02c37f2c03145495455f18a2a16a2af4c31d2d91578e18a96c8abc313bcae6c0df2ab612e259fcb57062e24c2351c6a10d46021a567d5cd15ea57345678b3eaba3439c86390011f8e51f486855cd96ae0c8c5814f819e3e36940828f80ab934fc410b55c18dda4fda434c1fd10d1518e33c9462ab77158c91355a78642517aacfccd1021233c224ec11d093956662459502ab2b44f425c4bcb8aba15a45e5542f89620364a17558f83325322490c55b124156360be80faab1301fc04181b0a963058c01c828ea12b4df425c849129cd391629e878c9c87562467cccf9085e10b47214cf9a12a10d47224bf997f252c4216843519f1562672390ab0866425aa73d4e702c12fd62778ed897c72fd427f8be2ab0f037cb0d558389fe2f227b4c3bb1ed11f7e191819f0fbe3b1aabfc8392171) (ReplayFast.packedGroup 6 0x1484ab2493b927615a454652f1930653244e84b3389264bc2597c12d165e186459949398aae24e2a29c12d13594cbe0cd85a4a5e31c14b8996ea96471bd437b8b2298bf3c240848d8c972b5014ba38c7296bb1c34ad5420daa364d24093820d010d2d6633c81aa9697061c9c34a7396960c641898a7296932d742b28b58962f4bc45a44ab3962e317c55994b917292c863798b20a64b037c2ed4497892e1b2296bc50b18c544262858c64835719d40d54a87a2122a1c48c51f1a95e47c445952cf9466140c50842a582660a9284ac8af063a25e2717c31d14f506ae0d58dae962b005c009945289c74e4499784e485f74e3c15541ab8c52138c17d8615162a5d140d5852118452c56096862909c60bec3868615061a2c54277956501be38bc25c8a592ab538be25f87a9212935ce06f93d3055634961d2839729c12c5609682fb09c618a406f85db248e19dc186967515d228e4b2c856114092c2e3828517091637ac2ed42fb85f619dc582cad9142d23d647a8b0b0aca2c5247ac5610abe2c12094c12909263494b09482d9c5e28e22ead2e306c2063427642fb8cea138c17d85d509de16c40d584ef0c52185461145d58c520bec096870d25fa1754179917b025a1c34179833f264a422c28d8f251ae5175627185d503a6290a2eac2fb09c618a4a96856d035a2ecc79292fd0dd6285c51389cb08f623d40768293099e20b44108881294217545214f278dce3c9a94ed29d1659296e15482b101b6538217dd24314b6138c1869675264a0bec37b8d7395d2596252dc4e3061a296c574c995062a272a52dc12d09c60c3452c96750c5223d4aac91a494b301f403d807f03520d1c6b946d18da20c641898a588da32ba418a8a5a85f71bacaa29567259e0bec18a86d125ad23b647685630ad22c2a783c5670ad23042271cf070c52593c33b84e2ac9f3c1cb17c8c92c1b159c50b44e389c657ca2bfc1a70afd02be0578112a3e30c6447250ef88b643ba783cf07025a1c3417991f0a64b04b4ab051f191923c1c096870d2b5618a48f884e31e0e23ec99244e38c2a1484ba284e3246e101a992d2fd025a1bac4ee8a39139606748a68323136147c68bd8f0711f61854314812d25fa583450b91f1144e1a1c5d990f32649583609689dd1472285c0ce8503139656744d852d7a5fa04b438692d72cb13c1e46495ed1e0e18a430a960d0a425d140d78c22ac1b4bf447a86f719b65962783cf072bdb0c744ca55ad8102084caf655598c2a56b2aa1c2992ab13c1e97e88f50c521bac30a8867111a3c1cb1786c90d3a1a7cb0685b124ae550ab17c6f705061854ad696589e0f4bf447a86f7025a1854b2c84ef1e0e1c1487982af1bd632c48a355ed866e4d22ad6c4ef18454b3e096899691eb04b44d848ed91da158447a4965927e2592271d37d2e8a54c4b9f9417259e1b7c37184e296731ca459c55898e5225caa2dd45b160a15a4477545b8ace159447648b7a8b6159c45b55718e0a5242ab3c12d12f155961cf8400aa8b04b44d54869852621a24fec8c30ad227f2590c6f50dee2c829a8c68326a152b61d6839d003550763b5937ca65324c42b48bd49ad70e7414c967e99e733cc6b594ad1b593086aa28d9507be42825a7cdeb282d24ee4ad855b12752a1e18e8a86951b157461046298c5227c253bca8d06260c6453b4a8d951a0c545a7474b8dee46b43a5941c8c534ca43148a54a9bb5ad41a34b758e5a1ca45ba541da9ba5072aaecb130ab62c12a6ec6d5094952be18e831b12f952762b3855f12d14ca633a9328a6e30c5c18a88aca5e30c4c18c8a70a52707f489c460ba72e182a947c0b92ee1449eac485ae999345640714c5980364d4ca574c2d893615322e0c1fd205910262048c590ac23032204c55f185909e63948cc8825b4a3c0968615224e170413c862126e20e8c2908409143348dc2d84279825a09e42e041918ada06422e0d2f1052a4a3c096870d0c2a1c1c9d192930b8252740f585bf0c2a577c34a82af22824cd48ba49f7a9ba28644fb856528855486507861d1425527638394909dcb19bc77285aca8b727cc2b488b8916f159445b53eda66218743165331a66228d29a1c6150bce1ce48cdc5c323354cee040807b05114bf63948a50a24f449c978d28f25914a36946861d1462157c50752c99496187452a46218c421c3479d46218c5218845235127825a18542df92c9224e0e8c2f35127a5924a3c096861525e20e9c97e804500fa01fc893866f0d554bf6386812d251e4b242e0852b0c2a101a978c12d0b7e18542f345c18b7e1c1c30a949103d6179ca1c85c11dca55c2964c12d04f21c34949812ca56b390c4ef42798b7e1c1c30a95df075a0e74b138278a527185438395df2e0e19ec8d78b8283db07b4355528f8cea04b2928c9b9062a260a2bfc57f0b5917062e092fca497232418d89dca487142cb3952358e5a2d8a8f1c7092d65466e2e2967ea2130c6418d88dc8f17014c3c5815096932a1c18a8b4896972a2418a8b4a91f723ecb638317063a299a096c12d1b5f36bc5215071891613b270ed50908ba1daa6d7c619149504a6249812899b7144451c49e9a33627a48cd89e6973b4de466d9508825b5c1c096489d852a48d23b5c48d2bfa02ec2a9460580f641c2271c69d0c1104b609693292d2a138c2c38615052a038406c93970e0e))) (q (ReplayFast.packedGroup 6 0x4bb263ac8ff062a2352537d7252d7a03e22c8d5170b2229ba536ca6d15020c545a14a6d86320c4c53641bf837e1eba5f1cbe309fe2d1a5a6ccd5122d2d1e541831d12292bb648b8317168d29bea8b8b4494cf066c347473195da1c3c44587c7111a1b4447d87330e621bac70b85b706fe59545378a67062a2d0c5a68b4494cf1bac4b28a8328da299a537c8fb15da385c1bf96550b6e1c3c44587c7111a1b4439987310dd60c64189896514de2d3623d96d5229d29d653a8a8b062a2d3253ac319062629d25f1c319063613fc46b491197c6244418e8a7e97c70c6418d88d295db1bd437b964106262bb2489cbe31c4e244a5f1cbe316820c5c4884c2b86262d8a60cc6df2add2f8e18d831311f92ea64b6831b17752e7638286e50c25121637382a709091dae3b5842301064e3c70e4b59a2820ede01d83b6967b4d3c0ae4b3981062e72496c6e9228212ccb5f474594e25062241c6771672491c49681290e1e22344278b3d0252120c3a28b5912e615a461e4b598b6e34444a18c1d26ee03b40cc8e30967b19dc994492d8e1a13bcae6851309de04a4386892117c624b4aff938496732ce44f89247025241ac38786d30e5257dc446962d18792ce628989f0964f122ca0b8e0b01b2540a3a2c91f0ad22e32250c6eb0b6e4f442508744828b051417f4b1f8d1e321a589d6551a4a4d2a582c4932a052ba68a4938692b7323c2ab855d12d123ce2ab856312b523be47785670ab223ca477cb130aba23ba242d23d07550afe1498dd9090a0afa556cbdb16510eae14c967f07565382546c4ef0b62177a4b2ca8114da412c556493fa44a1b3c37b8b190f9e23e2476c94d2b1e2ada36cc0ed0db246aa428c12906fe0e7c42888ed18521bdc9e8893f12ca15a46154a71874a0e5cb3f913d2e7d26ae923922690a31bac40e922710a21b3437a86f70bb22c7a4d1d2931ede0c8cace81451d8e235a43fc4b7097e18a6247967e825321fc33e8b59259204b4314887f167a19ec4d5812916b218543868a8d15d229840d68b05164e491caef82af1dca0dfc1cc952d019a1b7c538969113462e449284ae982522a341868ae895e30c544ca4997932e0c544bc4a8d825a18a443f812916b2185484a86f7151a452c59388b9188a46b4446882115e22322546c12914fa04b4314887f167a1854386914b2a862dd42959609151a04cca1c8400951b22e4622812d212a450c446888b104220ac5468af1863a4dac4c24a8d917e22ecb5588bc917322e418e898294fb4dc471788b0935721fc33e89aa94e304b4923887f160a46b4446882113ef27dc50b49ab8e1a04b409495ab128d268e399935e91eb0c645d448c3a5360c223dac5212aca1ed2454c8a9120e0c7453848a9862a0c5c46e487f96b25a5242cd6b52ee6584a30ed5bd0dd10f9e23d8dd9111909e61868b16825304b44618b3904f218744d48615025a18a44618a8d16b204a48a586590cf6267c4ce8565164e0f9a32cc50b133d04a609688c304f218744d492fd025a2bc44618a8d0cf623d430a867d253a09e4375881d10fe21644cf89a5135626744bc93af1152066c2b688af061a29f44cb89a103fa5a343828683025219644d14af1951a18a41d18279118604b43759655134a22bc288819b0cf64bf49d7899c8d231bac348971c8b7b144463a4483986a15a44b642bf8f8e03b48d582bf037a09240f187a30e7616f424187449187230c546c2790c46290a461ca8d0c52230c30a83a32bbd2a3697e867b15e240945788a8c96eb55c48a2968c951b1bac433888d234a142c8af8a0a918709e430e8a450e5218a45ac8af114621bdc2888a8d2cb20e8c2b1965511852cbe6348b63173e52e455b4b23a6461392578c62922962c1497e8af0960b2d643148615188a2c9c285952095e3469433d8b04951b4a349f6965884f32d64314812d04f22dd45788b2f16162c8c5464af18dee2a363148b59151a09e457880df0bb631dc51194a1146a1ca4b2c95510aae28041cf937914512dd654682790c522cde1d1965495e309e45468629025a1c34530c521233e5732204c57b025109e65ac82791426514ca5086f70e52142c2048a350abe5962343cc57055d10265468b590e1a1e5431486150812288c28d86871846027c05293a102c6315cad9440996b2142ca298629151a450c44a877b111620ac44688210dee1c343ca812d0c2a11ec07684cf0ada43cca9682f3055603342549525022909e65ac8a8d268619ec13c933108122d6433e830d16ea59645ac8b75025a185437586cd0dee2c8c59b8a6115e24d44b464b278a365a349d08c2284f304b49a1870d167a20cc5468b27151a06b45ac8615025a4d0c59e8279175e19ecaef82af1dca0dfc0668705235a5964446882118d612a42b2847b18314d0e5ac952129421ca45ac94530dee142cb2c85650cf628028a3c019228d2a3654695450c52452e1d19342951b2d6446295452ace2d64a50870d0f2a18a409686150dd62c2c511914b111a5ac45468a00aacf2d64a2994a10e521bdc51a85630a225962893c57b2642449c211556581f25c9424884b8aab703ecb90817d06c15566290938527165c7ca0e8397084531c6638938b183155160968b59175e2314509850b0ace528ca504b3d8c2a43ca1f3c6eb103a223c1f38b3d2cb152865ac8a4c9187231430e88c2951b) (q (ReplayFast.packedGroup 6 0xcae4eb89d112fa26cc18a87d8857f14c47934279801a1c3417981ffa7a60e7452d400d948609e409486f703fe051438682f3057e003419594a322f61bdc38788970fd2223439488b70cfe0f040cc8bcb25e10f064589293115900368bd872912122f6ca8e800c857f09e409486f70e1e22340ff87290e1a0bcc8bd82be865745ec47d867f12250afe45989b3288a274213cc27902521bdc387888d109e511c1bf960103fe1c3417983c1057e45ec37b870f11161f1c4e5904b0d3622ea15fc6f70e1e2234427944706fe580438682f322f61bdc387888d109e511ca04802f0b6e222c39486eb13a626cc19582be8b2322ccb5889ce89431c34179917b0b222e0c3da80ed2e4a193478a43c184f204a437b870f111a213ca23837f03fe051438682f3078245ec462869b138d0f06b00870d05e62e9c3da80ed0c9a323cb2941ff948604a41e081fe801b1bdc387888d109e511c37587290b6e22041b69409005e222c3e384a1001a2d821e0c6f70e1e223442794470dd61ca42db94090e1a0bcc154829111020db4ad59493005e222c1e0867f2c3a1cc45ed84c10942241a1e0c6f7078223f4a5143c18dee1c3c446884f288e1bac39485b711020db4a04802f11161f1cb3084a1001b412c00641ff977604a437b870d05e6524cad582a905221c3c446888b0e521d9c4e889b30cfe12840ff432788f2506213cc70d02520bcc0a28279036a5cac7bd8f790c9a19141ff83f90bd235147bb8f731eea032c95384ca84f31c3419383c10e1a04a437b870f111a213c445872905e6240c18682792c3a16dca04944717b600bc419829114b61cc425083670982241e00689b892071c3437b8903145e067c5df95ab1381240e394870d0cfe4094ad5965911fb0c4c4dc8e27136d0f06094870d05e61bdc387888d0e1a27644eb94932b5627443b389b30abe19fc0ffd5e312f9051633a870d05e604a40a281ff0cf245ec5dd83c1120e4a4c46e43c18d3627020ffc1290dee1c340a2870f111a1f3417981ff0cf2524c5ae8b170e5204a433b8bdb16924a4c5598565154909e6094830d04f20f044e044178e1a0c9e179949283ff2eec0a2c7290e1a0bcc09481ff0cf245ec47d8bdb028a19dc45b414582521bdc70b837f082e099c33b814484cf3b8c2908b08828b07fc33c870d05e604a437b814522a245ec47d914311161f1c44687cd0e522f6c70b837f082e58044d188970fd2218c42786b113e20c9c5e785e911fa099c53544178e52051409481ff0cf21c34179917b11f62f6c49b89031256105c1d58832926f5cac5df492baa8226da0a2c67903fe1bdc094892b0e1a0bcc8bd86f70e1e2234427944706fe1ca447d88b31022275cb0087cd0dd641acb58855d13aa4de40668677028a2d020ffc6f70e521c341798129126e450c44588332b560a4433c8677127204a437b8e1706fe4f4c0ff4731a286222c3e3888d0f9a1bdc394873117b612844b294b9137124e671384a10ad62f6a49bc6f70e1a0bcc0949493125719dc3b348118ac641aa3b3c9d11c4e273a36cc037124d1a4e2378aa28d1f2de49498ae48d172adcb4d8c648bef2a045cd8b9711222d0a2b5c313063229aa29aca7f062a2d02269c94d0cee3c1a0ffd143111a1f340e98b2e816f2f6c893893a801b450c44687cd0dee1bac9f0913903fe376405b800c87834a4c191945f159109ae34287a684031b8479341df8e0a122c28a8b4e83bb0c6c18c88d4832703ec9cd97252e61045e076914311161f1c82588950ef6224c1a0885b0dee16ec0ef83c12d363b3c3428e7b0d7617e413581dd27d608040c987b10d1e045c3a980212dd9134679c80fb2e4a5cbc0be8ecb1b9e042c7cc432b8e1e224c42d83410d7639ec04e8ecf0782222c3e39151102247bc1958ec689071ca45418915174a2d1ca4f95e92d622e8c2ae8b870a424e2c5d043c18b761a2c1e085f683bf16ec34681de865324e449b4145852629fc5c381fd028a1a3a193c9f109a20c9c094869b16e20c6c241432782522c84387888d112e1fa426886eb06365ac43948863109e50241c088670aba0c6c0cc869306a60ca419387671dce19dc9bb8d111541099e18d81990d260d4c194832704ce087490f94132c6d134648f8b2102521c3c446892b13e204a4387888b10561f1c446884f093e134495f8a870906259a268c4d1063224f2268c5bb0e521654375886712d60ef407691d50db2134c268868b065214d42bb883f0ad525ae33b8934927b19dc469492b909e24ac4b58bcf0cee24f23b3c267043a487cb1b84550ecd3446066868e92cf254c48c904b120d246e48d819f12cd2ec668881992b462ec21d5c6e707551f7e18987de9e87140c7a149e993d248628d5c09d261d1bf637a86fc9093189c42441cb889a072a1bcc45d06f1349604d8d248f4b026c3d2514ba79a59528a2c6352d19426631a9570a01b005c8de430186024eca3f7c2d50fdd3dbe247923c91131bb444448458e5a211273ac6e72ead1a6e189869a8fb3157c3ec4e3184824262717c09123d922861ec88a098b7004462d4e1d81325dea027c16d009d072e0b681ca86f30de4806409582e6025268fc24b1a3d349622592f48f4b05b473a45b982ea1e922a0c6f90a810e061c085b90bb1344648c819f12c5323eb928f14990f11ac89d4c7780764be263acc75062e) (ReplayFast.packedGroup 6 0x24d669e8ec292570e8c494c6352bbd24968548ff90bde430248cc5670e5a0c5c756491798424d6a489c4ef1bb5243e7218bd0920f19f43264905a16a36541f59096824b0a5cb0d8125285d240e63b82b092030bc439186ff0dbe1c9c6ee84b691ff3c5c78786b71df923f61b28de306c123c6b5b872091db185c2da92d4918b146ca1f48b38b62495c9a648b1989e15744a44889a6a651a4a2843abab961c42194c3290ac2156c2b4895886531ccc1d583291022157460f485189fe31fa3ecc48d016e0dcc2a947b797120e3c5c947b58f6e55723b3c7110d1f2234447884f111116ae42788210bb21b5c25542fba64e0bea27dc6eb0e1e22342db87291db6453a271c63516e904ce2bd84e31d0e15ec09985ab256e1392269ce870af62c8a123cac5243e091cb4544a1ace2594c1d693728907322c2ae896287570eac28684fb18290eae5e484f717990af6394949e83cf0a8c10481dd861e5d6c421411787560aaa05bc48d2b165422006c0b7001a142c6348117001a144428980b7194a3004b00837f16165d0c65f94e3196d045e00684ff190a02de05b800d0a162c640ee800d0a2613fc05b8129022e079c15e974316050af628984ff0e5213bc4788aff06360e8c9c28b1b0aba26aa0f3caf72e862bd208bc1dd001a144428984ff016e04a457c82bd022e2c0cb00837f0dd64bdc58596630e224f4444688f703ce2c3215ec51309fe13bc4788aff057a15a42ae8b0727162c6a15ec31b0e5226aa0eec00d0a161a3c05b8b18822f2ca458e8b01161634c456f8b2a816f045c05b800d0a161d9c15e812903ba1ca437b92270e22225c3f484d305ef23b463542bd801a142c5cf8117816e1bdc394800d09de04a438684ff0a26144408b8483057a12843da82f72e8657344878ded1242489a3dac00d016e13fc289848302521bdc38888970fd2223438686eb0f6a2a5418c95e1124a0664b5894c9179219dc5f247b5801a02dc27f8117090604a437b8711112e1fa4446888f0e5213bc37583a3270a19d43478be30f6a489c3ec81992d621574a648c708fb3253ca11867b12691ed63948ab911ae1574700468f801a13bc38695cc89431bdc0948711111a13bc37584a105ee5d0c54c8b55179a0c6418696b11251128639484ef02522aec86e8b6506320e8c1869227270a25442ae8c6e8907045c006851309fe02dc39484ef0252120cba18b8489071bdc38686eb15062dfc1d1938517421c4444795cd122a15747064117801a144c05b86f70e5213bc094870d0dd61c44446884f2b9a128408b960106fe511c4f88a872c024bdc1cb91271276219a08bc70d001a13bcae686f70252120c38888970fd2223428984ff016e2f8c347811713e11a3e3758abd12a60664b5894c9182e19dc63e41178e1a128437b8129022d1286386800d09de573437b812909061c4444685110a2613fc05b84a113e21ca409492f70d1e2a1c6148aac8d1f1bdc45944a18e5200342778abb21ba16f44a88be303d21574428938518dd120e00685110a2613fc05b86f709de04a438686eb0e22223442784a12b9a120cb00837f288e2eea241c48316fd12865c08ba325ee46d45c48b4d2d62245a193c38f077102de094800d064e0af405b850b0ece128437b8711111a1bac18d96b10cfe3042250c70d2b5623fa193c0b70d1e003205bc67d001a144c4f886f702520c9c388888d109e1ed437580b706365ac4250960125ee0dfca238c348943003427f8c7f02521ed437b870d022f045c1488832816f1bdc09483270e222234427800d057a1ed427f87670e5213bc25087d92c024bdc1bf8397288e02da3ecc70d2b562402250c6f702521c44446884f0f6a1d9c45887b50ece04a433c84a0864f19f4006851313e204a437b8767001a13fc3da83270e22223442786eb118a5ac43ec960125ee0dfca238b8a8fb31ed400684ff0dee04a45d2811705261f62462c129064e1c44446884f062e1f64458d60106fe511c5d447d98e1a56ac5a24327922a0c9c48c47b5801a490c00685110a2613fc3b381290f6a0af433e8bef0dee1ca43ec88b125ee2f6c61488b3abfe34c2458c711111a1bac4a896b10cfe30523ecc70d063656ac48247b5801a144428984ff0ece1bdc0948ba317024bdcafa8729244e2d7457647678ece04a400682bd0a161c3427795cd16ba2d8a3b3c70d001a13bcae6868f8a162e7a15ec6f70e22222c3e3831305260c8c15e8107245d0c9eb0293d0822f1c4444687290dd616dc9e8888106fe0c9a006ca511362045c347800d0ece04a437b870f112e1fa446481990b2353244ca432ba9c20aa2006c117001a04a43b386f70e1e223437588b3295e19ec2c8427983362a120c9c5bf2e9505160cc891a822f05143b3828713ba1a3c13c81290dee1c3c44687cd0e1a0bcc08b832b0326414429689952972296c8b189cb002e004c14b95028657192c0c99052822f0cac4ee868f0ece0514143870d05e6045c28d9051032709a44ca4117879604a400689dd0d1e1d9c0a282870e1a0bcc08b86350326414c78a82692bad045e09486f70e1e224c1a081172d36292a08bc985022e2632347c9dd028a1c343b395ab0d1d1d9e33e800c865709e4195800d0cfa0c3437b961d294619ec81247318e0a30e2195c279001a04a437b87290cfa0c34195469b8a6230e21e0d44d1705)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c46588d7119a06ac37b870f0e9a3b1a2e0c5c115422a9617888f08b83550c57a85c122f62a9457e45c195ee2bd4aa180af042e17046ed8afb06b619d4625861513e21f1c71280a100ca00e41b84afb8b82376c625890312c7365c4f845c195ea550c10b8af72e0e02bc277852d0a520bc40d385a714de0aa41588903264e229433b86c70dce4be42a78013084e2c5c54e8cd11c86170457d896317912c5e4818770961b48a49d58362960300ec6644af7815e19d457b43e787ce263c2dd898c95ff357c7eb83d91fa92bde57b82f10a5a312cb838b0115fe2c1e153803b162a0ed2580caf715fb0bc457e89f095ff0abc14d80f91a292bf6296837087cf264c4c2897b12f2260c3758b2107ce1c3a57cc03b07691f1e4c5898f115a1f1c4c14af7815e1b1c1b24af58cf202ba577c37113e1090e121824b1af52bb67cf8e29044a3f82575cd7120220f6480c4adfa11a3c4c15c8ff49593090c1258249206d273e4e78d68957b2c84912481d8252293a268c4d11d9502be0578a508383390c4ff40af903a00c4057870d189614b44a9944d009658e402682eb055e4ddcaa1800f00fa01ec05280a72e5e0a4410c8135183608dc71288d711aa232c47088d10dea11ec5b480ed27ce0702268c10109a12ab6328912e903b2074057870d154314b4b344931802e004c071481d815e3424386852d189619ec55082eb02521bac39492470e1e223c55693772d8a19f41b88923103a2a7418e8930955b02bc55082eb1a1219ec33e92470e5222dc3868c4b02522ab2552c29726ee582401d89268c3b0334153861c954302bc684870d0c9616fcaa1852d18962a9433e917b042e0aa415892f90dce1b8414d8013007600dc33d8abd24ae16c40d7925b0b525a442a98aa1126a0d7a55ecabd1c4a0dc44bf4abd952a0c9255cc07d010206ca559c29726692ab653e92249107220c6014aa5a62629ba550c289010a164a54ac0a9150f06cc0408288950b356c6b18cef1aa635746ac85f526b12a0e13094dc94ff4054ad44a6b97d64c0c5f74a259b1619446ba49d786b223f24e7c9cf07ca0f6480349cfa012403a4e0c021003e000a4d9ccf519f60f3467b49ab9afe0f346c049a39aca35b2308ccf30c2125c61f283d31e5925ae01d82b092cb25941f283f11cb9259673283eb1cb12566b03835e92a337346e186511af1253e6e38d87273a374249ed101296924ee27e8a24922728944d7891301da3cc2489ca25077a2922482c0af024a295a480c3d92259034e6a880d319f923dea2696392ca523be48288ef07e20f8c6c748ef9b360f9484d489d984223da3b8d17f127638646ca4117896a0e6c08b450f8a1e13f463c45c9a16e42ac328902889770abc37384ba824b244c092449d810a2402092c2f111de1dc409287230dfe1a94b8090ba824b23bc49e8125093a2f9a092c2f10dfe04949d096b503660a2c1b297072729127647782f1127a1bfc09285c905160d7c21c80a9036605f40bd889d2a122fac4988bef16062d5c4ad849c8b930bc449e86ff024a5c1cb0383651d4655bc2e48ec2927b1a94602951317ce0bc4b83917b05e229bc78b894f051610e449e494f926e24f685f8919899a42a2480c07f23025092477c52312011dc66ed82f111de1bfc3b8828b06be02a40d996b502fa172444e8ea32b51245e7218b108ee30bc43b888ef85e223bc145835f015206cc0268c2101020a2433e864711ef366c85a83d9214d23be178917b05e25c1c537960706ca23f413e867d009a191c48b48eb8d0a32023b8c6ff024a5c1c17886ff12721dc42e4893c8ae315c465448e78dca0df22e4c6e50b92172c1c1d67f055502be628894f015e295a17dc0ed144907067038f291e5e4d6479a41139406103451540af85e223c40578be705e245ecb8380af17be11ec08988eb15d6034448c411385e25c1c53780af022618cc37f895317be11ec30a80ed1a42070433f8bd515b62fda0e0c2f10e465c1c2ca82a911fa1b9c14d81af034e169cae496fd1e1e3c4c77b8ed10d02113404b8173085611c4409884d047208ec1a3828928e250c2089c0af02260bc4b838a6f0b2a1a94a8990bb1e2e170432389532a8619f433d8d9d03e645ec47e8ff9042e069c2d38bf1205a0bec85b90bf1c9607041218f531bba113404b801f23d242747df83831f51170657e80ed17ad02be17888f105e245ec17897070226285c05786ff0c661c8c30a8a6f0b8231fc3e389568b83254c394847b0b8219fc4a880ed28b64664577948b11ed170623d8729055223f4373829b0b4e5bf42a785c101da23bc8cc89648b83348478783d91e1902be0898a1705e25c1c53786a50c8e550c33e917b11fa085c0d382fb0cf6289c05780ed12b2239c46589710b8102be05789711e2d259e4cf80ed140d259647b88a92cdd258e07688b5015f50b406888291cde1df475f80ae92b350b4412885b0a8226a23e3c56701a21f1a4a8c3af141a3c2a089c11314451f1e1c695b92891044e4ba970718d650b4068881f10521f1c3be8113031e0bc414583212e0e45ec4a84953a89a0ac24a8c9c71d8e26b2089c11301da26b24a7c94f05e2295a4a7c94f180e25444a7852917c242c42378caa92a333344a7c52910f525262348c3e8ae315c464e493da2c63b0a49dd4a5079a363a49cc085242524de0c6939f262d) (ReplayFast.packedGroup 6 0x491c09b43f783a254e4309408f93e2143c057808f003200449b983f7096a0712287c07507ee106e17885e50c99078ea4081e3047a41f21fbc075011e0bac00a80f908ea26c41bec0ed144d023e04789f0848743cc157408f848602bc03a808f06fa0712121c0af00ea023c1be82f1048620e427784b5055e12149bb82eb287a03e41bf82f121e6244c1fb8b210e1d0fde4498801111a213c1c1867314fa0fdca5485d913fa291c3698be887ef28ec51f89fb226628721c1c89310b6223442783832952511c5224383947628fc50e85411479090e0578243011d0df6178864d04870eb41ce936483831ce407087b2811f023c4f841bf80ee265209bc70f111a213c5218a51179e2812074c6e7091e59fc157408f8c2227c403a82f10c9602bc32684a1054e1784070913d0dd2180c37884b70a5e13bca1e967f06fa4ff41b3867b0cfa01b406685e90cde174c30a82eb01f2238c3878893112a20043bd89cf037e03a40c785a7011e04644e783d307ca397c6c28fd3222634d4a40408f834e06bc1ab80f908ea0d9c066834903824c7c09b82f5011e08e412189b31b3e36d41fb8db90a1e024487742438b72430c8669057101e43120e0c357031e11d477095091daa085c2128ac9088e046471c92090ff2485c0e082b91a5107068649263218503a607c847506920d8c2d680ab031a11749d695d919e238e409283d307ca03a481f8d851fa607f43d641bf88ea273c1a4835b06aa58d42d68ac92a9a298c0df81c1150a06f49328da1079a368a0e0c3d307ca04147c741bf824a26cc6cf8d3b1aee2a14a618cb90166050c3a04125820a3e22074c3d301d204146688eeb1df206fc78040e99eca3d5cba08f6080eb254c03a866d015e0ac4154970700ea03a4552866f13e2049425a90f312764bba092c0750e9a03a646b80af0562038415482990dc21b9cb838ddb12a212d4337864707061b94373837d0cba56a203ad707056202bc47782a900ea35ac25a8ddb13e2038414c838307361a0437286e10dce254448390f3127627a485c408f8afe106c043407592e202bc09282a90dce12dc47782b122f617241b2931f0b4e542404789f10c2245ecb8389f1055219dc35882b106ca47cc98f81a706be0a6410b859506921b0449c83472da208e40388243038101c603a80711cc2447488f8cb91fba44ac822912320fe0874951408f8e9a02bc09282a90dce12dc2e483650b4e45ec158931f2a1223bc8f9835f0a465c1c326867b1272109495a9707024a17241b2835f22f602bc15486e7096e169c47785230c96193433d82b1263e542449c8425150617a48f98299042e0c844b884ef0522023c3eb88e30382245c7448add286640ac074911f29b517262e489058d8e24122e4c74d11de0494b83917b11fa06bc1448255010a02bc15486e7096e169c158931f2a124c542918299042e193433d84251346243c5ea8cf90b91268e47781252e0e45ec47e81af0512021405782a90dce12dc2d382b1263e5424291864d0cf6109498a89a31c8631024d1c125015e0aa437384b70a46193433d861504c613bc471951f08d628124b8c2a90dce1b84b8389519d4640541af48cb9196359a121c7d7011e090ca19902b0b9208f41f28cf9297a05cc7a749078d825d7a23acc3b12e2241a121c95117f2268c1218a25013a09ccb7c8474944b28946c14afb8b2616a2441c1291105143e6bf86b71b710496057970722f60ac4092850f096a27c40e286c712b20d92287c1250a1e5c1c8bd852f154a1b1c57bc9590b81049605782a90562049425a8d6b1bb6258e71e89f0824b0494287cddb0a1e258a483cd6f1a4d143e2878d7c91df02bc1588679120e19f43238aa513e224ec97784b511dd0c061af830106c92a863259668920f02bc15882a9053219e48bd9707154219fc33e8af70a46241c92e8afb06ca202c11b4afb8dca1b84914860e954319e4154867d15422bda180c80b060208da57bd7071bb62bd632690f2954319e4092c52f024a02ba49dc513127529fe44e89f0870753841c1490591de27c2287d0dd0a1d238e4828a50915f3fcc0848eee914f4af43b4808b1c8d17b61d78d968bd717ac2f685ef215117ae7f685eb1ff1108685a909b086a3922057c421015e5134026970726ee01f403d8283014a501a057c421006202bc1a48953289a58e402697072a860bc4157866f00fa01ec05280a70a5a312c4f8864d107207bc9938fdb115e39a483d8c1b114d22be808900b079a4062210c0af0cda1082268d5b513e1108605783492e0e10842968c4b11c619bc41c8dcf1fb6008c2688f9914fe0d5c1ad90e520f608fc0ea90432e6a406c45782b92b1a3ce2457c1d9133626bc457899f13420e349e14a7f91c61084625852d015e19bcabf44d1884214b44718c4b015e19bc41c8dcf2e0e1344b9295e491c7108405788d78cde1932210d5432e0e02bc1788ddb154a0aa438b85290dce1b943378647084206bc0d386a30d4356a4761922906bd108655280af05e2240c337864705624be401b80131bb614a433882a90dca1b9c38b917b2e0e0a2c2e0825314fe1a841a3857f084223363b892b491973fb41ec8ff089a313446e7474d8c2227c22e0c2f106c902be05785c1006219e4aa1970712a6513402682f1055e4ddc03d8283014a14b46259327042e0d8c60d8e250642)) (q (ReplayFast.packedGroup 6 0x1b40928515075e0bc40388540824b0bc403888390c9a01b402f8125282e077a092c2f100e220e4326812503bf0ebc4f895b503be0fa41f08dca83bf36dc1f790fc83570d5c17581330a1d049615382f100e201b402f943d1c16566455040718cee077caa1806d05e20bac02f82bf09de01c415793770dce1b84372829b13e206ac3368679042e04940d38bf10b7227a403b87c6824b19e410b83af06922c3409291f9141a27a434e41ab85d6017c0d581afa56e4ab20d5c2f105d62c34483407183be0ebc038874c824b19e410b83af06920d8c5868321141a29f434e89e903565a8446389af1392285421182fd264228aa038c2a7057e13bc0ef83af2a861ac403682f105d6017c1a486150c921f5c4f8866d024a0d5c2d381af034e4b6c405931f27223b5433c8b15042e109c3608463010e08e403883af141a1f1c6788e390eda1f0c1398fb31c6e0894811412580da0afc17886490cda0bac02f81df2a861f5c4f8861509de0ebc1b192490cf248042d6858308ea0d1c03e8067075e28343e3812519e11f5e38282eb0fae0d5c96d850f09264ab23ebc66d0cf21eb60f1857b0b591a766db8fd120d2075481e42bf83be09761d78aee83bf19dc036866d00be5804a0b82eb1bda0bc40ef8f050c9227a433c943703c6085c0df406d80da19ec175805f04ba0abc37082f100da121415f425d84ba0bc493a806d0b9319dc4b143b98a622bba12ec06d05e219dc2a0406d85e20bac03682af26ee1b9c37086e505360a6434e8531094227c412e8ab92dfa4adc2e4879b097a0dfc8c386790cda08443ec867907711e6e32688390d3f11bc6e58ec902023cda12ec2f100da1a7429884a100da0abc34e82f10f5a4ddc4f883630536477427782990d3e19244f4879b0cf219b4a1b919714fa59d412e469f85e21eb403689f1055e0d8c14d91dd0d3e193441c874188de1d0234fc05f00da0bc434e853105d60abc14c85c906061a7c01c837f0dca1b849bb86790cda465c3ec83b9920e0ee43dfc12914ad1a7e157829905361a7c69687da8f5b0bc434e853100da594a34fc2af0536477434f479b88de372cba78f9288df1e6c234846f14011e6e51a846b13f11d066e594971f251a7e3708b9d28ca41c234ec05f05d601b4124c201055d01b6178805f054e01b42989275287a038412481c10cea56643254249a87a1d34acc864880db01b440582eb25b62ae41ab82f106921a745db95432d8a1724124867d0cde084c712898318ce2622124ca0d188643ec8638f2920ce402c1248175057247444cd899d134a26bc42489a68d3b01b48c08ab900be122c34e84b70bca59a234ec0e1287a017c15382f12b32192455085518cda50aa2a0c64d0e9901b6178806d0a620384a1e805f091649d41539503022e1d321c1cf8d1b6e0414795425d80ee22b44c48811132501b61b1924905e209745db96c50a8200dc03683830cfa28322a0c2f1176e5b14924805f0a820e0c50694ab0bcd15061788bb72d8a550c92482a700be1504a55866f0cfa19d4325870510ea1ba40098493084e078c8cb8e251302260c72d897e8a8328341c1cf291b6604147c5425d81c250f402f848b054e0bc4a8181172cd104de12e82ce822f192c33a864880eb5c1c8bd834680bf017c03a944d009a00c40d4816280bf01d41c182f10a82154408b8529026e017a32ec18d2a51017e1789369241a094cb83917b0cfe494c02f8288822f045c9e9455187060bc4158970700ea036c1c1855105e24da490681ad22f60a3c929815e8aa301d41c182f10a82524c29443838a8201d41c1852f035a483429680df27a6058c4b58117051d0e0e03a85410a5a0e0c242934a870701d42a0852d01be128403a85410a5a037c29781ad02ba5a2417581372caa00e487887bf051e48840c2852d01be0dfc41c864d264613bc9a5937713e243cc9d489130502491c38792eb1eaa15441c145419bb61504b3446039db20eba2f0cd8720ea0f64836457f9b8e07548204541826e19342f28aee892f179c39c85c50b86532a1cdcc0317a611b45f641378cea04dc03a8541073605341789492873701d4296852f01be5a2401c849701be0e6c9b944978cea037cb44803907660ddcb8581ad1e0a2c349a586e10cf21ea414789070b5a58ac30784968a8301d476c8675026e053633b83ae826f2bbc03a813705e24f4c29481ad26d25c1c2d6818d2c2a45ec49c413780ea595429640afa33e0c32047ce25132501d605788f70afe0534047807505e20bac057943d0a8213bc25a82af094212144f890f313d219b407c813687731b2403b86831302261c4c583b9131d17265868ab903dd04de4898b21026d15fe2bf89f08b731b2434e869f010e06bc055457f829a18422a0c14d2cd1143e1b188192a35078e14b96092b5a210a0a6c9f100ea0bc449d8541015e01d4175808f05e2053425a85e5055e19b424286150a1e295a0a6c541011e078c33c814c83c719dc33a8f04829b1504057943d295a02bc03a80e9011e19dc2a0943705d650f407c86b105e20d2432485e90cda34fc25c801b0d8e1b04153914115fe180c57581bd03c61e8c90b879b0f82253c71c93df1c4a085c10982f504720964139814d0b7241722a0c54109de0dc22a0c07505e202bc0478675287a0bac33b854101f211d417dc2fb1361150633686150a1f) (q (ReplayFast.packedGroup 6 0x19bcb1a952d2692135426c85830af60614adb413780ca02ac8a582f10a62017c1788065015619d4095813705d6092209bc0d501be036c15392752d7e2edc5e3864b0cde071435297011e7644ba095c05f00ca016c055835b05d604dc8cf952d09aa13642c1812b030b035406d82a726a61ba209bc05f05d60bc4032805b06b602ac33a81372caa2edc298815d2646345209bd6550a62035406d867d0f6619bc325830d0e620a3c0af932328e61392055c05b06b6019405583af01be52c2055c2f100be019402d80ab0a82064ca9641258c9a06ba055c05f00ca01ac17883b880b70194175805f0156016c0d692210cba0494095c12b02b9049602f93cb035a036c15392070b621364a96405b8156016c03282f105d6017c8a58531176e09248a58c0b231e036c1538d2d26a621d433a864b038a19f43378f3b13d60c3410b86a5057d02ae03282eb00be02ac09281ad244205740c2812ba6ee0abc370840927510496032965505e214c420d80ab80ca016c33a965505e20bac02f80d501b60a9c3d993530cfa19bc32581ab2a062c1423c80ab233e1354a9640ab8a622edc05581a303524adc0ac864b0e0a0dc427283f72e6a389454e40ab98120c345db85310c2a03341a4836323b249241b88f691dda15fc5ec82270735016e03282f105d6017c02d8cd90156049495b89f10c060ebc28a80df0f350496055806500b60ebc02f86030a2a037c0ae82eb26460bc4326806501be0752055c06500b60ebc02f86030a2a037c78282f105d6518c33c866d042e5abc1579323015658ac3d4812521e627a40df41259e0a19242f48217098226546788cd1026e270473181011d2e3a82055c35702c629643d4405b85e21504175806515de0bc402f806b0a6248840d685ad09aa136480a85810af60634336867900b627c452c86112882192448393a90d0d016e03282f100be0a5c19a8b8f27de02ac095805b2a0619242a8406b89164982032c1250cf60f6c032812507da01ac1ad82f105d6017c23186770a2a16b441c8b07161e09ca231d2750a621214157441b855e0a6c02f82eb0dce1b8461c42bfa2422ab4821412587da0f6c1f982bf00d601941ad82f105d6017c337867509420abc9bb9543231e14c43708b0d1dca1a942d69273161e5ca4092827287e712d4b6242bf80ca017c1ed83ed075e0bac1ad84b519b201ac178937713e20fcc9cc82350ce60afa1f9c3db07da0ebc25a93771e0a0194b1f82eb05e227c415786e50dc2017c1ad8b0d19b201ac87989e907e658f4340827324e203d4a3c8081199e19aa1f9d437096a4ddc1ad82eb0cda0afe1399323249e49c488b9619057e039c08582fc857f345c6e58cfd1a8233ac6e280b1012909ce13982be87df0944a3843ed80d61d321edc06b2cd1077e0f189f08327160c2c0919c80d70fb433d83ed03261284157806506b60bc402f81df0a62179414d93770cde01ac14785ad24e6565c73a41df85d6064c15786e11e4e017a035c67d00d600f20c9c3ed0cf6017c178806507da0a9c0c9835b03be14c41ed864b0e0a16fc37484d50b590f6e33a83ec8227044c52741df87da017c1788065054e064cb62866f05d60d6caa1861506aa1b1c325867d07b658d424985b106122dac5db837103bd064e0c9811687db019417886c70c990f6e3828dea85fb3e4c1ec8f9084e709cc74942bf9a5e5b6468b42738216041473c41e3ab6a44041ed893c835716fc0d541df93de22d453e881113c9075641c874113e106be1d784d083570fb45e3801a826f04dc08080031d52088475241379c0a3bec1108f0281a70f941ec906280e319243a6406d8b8e5d2a032c0650cf6019403682f100be01c433780d3282e4ddc39c95430cfa085ca1b87bf037d034e038806d01a6017c28a96c50e99034e153806500e219bc03682f105d6017c26980d325b606aca558b6b0cea179cb62848b164e1ba40e286f1110624846038b3f244d034e02f806d00ca01c433782eb09a60a9c1b19249295621cc33a85e70cfa51e4b629437091657c45938d3d026e049406989f0824b0bc440e86210226341452440d381a6579c08483f280e3019403682f105d6017c33a864b0e0a01c415786e7053606bc038805f00ca0bc433a864b055e1b9c14d866f0b7e0d8c8ee8705126a13b2038c06505e201b403886750c9616fc02f87050a2a550c277861505d60d2406682a72d8a19bc33e86e9199211e4249803703c62dac10b812512462c0c0ea892f19a6194c5ee41d5927e1bdc9fc8c74824b2654678812507ca0f64831903903aa3f32092ccf11b0a40ec0ea8e2280e3019417882eb00be19d4325870500e23c9c157407180da017c17580650cea01c4aa182f10c9616fc38296c50cde19f426981e31992085c2d88037031e4b6c1b881252b3e330c54d41259c4a2a5c5498a6923522342038c05f08365802032c06d05e2017c038864d10720494338867f03be1454aa1806526ee27c410b851509de1f1c03b84430c21019602f806d03be145427782f100e2049433f8671160e01948f988390c9a27c43e3827312ca0afc1f28fd1045241a215fcfd9045241da139cd611b1208a467e406580be01b40ef85152a8613bc17880710c9a20e4092867f0ce20bac1b189f10f8e09cc10b8077006e487443b806484e719c43d641df85e201c44b1412580be) (ReplayFast.packedGroup 6 0x17b22fbc5f7173119761cd9699156d194e45885670ab22572310c6210ace1574557465188da557a194c32920d504f601c813c8c5f1bdc713462191aa156446c45ed8332236a2eacb53062e247a2e4c6970b8e56ca073c0e71a2d16e629083e88b0758242c188428b5b4b6416945838102084cbad457f871e5644357456b825e2d2c9de454199261c4c6314535a6464e1c0c4830a8a633384433450f86321d22273c4ef03a5135626a8111020e348a26acd4702123b72269c4b50941134675c8f2301fe3e12140d547050111d6074923f2cfd0fde23a83f6879f29ac1e744a192622be21f4d257036216c2155c0e105550f3e75b8f830216369a0ffc3e9079e07fa1f4d0c31b3e0f7486343cf87d20f3c6d043e18d963eb21ead5af07c243141ea90c287c30f3c1f090ce893b5864b948b392a8d04f609e94e6844b40bc7e082251c9904f6034807b027911d618a831916a1118e0978499083e154a212c0852b41106e24a95d287ef29e41898a8e87df43b486b83df1b550fb653b8a750d0a29ca13ec6e711cd09de13e827721860f8c867427da1aa09f486f43db9cae437c21a90ca86472dbc5dc832316590ee62b58534873731acab48c68824b0494651435b9b920fc46e98dbe866f36a486f83d921a90cd619a833718c10d5e3118f42866f0e241c68c32866b0e2c1c68c0e862330bc1cd4301a1ca417480090db0992434215fcc5f21150aae89e87448507041c784427f8bae4d6213ec3cd219509de1eb83d12189092686c90350ca2439a113d32324b20c2a0ffcda507a643420efcab5063a4aaa0ead23b1925070620f95fc835f014c73341938d0a32ca09bd5eb0a9d04ae09383372a35049664a856f1901031e6fa913100e332ac64f856f1911017e8e4836280b7016c02f406b846e19cc188405b85d6016ca269377009a01ec05380a500cb01f4a03405f92a6016eb83806500be016c9b4865d241a4da4129807480bf01ac33c867d00ca017c09291b300d619fc1d7805b035e1c0452d8019002e004c24a86472a064e5c14b86a11586117c03881a30352031c13b835e80e31c042e0828b00e209f497d957c824b27c4326805b113901ae09586750256019402d8a5b0b86004c00b805f22c607fc0358297178e1ba4380812480d7019402d812b14b6004c09b867b00d60d940d4806900320d7c8cb805f035e18cc33785e512724a943b897011bee2a72035c12b026e019402d867b00be06bc30a937f09de18cc8b1870103fe19bc0e0818f034601ac2f2826309da15b43b896792e02064c5f741c180b623f2092c531176e049432581c4826f019402d812b14b6458c0e0806500b607fc02f8bb70a6204dc0e281248383019402d812b14b6017c8b181ff0c9604de00b87050d3504ae09581370cee016c032805f23660ebc3b889f0826f016c032812b00be27c409b82ab0dce1b8414d94930d3504de02d806501be2edc29886770bd904ae02d82a905361b84373805b00be04dc09581af0d3504ae14b812b00ca016c02f864d0c8e17041af81a9202e24e40638b9c835f1c0439041ab9aae3c2209bc06500b6524a095c06500b6017ca4982b10552035437386e102561a6c36387208257016c03282a90dc21b9c15880d522f6524c02f81370e420fbc323812b1739064e35e8c04826f1b84373869a80cb5c1c032805b026e0d940d3806b0326017a09bc06500be04dc0d3805b00d6064e15486e70dc24ab209bc05f00b604dc13f836104f60aa403a86e70dc2175209bc05b05620aa40c9867f026e19cc180413780ca064c33f805b00be507c0d58359026e19f402d864d10720ebc980419380b60aa437086e70562019402f81af03260d920d7c05b22f6275c0d5c05b05620aa437086e700ca017c1b08193a5b64ab209bc5150b61019602d931300ca19dc09b407180e2170209bc06500b619fc1548297026e256447e41258c9604920c6d11b120237520c2c64311390196b838064810f1a940434137952a23f2038d3950515019602d807100be1c0439091c500ca0ac497c8903002600dc09b86470cfa19bc24e8423119904de15486e50dce4714aa1917b0e021a8457b82a905361b9c8bd870104aa04ac339885882571c043909305015223f2055c2250c5d01c603880650155049679d90b88157192c02d8a7e810f5c04860407180e2019402d82a915ea0aa4372805f0e0a3a8c309867d04aa19bcb1e86aa80e3016c158807100ca021c32585312d8a077a043c05f0e0a01c4032805b0a622edc09285bf22b2458c61c407180b601c40428083230201d41ae407180b60ac404382990dc20364032805b00be59fc055864b01b2122c61c84b5038201c2055c6e50dc2122c61c90f3096a1934561866f06be109449a83032a11021e02d82a880cb019413d805b010e020c8c0807506c1021e02d82b100ca016c13f827b0506021c971805f02560d849ea80ab09ce0aa2095c06500b609fc13d8283010e4b8c1ac832501570fcc4824065ae0e016c1af836502fe2ae4032834680d74b6c9014065a2f6016e03282f100be016c33b806b035a4f2c33d864d13e2467ca9684d90c22110c0b182a7188d01ae035867b00b501ae02d82f100d6118c17885c900b501ae178805b00ca19dc02f806b0a6219340ef405b80ca017c02d835b06aa02ac095914b231e302c09b867d0b62)))) (q (q (ReplayFast.packedGroup 6 0x12b4a0284a90aca11e423d906525ca521460942918652240c38a88930682452c135cc69173e1a2c6354227865201949b7867b052e4ddc08d866f12061c54446882106fe452c4968c0b0e1237944fb411b8652019433d837f26ee033414b914b1206598c5ae82270e1e016c44688210cde0c34a9697290bca046c25684a908f22e44641411b8d4a0e6c8978f3d0a36259a032c3292296240c08d85bf00ca0a549898707055e09acaef86350cf6330438a888d1042197450b426b8652452c08d806504d60a5415780d519823114a1c81eb213109ae1bf832900ca0a5415780cd0236452c48181fda96e11e49d140658236019433795df001a18d402d406582360ca48a58903120a016c34a8859055e033406a806503fa13bc31a840683fb216433d869506fe1c544468821142e501425484ad145a11ec2b28b0513e9046e33a866f0652452c481811b052a5c1c15780cd0cf62ffc2fb967503fa159462087151556224c1a0822b971a30dcb4d8c3c83fb1c544498341111a218c41084ad094e41ac36b8a75077229cc32a8a7682370ca48a5936f0cf62ffc33783292296240c27986e12cea08ac44983410902046c204902504d62bc4b05411b8e1a08ac44687cd142e0a4400696750bbe06b447e82a707ce057408d89cb062a41ac17f856503fa27fa240ca17001a016c5168559090218b440e87d68c5b146c8cf44f3acc6240c3378329001a0aa4387888d10420abc066805b2296285ca028a2d09e61c2c34b44f3acc61c3c4468a1711260d044318821204a13cc13587d70c5a129c18a86d71302263432a898e8e17146c93546978e1a1a46385865d95b218722fbc71511260d0444688630bee197463544f3a04a12b450784f31371161e9fa96a286530ca43e397070cde4bf48f88a1713ba23242858690873b5c1c2c343298f8e19ecb8389030cde0ca4495839c86531f1cb83832926ee0384a1e93530cea580c4818c990e22225c3f489dd132a2324ac78a54873b4bf448b43298f8e5c1c8f8867b052a240c3379675073a1a5c38385bf2bbe0b4c31a94512da61c4c86e83288d2f1f1cb83839d0cf619bcb3a91f112061a5cb0095f3244e1bcc52546978f8e0a54b83839d055e038406c867b0e1a19bcb3a91f1120632649a983ad244e57cc2908912875b179c33a864a873b1f1c1d1867b0e1a5c1c14a839d0e0e16fc4968b82873b1f1c1d1867b2e0e240c487848b0d2e13bc8f183ad073a222234bc48b0f8e0e8c1d6839d0cf619bcb3a970723e2240c34b851523c6222234bd5f30d2d245e4ee88c913e228142899584921f1c344ee88c9139627c4502872d127656123e3c90f26ee1f1c0668903132a23244d88a17063a159c37b850b0e1e223441084a70daa5c723e3c90f26ee0a5c38689032b5650f4070805b26a624ac33797430e160b4cb1087c692272c24af947c7944e265446487c709fe0c7455e490f8e1a19ec27149018a16389a271c90109c629f452188c9140a26c44e585690dee1cb491386151b5e04a431185c914a904ce28d8132920719bc09444e39202243c482805b12061cb4aa184e3116e29f450b850b281d240e45b8b6315e6243453d86f7063a142c0688902921f2404245890500b60e8ca93490194ae242c48049078e1e2234410890692171cb44e549079c4e250ca168c1c920b19bc0064065a44645c48fd918500c9240e8d69659111a208439686d5094e2d8a480ca7d119228144d88a2709fe15a48d248f79192289c4e587c709fe1ef23e3c8c90aba28b2316c7c70c5a41aa479c6f51cfd18b6a87862c91df45041db458b80f6162a473cbf10b61238e01a91710b61236618d92a091af30cc648840d1969233614b830f2eb6554a2efcb210252177c38788930682409413581290bbe2af418a83e691231ea4b2a48778a2241aa39fc0cf0e7d21a6530805a8faf284c4e389ad0dee1f5a40ecb6b1812207409488691462263450789a9062a5452434c86912f226244c18987131e0a4c23e850327cd21a637981290dd60c5441e922510c22244967481d825227144e189b7137e26f42dd88768faf1cb451a89910a0654da279c72d13061f5c509448182522dac37588cd09e612044ce89f3130227fc149881d062a455a279ca1f131a283c2798315157912065b58b210dd6120443489ad132e3b5c4d04869903a0a4c46b831510d1235e4c889852822263a434c1290dd62af48ab84f3144112065088983133e282450385bb081a120443448cd938a270c4db89c7137226f44dd840d09e64d12458c3e51b11220e7a189d0876f0edc15748778d0a1034236957a90eb11b4288932e90e721cc4af855b128121ce2b4855d1849216631a90f2908b550c108426b938e26fc4e289c304d626da40ec47d2c95204674881f28fb70e3c9f247d7862a47da3e3c1290e5a1ca4a3b8b5e890723cc241474181c2566209ed4e7027a5aba18bc741123a0c5c5a840d39b0a034c4d545858aba211219ac3350b09160e65885828f7f34044aa80028f5b19f4186479ba92e526a3b8c80b0b611d2608581011f165634794474186360c4c4854731854e24b2389c66b0b51178683e8d8720da17847f38e391a3d1bc60118d328d7b0e74b3f46a19d2e3a5234ed14129a11a6e2d993548d2f1bac91286f32bf22ef45fe943b19451a1e1fe84b68cd7515c1f445ed833e) (q (ReplayFast.packedGroup 6 0x21da095c37f025a59d483584ef25525a7a036c28500c25cac0da806d26ee19cc06688c91d7e0cbc029899480db175409682850d220a54155812b16da489c83586f32d3e0abc03680cd192a328c2568b7282571754096868b06fe1a449c284ef02550aae4b4890d0a223e52142c5d50d220aac14285690ab62584246851506fe0e2ca0c9328850b04b4345837f0716580414293770db25884a2c922703f21bd492a8e1119090a16b0086eb2cea1b3491386d90d9e1bd492a8b67050a3212155c6970d221754096868b06fe0e2c3b393770db2233410782ab13e11d9eb0086d916da1c2e79292268db31234a0c89f08d9b24344ab872d2a791a462ea812d116e1a2c1c78a168a2b04b428a897327a21bd44ab45d58d22018438685d52b560c6c189890c8bab018438695ab0d2201842ea4691940a1a443118061001a19b452a469180c21a4434bc56911911a4638689b117b656ac485468b8dd61d9c36686cb27ed0f862868d3907160f8231cc0cd0b5518b61e98dfa8b9f173c6f345158a2a50fa100c295040106560c481948b931cbca3b426b8b9609aa2c6c6390b910de637183788a834d849c9414f8636053a256c563255d129e27a966e8723159c70a436d849a43ba18fc09b0b1906566fe97208317094ca67415d8e5a4bfa099c1670fa1018625680650316016c0998b1300c25c1c0328a43142e142c3168a048267018402d97070dd657cc0ae86970e2222340ca813312862b8c5ad4133832a0184099815d2e0e016c34b8711112a212c44695f30dd60c7c288836d221a066c464436d92ea2b8c5bc431f92d22b8c5b74195940a0184099970700b6057434b8711112a212c0ca88f9165a58c459d419580c2336c030813302ba5c1c02d869700ca1c4444a884b06da12b433982f511260d04446884f2be6086c1a48a3907221e9c9589535221a116c0ca819b12e6528c18f809929a50e469bb80cd0ce625d4348819b163d0db6af98c3512da32ec43a8ca082bb018409995f32e0e12b410d80650c5e057434582f50ce607e42a08b1118623104608850b128630f437b915f226e3854483956d226a16dc7679151111a15b41b6847f094e0e4461b8863048e102c5994695802200643b241338cf212b2030ca0500ca12b402d818b2e0e1c340998a6100c21506a888a1689c73d540af4061895a016c032818b026619e4339870d2e0e29845988c3525ae318c37b80610aca0334455854118fe20dc385413380b65c1c256862f026619cc290945d0ee2138caac86950d2f598c58592468d2b1bac388888d0d2a4f441bf960111ed1a5664d897327922dda099c62f00b65c1c45b815d26ee03340998a168d174ddc8bd829726920d54345413382661b3436786f70afe2c42099c711111a20842d59747071e30744a181332ada309a0aeca17116e0574588894316b61bdc28587bc82bb22dc1c78bff226901860d69707055e5a240ae86e70dc21b9490a8061264609cc147952d0c8a24d4910469180b6122c28b8a4d288e0dfc25b468b846e1b641874655802e03543b244f38c8a1012271c05b0a425174070917b055600640f382092b7e0d5411b44adae0e12b4094866d2d0618ba256c4ad0e1a13cc32a805b16262c2c271924726ee0334b4f870f111a197451c8a270d162c4453389428d1757cc4648789063a014c0cd81508cbb2b4453288e514ce2b0232ac4f30c5e285c51c8f43140918be0328a428c5b3d0c71386f7165913ce386805b09e6019450b8a43140a26c4285862e8bbf0e3c3e544ad895a1c342ef805b1626138caf99377019a28e44ca8a05119214440cd831d0f1517de6aa83c28bbf12b4386805b09e721a4290945d0556138c14c917b2e8a495ca358ee104162064b8f9548895b01946d7966300ca290c50b8901140912a6076847b11e5129e4b08c9328aa309a196c32d0d9112069d0956e881334b461643e789fe5ab21d6c085238d0ca60f582e885ff50749be938506e61daa148c17d05bd09ae14f8ce8845743dcbb882de844f144cac141fd8ac24e02095c90b20d5046e842908907b23632057c6cb2a5d019633e832922961c344818065052e45ec9bb936f0cea02bc2f3867b025618d402d88331982016c38a88930682223441081fd15b2046a0fecb9f18d62adc6088c8717bd04ae194806526de02bc33d866f061a1c3433a914b12060eb409584ef233e240c194914b00ca4dbc3868675015e19bc33d83ad02560a5c419829722f6161c9b786750eee452c62282271d0904ae9bb917b0256285c38682eb2cc61c3c4468821061a18b4348412ba2f64ddc14b870d10661c54449834104d61c544498341111a208408d85650256310208dc61d0e12046a095c22b1555046e066861d172a0b2ca4240af865201949b79377052e452c08d812b09de02bc38391412996330431a964882570194194811b0cde0c341bf936f0cea4ddc06a80cd2296240c0fe86350cf650e4b248b5d015e04ac0d6952d0a363b94b9492470dbe1c3c5c8888d0b26515c410963d0f5251049108f5500ee320c2568ab683fb1c34194806502360dfc9bb80cd052e452c481805b03fa20ca08dc3290cea452c5ff811a844f07440fc850b221231a47678c6a815f0ca45ae866f015d046e1bf832900ca4ddc066917b26de1ddc481867b02365c1c38a888d104219bc11383990522) (ReplayFast.packedGroup 6 0xf3a196d10f065a0132242d72507db27844cd89e3141a03b427a8f2883e701340d2c0a50b61039e07381af034a58e4323805b05e607cc1f682af053603e4323963907da0abc14d86e726ee11bc0e284a30a52121434f44a3a3260ebc221843d02c6539c2d3854c87db0a9c06f83ed188d07ce323805b05e607cc9bb82af053603e4251867f075e464c3df44a3850e1e220f9c05b2e4a037c1d7867f2df61e220d2c0e7035e06943e884a2834b595402d87d7034a4ddc567833f0ce619fc35297010ff506963e887d72caa016c1539725034a1f44b2a867f0c8e27b450687fd0705069632381532cee06945f0852903e52076b9a9523046d069633f8673034a1a94b809387159e0cfc3fdca0d21991f46a2687d08faf016c14387d7055e0a6c07c87888faf016c14397250f132a7432389ed133627344f187fd04d2585a1f6c71b0389039e0d789f108de0fb4b1c864700b61e243fd9377067e039c3eb83368ff711bc323805b05e6464c0da943d01f209ca3c4d6390c8e18f626981c487db016c0d7864707da4ddc31e9215009a012c03e807b014a003c19e813507de2b3c398ce09116918f60d789f10947191c30844978faa0d340828d8888df1fec3fe8a4687df09dc3b88f6687db191c1d4d44d0e9908764d280ed1435085e054828c83e70cfc56790e5218e3f1c9f98da4835f19d40d7963900b60bcc1d4849709de1c7438d867d0cf6452c605918f03e603e49b7866f0d4a1cc49bb833f042e08741f683ef166a2eac1de89b120260ae479943eda5fa0e6c1f68a55094611ec3c48a04875319f433781af092e016c17987e30e3a13bc1d4805b0d4a58e41bf937718b60cfc10b821d08de0fbc7b38b352ea62eac0688ec488df0e6c31e8a5508f6128a10ec33f050e1a94b808acf12fe3f2c81b821d20c10ea6b1c805b0a460ea40da93772e561efc23794948fc719ec1f947db80f64c9a3ebcf6701a25d4a31ec39b2cea23ec52a8e7d0ace4a02251c8eb1441125e0d796391bba59a20d7c05b05e618f40d7871d092d06be33a866f00b606bc31e965526ee1f441b884a28c7b06bc02d82f30c7a1c7439c47cf867e1f3a31ec1af097e18f23e7c1ff1ece2cd4ba98bab077a03442848ec089471a9419f9701159e439c75d90cd094627823e6ce251dcd18f602d867d05e61ce431e828726ee0cfc33782af2a860a6c10b80f90f9e1f5c5f087cd242a389477383d48faf16c493783e88f9f1a9419f9701159e314487341af80b60bcc33781af01be125c30a871d0c7a19f4352944d06e25c043e7830d17c20cfc56790e6835f19bca26805b05e61f5c38e867b0cea19f414386a51d7e1844b808a9d116a27b40d789de8faf1f6ca26805b05e60dc433e937b0c7a1854337805b0fad1f6e02d82f326f618f4337944d06e219f430a805b0f9f16c40c787ce8faf5cac3e747d1a42a55e402647cfae021f3a29ccd1516fa37fc4a281990a711f3e4f689cd0fca25fa3e6c1b51a291f2e4cc80ed13a51f1e7478d4d02023b7a3dfc9e5133627344da87df13c51dae675876b07b2228a349c69308d211ac56646938d262a9a343c3ff0d0d160e36f85828f7b118430947a79fda115c7fa478f931609a451f46b58d6a3e4c7ce86b71ed91e2e104826a8f131594b5447718f7e228c1e6876b9c363d1c70d8e0f1d051d9e45d856f11791b36366836085cb1c2417247418ce214521adc35b222d0a4614883608e6b1e543229311050e1b6218dc9db0636231a37ac0d90e811b6635286d885c31c1c17046d99bea420226ec29509ba100a367c6ed2dc51b3694c835e8d371cb453d4697a2aa1a0232ec6410e41177e0018e9704523a7a148c2910b9d0b9615082e4884f519c21345d581ba4edc25e45cfa31a597a09bd633026d160e37186e72a65157e37685650fb514fe1d7861089f711ec37c86da89ef177c29f43118622329c4a48c02895b2744a0289d485c3571405c82e0895719fc03644a984125b3223fc6f51e910e1e1c381ad835a04a43369683035b018433f819100b61c3423f81ad10d22ecca968a8d0ada285c4d884a9144d11fe338819100b62c4c23f888d03220c3450b8a39132a272c2af95e288ff1c5438886f708fd0af615e967c886710cc61b447f965a4a7428684f716064bdc59243878ce200320c8c1910d22003215ec20f2ccd06462e981910b9e5a520efc20f03b90646036867f095a1a5c255805b00da1bb438893d1111a0dfc464819125ee594c066865d057a28e20c8c711111a218c9e885b722a600bc46487290c9e1c342ea873326e229f445c81df063a0a5c9bb838709f62b442c1847908fe091c0c891368d2f1bdc4d846918ce201b22ead227293a2534add8c5c8b9f19dc03644ad80b601b433884ab0e52145425686cf0dee23e484a87cf163114561cf95310a42506477185b110d647cc22244ad895a57b446444ad8e5258bc91344ab80da19c4528443399463d0c632432f8e5628b2155c2a30b9d01b60328a4300da01849254285852a0abc070943d09161c24a7b4151ac021a6ca28412b871e12aa057c6eb0fc21f8c057886680db281414295f300c217543488285052a04b4375868b2e560dfc036812b26ee50f406682ab065e58840ee92270e6a41ac0fc86f30f1e5a7c0a887410866555c65f432f825a4e1427792fd20d50aae4b489730e52))) (q (ReplayFast.packedGroup 6 0xf54868948706d21cfa1d8d0e5021a3ae21cec13b0a3e0134025807b25650de6026804b289a01ec00780f506970d2c07f81071d690d2e738810d1e3d0b068728111021a041c6d48eb92e663c8a0a2c91b033605145da42bb8c761c74026905d014a04347b1428d81be19b41ce825c84bf0c3410a425d835a0032124cd931b3214f469b41d583aa31fa0f9c40907a20fac6a541af835e0aeca8041c1886a459c26541af889210b444d413d879a36f209dc0f901f6003c03d80448273020409d41159a2a37fc08a8d4f021a347208acdff19fe340a073c71d007a190431f863b05e20a9c09c80e723f60ff403e81f50066488c01f80cd07965dbc5709387124e04bc50c811f181204f419781c12ba2285ca01946f10521df408c811506961f2a073c139054e1c7438c803d0c7e18ec0f980e7023e06ba0f9c139054e1c7417881f32cf616c20f9c2a70e3a1c6401e863f0c76039a0e0c4f509f2282a09eca1b13ea281c50f8a1d14461414476413982725c94153871d0e3200f4320863b05e20f2c09e91fb07fa48dc03e976f03ea2864302833f2ac257447bf8a3114364b44869413d867e190431f863b03e6070409e956103ff13547c0413d867e0564a3f81af0cfe19c43528fcf2ac20a047db813d1436141450341c18c7618fc32081f30b6204fc0c7815903820cfc30a840316b210f433886a503fe0924ab085e121b6439c6d290d1101e4002124c33f2e6a07d471282391dce436c12490351b4a3f1c7298097231107fe51384f50736260c50987e513a107ce14381c18cfe06be5ac8402827b0cfc27a839b2ea64b44875413b80f60a3209cccb112625c94153871d0e3200f431f863b05e20cfc073918523f6485491b8fab00fa1b8c03582110b62181409c8bab06463b9c27c8e24827323ec7bf81392aaa3344a0581071ebd04e634d88db1576129c55840e7996224c42018b59160219c42e8403d80b60bcc073813b007a04e48a58633038104e602d82f3007a039c09c813d21e64d2a09ec71d1db104e609d80e7055e43cc09d803d055e0a6c07c86e70fa24ddc02d82f301ce1bfc38e81390c0619fc33896fb0886572409e8acf0582153209cc05b05e61c7409d803d055e0a6c07c87d126ee04e416081ff2ec65d4c251838d1b661d2475e403d80b60bcc073803d0e3a43cc0d741c18dfe1ce4a488c5b03de097cabb4139867e2b3c2a6403d8276039c121813b26ee016c17980e723461bfc31981af0dce1b9414c829b007a06d409c9215009a58e403e807b014e12ec0f7806b026a56a45f088450d06306c71288d111aa238446e92b911b504e602d803d036a06bc14d80f9027614e402d81b526ee4df427e8138807b07cc0d786e700b60bcc07386ff007a51c464685b0807b016c17981af027651749bb829b05321b9437380e70c66097401e91a307d24e84ad4403d8ce2239c38983af007a070400d425da8ba18cc33f825c835f04ec157413d867e128c3e6854c8277016c17980e7054e06bc09d871d289a036c06f86ff18ae1ba48a383b10e9904ee02d82f301ce1bfc38f805b05e6039c0d79725054e0ecc09d80df027904ee319805b02765cd466b85fd06f2377c3df43798dfe1ba406f8c47079e16c42d4815906f211121e7c05b234616c42d4815302b24d1cb3b82370d2d04ee06f86ff188e016c09d89e707da54ec3df413b81be1bfc623813b0b6216a492b8c5702b21ef42c986e90a8a111209dc0df02750ece0d780df00b60bcc07386ff054e18cc623944d06e206bc073805b05e6468c143867f01be1bfc1538633076506be02d82f301ce06bc38e83cf09a60ea2204cf8707be35221f7c6b514a90f3e3f195de835f016c17980e70dfe1c7c02d82f301ce0a9cb9281af0dfe50f407093970dd20b4c31483cf287a03849cb86e909661e221e7d1a3289a016c1e78a6b0b120fbc0ee8ae92e6a083cb5a8c1887df06d4567833f09aa438a1e7c05b0e2506be02d82f301ce0a9c0d7413d8c661bfc09e43b3988e1212196c085250906be31986ff13e204f6623878882771bfc62383ec82732b3c19f83ce81cf016c17980e7035e0cb409c86772caa037c33c8ed9287a19b478293770a4604ec09e435b87e20f5c6d04281931226144bc897d0fbe25ea09dc0df0276058c44880390c0a102209dd47f27d20a0209cc32d13e2016c179813b289a4854026963926ee01f403d80a509764de419e81390e3a0fba09dc05b05e60ecc38e853f065a27c407381af0d3e184425786790cee4ddc02d8611286e336409d95fd0cda127209dc1b5027616243b5835b0ecf1d9c4b4469f89a618421d9c05b0a7e06d419689f105e6039c0d783b326ee12e424880f909fb128c68a43b3854e03841b886770766450438c81c489470cfc25184fd175514fe02d82f301ce0cb429189f1035e0dc492b83e9038a01fc38c853f27062bea29fc2a701c2450433b83b2865b06bc073832d00b60bcc33b83af0fa227c41b8871d0a7d0cb64f880e700b61a7c9bb87cf009a029490a96390096003c03d813500fa0cf417987710e3a0cb23b8c7711ece0f523e7c9f100b60bcc07381af0f9e1c7433b853e8f9f1a7c4f880e7035e016c9bb8677075e1f3a34fc05b05e627c40d784a1289a1a7c4f881af09421e26a2683708d3f1c74308454da472128e686810f0206348a1e7c1b50b12) (q (ReplayFast.packedGroup 6 0xd2c1f682cd058608f4a5d87a3242e1d6c3e081f11ca6043400141e583c206f490a944d07fe0c040f0944d07fe06f4067813b056648540f2823d29761e8c3d592170eb61ffc3e081f11ca6393c7288e4d22ba112ca4184c124bd07c604c82292596066413641e583c20ffc1e581bd019e04ec0a280e7242a07940f88225048610d411142439ffe436c16681071e3908968638ffb020e0b3478c42238052026488a8763027a206c69290c683e3090c8ae41e59ffa434416681071e3504f63b1881b0eba1fc43fc8369099604f41ca85e90d623ee20f0c1bd0276039c0f081e507621004a2641e5828a04ec17580e7019e06f409d81e1242a0f6c0f284ef0e2a22344278863044628144ee9215037a033c13184450cfe19ec205878f0ce229444ca9409281a487a0f2c263031e280c1b186770cfe4c420f0c12d14ad06f68eb813b028a039c17581bd025a063c4ed819f0b6228da0ded63907fa475c067813b0566051490a8fc91cae07940de8d35047a07820f2c2c12009033e09d82b3028a033c0f880352c720ff402283cb014e089482e905b20be416416282d1059a043422591411fca3a9c2f780b924be006c26081bb03c907c606781f1230a029c022827721b60434759427784ee051409d834b059a0b0c1f681bd003a485413d80031d6253a475a427b821a394c21a83b30eba531a13bd0c7021a3aba0f8c0cf242a38d482b905d20b653a482c40cf83e20ffc8eb8145027648540678fc91f8a38847d88fc31f82461421a83d51d32531c166875d1f421fe42f784ca83e3475c90a910f289a0134025905b1c6a415c753807b001e10d407f94c71dfe1d7407b87f909821dcc82c40cfa3ae051409d80e707fe033c86f90c5219e416c09685d7230a3acc07f8f1d059a3ffc2f78a412bbe2922067c3ff0796475c0a2813b242a026c067827704f6461471a905720b200a42eb843506d24d641ca85e90bde1fc47f2875d059a4fd40f8931c84f7039c5c140cf831e432c86a905f1cae0f6c0178369230a3ae42688149298e0b343f98759200a033c39b427782760bac0a24243859a38aa09dc14501ce063c179813b06c5089682e81071dfd07c6a059415079d04ee90a818f230a029c022800f02760d2c1f49323261638242d78f7f117d04ee0a280e7230a0bcc15786e10dce029c022803526ee486c02d9215031e0ffc39c90f32e6e03fc09d87952e0a09ec07281f1044a39340a48163115907c60a280e705e6016c8c2921b055e0ffc87980a7008a00d439c973701fe04ec90a818f03e2090cb238e4f02c60524460413b87fe48540c78f231cae437c09d8b0f02c6052428d926921d1090e1b481f10bde3e8471597391ffd07c60c78cb3035a175c710814902c625ba0a2d215031e3904046814523ae4224841802b086a07c493d8eab298e1d743b187f90fe2206c121804d009601ec053800f2c4a0a0a121c3cb07fe423c8428369093907c684492151c82475c8418435289a00cc1ff8045211e4214053836920921ae409e88170fe253e47dd4145a11604340838eab1e12488c98991e081cf4854073814504ee422c0868eab289a497c1218724828b039c13f9089242a029cb128e411f76475c841931d086a1d743f88145289a0ffc847908506d253e20a2c0e723ae420c13f9089242a029cb12818f06ba01ec03e8e4124f60e743818283002a003c150918d018a030402581f1110a056c293865d252e0512141c0f70982482c842427f81ce48547208fbb008a00d401990831d560434845948f2112423c84283692e7109de141908a848719a48458e412112420ca74908481cf0bb413f827701ce185412142819e3203fc757427f85760e7407382770c2a475c37f85e9242a063c5f9944d006647ec8c2851f0a4a01f487982810c1e171c2e59397017653043bc823704fe0f3a140c61517e61bfc2f49215031e5cd4a3881ef046e0f3c8a3917519624f5c13fc3630502502c1129033206209fc71642bb84ee1854073828b8dfe1c7a13bc0e70bd24854145863b0e3a0de4a26804d0696029c16682c3087a043415d8e5304ee3f1a21ec0031d4e09dc74c42c3a002043474e428b81ce17a490a8e571f920a2c82f822904ee401416082c321a90b0687282c1020e0b3479142c3a42a395c8eb90df1f6a432a145c18f230a134475c810d21ca0bb41ce4277837a34d49e240e7831e09dc073871d0e36475c176839d090a1f441e5851f051600cc8fd918501aa1ecc03e81f500fe18142a8976f058610f487090eb0b36112221ec43d1f623f9482b947d20b110f69608ef1087a0872161d0051f92432c86a947d21d90a2e0c7828b055e134439c82c30892067c4ee449d89960e5430b813c890b48540b19703289911265189647145d10f6801859b1ffd039e17680e686033f147e18e211f8253a47e340e784ee48540c783e92e6647ec8c2807d03ea286407387010e3218141608f7f0602041c78e8ef11dfe132478d40e784ee48541f48a1901be47ecb99871f01ce102627484e50926460a1f4c18f06964c8c0ad427787d248540c784090e3a1c6c8eb85270a3a5134026804b00fa01ec008800f04ee07c407b803d05d20a74baa873088130fa40c785b087db3f1c0868e9887d3063c145972a87ab3a6407f8ee8879f3f147d38fc31c423ba47e08fa3281638ba1d9c7f1218e) (ReplayFast.packedGroup 6 0x1304263834a8373027c71480a51eb6531c74d808900f6015c194813f028614cc099c8431e9500b60528f5b013e38a41d98ff1011210d40158d25102e20543fc87f10eb65bcca43802d00ae3bbc24f8e9b027e06e2000c04f1fda0c7c71481cb073a3fac7f88435014e3f8c1d980011ff2481440a875b06f100067f8844b086a04cc7f483b301120004a3294570b2a130423891650ee504ce0528f5b014e3f8c70e875906f100067f8843506d2112c1d9853302663d2c2a48fef0f1a1304000413380563fc421a80a51eb6029c7f183b30112050c44f81330fe608fc05680b1093e3fa474d826d0066038a1ced1d7039500060528f5b1fe2112c1d9808900f61814a2b85950a6611c440a8781100a1d6c1948ced298e00047f78e9b0a920e749478f4b1d9a04820e5c31f1c523fc47f6804f00fe01f41d88f5b27aa072c1e3cfe31f3e10f4920911483973fb47f881cb0856013c18f8e291fe210bc7f784351fd60dcc13f8f4b2e524d1c03f807d1fda0ec47ad93d51fc6112c9f484d909b61ba4777866302de51d47fc43b1831e088a194c08900f6531c02b8ced078d0c7e027809f0142088a180c4db020a3bba111cf5b0652359a027c04f04073fb4065c07b00fa01fc7f88ff50b363d6c7908e29014a359c00f80a91fc60ecc0658fef044611b41018ff904823d641e78fe2844701ec03e807f1fe2166c7ad8f211c5202a47f183cf00f601f403f8ff10b363d6c7908e29014a359c94181cb0eb9032e7f8859b1eb602a47f1807b00fa01fc7908e29014a359c22683b306de10bc1e7935d0eba1d643fc87eb2dde15bc207404f9fea3fb40658e29009e3d6c05280c907aa3fba064c0a51ace007c0648ff1089a0ecc93b820381523f8c0528ff100fe10ac21a82631fd63f841b984230c9e080c3d881cb8ea610f2027c0c91fe211341d9808900fe05b4111804f23ce204c0e5920f08e2359c215842f086a029c7f78feb07623f8a111c0c91fe211341d981cb1ace029c7f1823f04763fa47f08223102e20543fc88050eb60c047f7836f085e5bbc554840f099a3d2c2998eef060a474a180cff106f2098e2158435261a0dcc7f5422387663fc4044847108ee5084215842f0d623fdc21f8fee839700fc0e0c18f00f64c4c17e40c99fe211341d980891ff210447f180a9014e3d6c6b381c11fde0dbc21784710192205c40a831f100a098a0e0cff908223f8c0538d6701523d6c1d98ff100f6088c0e08899102620fc0e58de10216130418041c188223f8c0548f5b02da029c6b38ff1089a0ecc044807f0d1207047f5831f102e21042388577085614cca3c431f876601ec3fc845922d21304777810b0601088e6b38f5b02da3fe47f8844d0766022403d831f009e482435988130ff23fdc088847102163fcc2158e9b044600ec25a8373248910467f883b304821adc8d5831f102e3d6c3a980a50879032e7f68ff507663fc405180a11fc63d6c06584111ff2090435b831e88233fd47f7809f1ace3fc4208843d9ace1bc47cf44119fe211341d980890e9e1d5c3fa881b24fe11dc2f486b12edd032e0508f5b02da028c7f18ff1089a0ecc04480cb0e9e1d5c3a987f510364b74208847123563f841b3842b261a3fe2065c0a11eb605b40518fe31fe211341d98089019611c423b9421235610ac3588ff71ff210fc7f0823b25ba10f43fc8410887f4c34a8c85ff28cd10f60518fe3011201fc1b491e71fd6483c1d8441187663fc40518fe323563fe4226808908ee1ac404f8d6710f217a4bb740cb81423d6c7f8881710261fe4065804e87db1304b1940cb81463f8c04f8d671fe201fc120823b1ff23f8433380cb084600641b382e310f217a443640cb813e359c7f8843f01950fa640b83db8ea6346a065c0cb1fd50f566b3801f1fe211341d9842f24ed0f3e1148f9e878f3a6c1ce8fee87670f2c7f888cb1fda0f34b1c8fea87630dcc98684231fc2193c101c2031f3d0e7609f81431e9602eca6b4379a22a3e7a1a5d48d1ddd0ca66f0810b09b64a3c74d42239ace3d6c6f0810b1d36523426082231fd90c06a468e9a85fb3d6c6b38de10216478474d42e785e23d1402d42c58ce20c32161c12f052e3c4455942c1a8d20b9a15dc7770ca9083e104820f04590a866eb805a850742fc48c8f168503423484284c3211509fe2a4971084f7063c24b87d5020a36a213bc5df0d4104ee09d827707be0f5c6a642779f1e0fc46a5426da2ee0cca131c68d0821090e299858884474bcc1e3909d0bea3faa0f8c2eb22f507968d991a1007a561a0f0c2ed007906f637f93bf0c6e00f439041458f1e276209ec6e70dbe0ca209dc2fd1aa1039e9218c6c819f03dcb3280f48133016c1794003a42a051409d82b3019e02640f081e503e20ffc025800f000603fc0738e211c060b349278e2b1caa393c11e822502da115c8ed40e78006078490a81450276033c0f281f107fe012c00e800f291e01ec0de80990566039c0a48223059a03dc26082431f8a3f047e18435027a4b9a121c229299a1d7490b82251ffe3ff49058ffa844b08f4a5d4223828a033c0f081e5242a04ec0f883ff0096000c07f801d037a0264073828107aa3c6c78e94cd086a04f2001c1e1242a051409d80cf03ca07c41ff804b003a06f404c80e700063a647578eb3045210d498e8eb1027b0f3409e41f18566))))) (q (q (q (ReplayFast.packedGroup 6 0x28402c8ff0814300246b3800101273fcc0868079a3f63a6a02cc09b2c6613040c191d706863fb47f58ff50f4e0f443b9859b0ff2205ca10889908e23f8c359842d1ff21d1c7f7404f8012359c000804f1d3604347f9930923ae3fac7a58e9b0282493c7fa805907963fc43d3809b0b36028c90a8e2880b30004026404f8012359c00091fa80130aa414a8008800b3f841228004805b0844171821b1ff2015412691f480130024714803f031e04447f982231fea05b40858e9b1bc2024c17e925926465c940408f4b09823fb43d3814311963d2c7f48ff5005a3fac01d829729c23e7c1b3837324620f0c7f78fe10fee14f493388050c9e104a016cfe9003e000497987f70ff21d6c9048055047e093410d8fe31ff21b0c14440098dca1b8401f818f02223fcc1118ff502da042c74d8de10172024c01b804f0312060c7a582952e4a002466484b50a2e50d44f840098f4e3fb42608fe9010200dc09f8009039a006c1b388cb07861fe4904823f1fc64f6c1178671042500267f68fe123d65de400487f911960f0a002c2f90ae6048a000c07b000200b40028e29013e013e14a82fc800b00147fa802d1eb63fc42cd844d0766022402c8471102a1d6c027826500ad013e03c8e9b005a3d6c027807b027e050c09940599fe210d402c8fea80f33fc40028ff5005a3d6c2cd844d07660224013814901463fac02c916100ad01660278ff100fe10ac21794791fdd00b60028ff5000201fc03d807d1e4202a47148fe300f23a6c050878300b2086c110802d1fc23d2c0b981cd0422051c058927c80b302843ae807b00fa01fc7908e29014a359c00f804f1fe2022498e935d00b23fac7f7842b28f1028603c8e9b00f601f403f8f211c5202946b380051fea00041d987f902023bbc061954b09823fb406596ef014101e602780051fea20647a5817300f601f403f8f211c5202946b3801f01523f8c7f880051fea11341d980891f3e346c45382290ea2090411d875b1ff23f849ae805904c63fba027c00500021b9c299854f0002013c09f87da809f001410180791eb602940278e29000a3fd41ea8fed014303247f74079809e38a47f880051fea113400083b3011201ec0c7859b01423fa403c8eef01463fac07f8e9b1bc2041c1838ff2814710d48b092e6814300147fa8ff101421e941a68fe3014e0702050c0051fea05b47f8859b089a1e4441f8576809f3fc40028ff5089a0004044807b014602847f18f5b0b3605b402780791fd20d3411f87a50f2220fc89f857507da3d2a03cc0c327b9013e050809f1bc100160d48079019e3d6c000807b013e38a416a804f1fd63fc404f8e2900f2000400280cf1eb609fc97387590efe056c3f7830328ae3bbca138f4a82b7029c7f18079000200140678f5b0dca1b8403d8fe906ba0d3448a912904563bbc07688e880f3013c7f580cf1eb60ecc7f8813f02b63d2c0d480a7013e3f8c714802b086a4b9c3b1881b240a3fe41368fe9047e01e444f415b835204fc0278feb000200140678f5b04fe0ecc7f88089014e027c7f18e29005610d4973802d0ebe1d843b187970f86206c9028ff904da3fa41a6823f034209c423392ba809f000400280cf1eb609fc7f880890372359c053809f1fc638a40e58ff31fda112c180804f060e3a6c0ad8027005a01543ac8e1d109a3fa412083331ff10c1e1fd944c809f033c7ad81b91ace027c71481cb1fe60c041fd80a7000a00041d983070fde013a183cfe31eb63fa41ae928a8603000403d813f05ab050c9938f4a84ff05ac0b48fe90fde3bba132c0291f3d072e0678f5b000a000437286e100f6041c8948eee837300fc0d4c0cf000a000437286e100f644a46f040cf800a000437286e100fe01ec0528d6722524fa4457402d80021b9437086e700fa086c110802c800b033c7f680051fd6027c714802b1fe210d426087730fee20143ad81b8819f13040028feb1fe2359c7f680bd804a0da445040059fe2001403cc44b1fd900b61838fe0800b00140168ff309b6013e77791d7000201ec03e8d670446040474d80bd007612d407181a9052e0a5419e402d800a13bc00086e10dce13a400086e10dce0b540618c38800b000403f807d1fd200b471480051eb602949ea8d671fc608fc0278ff300f205c40ba8f4b019e3bba0b3c42b078d033e08793231d360a7498f40799ace007c1d980890ed1013e7f4807f00fa00147ad93d51fc608fc0168e29014a359c00f83b30112136c77781750ed100167f480051ace00d402791d71fe5013e0028d67014e3f8c11f84c100020ecc7f8807b021a041c74d8eef23c23fb4a3483670bed00b604f80a11ace3d6c002c301005900060008ff3000a359c0278e29014204447ad404f819e01fc027807d00f23d6c9ea80051fe20f1c7f640cf809e3fc4215842f086a3fbc7f583732e523b4c0028d6700023fcc457810f1d3600ec06780b925b1033e03d803b0172033a03cc0051ace0004016c1111fe500167f6809f1c5202947ad80a71fc600047f9804f1fe202240168feb006a0014215842f1fde0dcc9a397291da609fc2998f4b0286059c03c8121015a02cca7b8eef09c25dc203cc44b0b3a1e1c3c2877f103601e43c8922b04ca0682002cff1089602947ad809f1c5200047f9804f076601ec6928817102a1fe4402875b298e3a6c0dc80050786) (ReplayFast.packedGroup 6 0x4dc2c4402b8692359c04b80390002110c7cf87a9051e08cc013cfe323de3f8200fc00500123d6c0ac8e9b0016359c0878ff3012e05547a58fed089600042d38ff502e6007c7f5803908860a3c034843d1fc608cc3a992dd1fc1007e00280091eb605547a581591d36002c6b3810f1fe6169c7fa81730b2a0404777817d0042232c0588fed06d2025c22580410ed249dc9d38757047210b499e881b1e423fbc23b845f0d123fe2005d215000b002c7f5800500ae359c4578eef02023a6c25a810900123d6c013817b1e9602cc0bf8fe903023fd400f804f02ca020c714809119c63fb446584cd00563fbc1b9802d07f22be45f385e327224f8c32782051fc2199c7fc95a5049a2ff43ba8beb17be17cc2f882b50a6e14ec36d402d9c5200247ad802702f63d2c0c08ff51fda015c46580051dde13340158fef00163fac6b388af02023a6c25a803b016605fc7f4801f009e020c0488ff7005a016409f81a323d61b0ca538fe080b33fa47a580e3196224c4a8d80bf252a0b8c32782051fc1015e0058feb000217ea015c42f1c89009e0028eef003e002c7f58e2900123d6c000802700563fcc45781031ace3a6c8b592111fee0f2c02b8fe904a60d641a240579fda131c027809102ea015c7fa8e811ff217ac68987f908b1015e7f680910b2e00b43a38fef085e4db2016cff90bd61acc1b6402b80163fac00f80051dde38a404880091eb600048eb8d6702023a6c01d818b1fd200ac0d8965129aa04fc2d38f4b1fea02cc226809523d63fbc7f083730cc2093c118964d042900ae0048f5b00163fac00f80051dde475c6b381011d36062c25a803b00564da497c402b803e00247ad80051dde00040058feb23ae359c0808e9b03163fa40ba8e29012206cc09f81531e9602cc0158ff5089a02548f58fef1fc21984127823104bd00ae04880011fda112c8f58fe1049e54e43158ff91fde09348fa93b8804f00247ad818b05bd001600f800b1fd638a404880091eb600040be80272d9e03ec07b96331d360acc00a80ad01863d2c0a380571ace232c087802d17ce3fcc01580590a5e169c7fa809502e63fbc03c82db1fd2001412786610ef101e687b835902c206c202cc17d01ee005c00780fb0e2e173c8f293190bc63a2c1da402b803e009c02b8d67005a232c0048f5b1c5205f402780fb00023fdc096802b1fde02842f5860d17f61c0c390405780123d6c0be80f7001e0162016c3cb00123d6c01396cf1d3638a400f817d009e03ec0058feb0002043c7f983f91fee04b40158fef014217ac3068cc522da4c642e7402b885e00aa013ce2900123d6c0be805723c23a6c01393231e96051c00f80f5009e003c260809100023fb40168fef26360f2c02488ca805b00247ad817d23c23a6c01393231e96051c07a80ad002e003c00a80791fd205c48f58fe1049e5934016407986b210949ec4057803e00247ad818b012638a40058feb003e015c03c813f1d36009c17284c100123d6c0be8df1053e3fdc0008fed07ae4c6c7f78d2d006a359c73185eb0143095422f92c2812738a40058feb003e015c03c813f1d36009c260809100123d6c000916b1ace043c7f984d709b63fb44658ff50f4e4c6c7f7809303163fa40bc8245109a2bb49da4093827e38a474d80270e1200247ad824f27e205840498359060a3ef2049cfe92a5605e4016407980123d6c0be80012e1606c202bc00b1fd6007c0048f5b00ae0dd41bb906480af00ec0c582c0803f00040058feb0bf6232c02b813f1c5200040058feb0bf6359c00f8fe32dda1d443ad92cb1f3d015e000800b1fd617ec6b38fe31c52015c35c8ff71fda01e41fc80931dde040474d816707e5024e1fc80091eb600040494079800217ec6b3800901423d6a02bc00100163fac2fd8d6700123d6c02b8ff700f20fe4050cff3115e043c0be8e9b03625c1c96d40798002002c7f585fb1ace00247ad8079115e024e0be805b036101e60048f5b00024b4c7fa844d00163fac2fd8d671fc638a4465801f01225bb445a87550eae1f0c40d8473012611da02bc00100163fac2fd8d671fc638a404880091eb6185402b83f11a3622d460287550eae1b243e1881b00f24b4c7fa844d284211cc049c59500a606d41a4827480f31854457872702fa27bc34c812880af0f2c30a8fe31c5200247ad80011ace007cb7684070eae4b4c40d87a7284216540d9816502fe229c11f8fe88057007cb7687510eb6024402b9277027e16540d9400b8002002c1e583e5009a359a005ce29001600ac6b3807904364c741ed875c80f300247ad818b1fd2013c21a8091000201e409f92e70eb21d8c3f5881b08e61ac4144933b0472093c12a884d01fa3f847fc817502e23fd499f8eef1e963fbc0608465264501e60048f5b009e359c21a809100020fa444d84730b2a1ac4543402b80163f8c714802b086a1d741bc402b87b6359a005ce29086a00ac02c800f1f3e01e47fb85d701263f8c88a87930eba002cb7340939fda10d401580091eb60da49ac83950bd61fb474087f51fea1dcc26684c12a963bba03cc001009a0ffc7f994e91fd9013e227844d1ff23a047fa4009800200246b3804f1dde03fc03c405980020112027c0091ace000402780591fee3fc4049800122d63facb1984c107fe53947f680311f3e3f8c71482292415016602780091ace)) (q (ReplayFast.packedGroup 6 0x3c0104101879611ba07fc565025503f6334933881ef172cb2440f582de052a067c49509d103262b2857e812b1c8417684412d8600f2049c6150abd023e2c08f3e80d311b40fe40579cd64fec21695c080474ddc064829700b6033c02b808f01be035406d9289249a0c8412c917b004620cc04982cb058e4e5c582885f05b258ec30a864d058614b4625848100ca10549888c0b00d2419c71d89931406294c4ed843523bd024e14b80cf011e493406d80d500b645ec011883305960b1c9cb860e811f015c02d80950392023c33f867d00da252c19a88390636024c520408f812a033c0e4917b0132008c38380370022015c06482972c125a9407a91ff0926152c996864d0a5a312cb3681fb00ca023a07ac29700ae02548bd80992d4a0044011803701924e8c3268839037e084c12d860c812b015c06792e901ea025414b805b00462174ad540f5819e4ba48bd8099004646dcad8917b0132033c97480572cfe56fc49392e50cfe0dea02bc67314ae01944f8829722f60264a2680cf0c9a03d452b851300ae223442780f7147e291c95f8671140103de02d8a570a26015c4498341107219344ca944d0192277489d82691b120f6483740f58e0e171c169944f188e03f2067c0cf004e1932067d17b0132008ca268297019e56c48db93a32cfe2be43a640cfa2f6026401187070dc603d441c80cf2c4e03a207ac6e3052e577c33d892c819f016c06689f1019e45ec04c80230e0e51340648297188e03dc07a878b0cfe283421390f901fa044c32b94cb00d903f629681e281eb03d498840f79b1203f483440cfa2f602640118707289a0334064805b052e171c33786730dd220e406780f7188e03d46c4906913e203f61e9906e81eb03d42898145065e015c4468821095a03f413481e91452156450940fd930e50144c140f7852e4d2c0ef80e881eb3014a7889cc819f45ec337883900460324339805b26220264a26829700b6276c06782cd058e0c2c13d88191ed9033e2e396848047295c8bd80c9289a026415982970b0e008c33980cf1072192c02d8a4b0de61c444498341148629544ee89f1132a538c13488b12275008e525805b0192192c067883901ea1a941378fdf13e21bcc388889310b642046ea901d047a008c0ec862d29c503d635287351bea1b6410d8fdf1baa407411294eb27bd033e32585d300ca19bc66289ef14a637d4352861f21023f7c6ea901d047a5312064d17b00b60a1c14b8139065a026406480f70cfa20e43268309058e0b2c187807d221e4ddc33980bb0d56033c9a580e10956182c06540cf80b60cb414b81390132032403e82870ce61aac07b867f061e4ddc05d867d1072193418482c9058e02a488783af019e01b43bb861101e9033e1d780ce81ef016c118828681eb03d4b8087070c1503d61d78a0d2205033e19a8382819737d40c689ee81930b5c46140c5a87a30e2061cf911f1a0f4c6a840c1885601b205fc2f31ae502ce589806c81635c1c0d640ada36e59fa055c63f23f9029e319828a8147028c229845b2215028e88384552231028607f8d26812b00541524093a2f2293a048cbc5195606744bb4079ae4a2eb425e407380fe0214a79406f866e0d6c86783df1b45016609493d080af5a5438a404f8de60eac2fc4041a2f60cfa01cd6d71b3900b64088000805747f4013c06514ad002690a80090bf6029c33e83990cde19ec03f842307f60e8c1d3867500ca47f49d09145004e4c44b8382010bf6029c03d807d22e20abcb9984e506c60d1c2fd807f00f6238c8c192cd025e249a013cdf51c7e41e4839842f14050026004866f23fa179c494867d0dc61b9436e85c30b8a5d0c0138b8305e600cc8fd94cb18b203c403e8927059e582497082e8804f5d0c33e85e70cde009c8fd8738804f1714372807d00f6010c05380a504260d8cb83936f055e249ca7f40098cea019433791fd004e00ac2f389290cfa17149e794ed2bde0d7c004402b804e485433a867b00ca19bc8fe83fb0bf6029c052867d232a0d942d89311209e3ebc80f80ab1c65009e33a80650cde47f484c8027008a17ec0198738804f331403e807f0d52007a010c0152d01007e00096ff1249002e695908e801337d49889054800b45ec98f40019fe2002c7f6844b000a00247ad8001003e165401681b10042009c6b388cb00de00ac000800b00123d6c01681b1004e01bc0398349000a00847f6821b046a3f8c68c843c805b001490a80091eb605f477780051ace04044528e9a804f007c2ca800b1fda112c00280091eb6069c0108d671196025c013802ba3e62fc4aea8e9b0856003c01c810108e23fac777881706d203dc3fc84c10785009e002800b0042359c04b83491fda112c7cf8233046a009a010d3330cfe1e8200fc005242a3fb40048f5b0002002c0d9817d1dde06047fa84cd02fe3fa40b29181036a2ae422580051ace232c04b81011d36202c8f9931508560f147f18e31047e3fe490486ad0ff2071a005cfed089600140048f5b000204fc0ac81551d363d2c058800b1ace232c04b8101021e3bbc7f9817d003e06dc020802b1fd60da40168ff500423fa402783c3098203ec2c18291097a14aa027c7f70ff21e049048d13024208e47fc853d1e42117c7f740218042065426088a0805b05f4016404180123d6c0be81731fea00b692784db018a) (q (ReplayFast.packedGroup 6 0xaec104849b02de2e44aee82ee80ab0a5c2b5405183c245ea014c25d0ce6011c0d68191005200ac1c3805114be2a6437b86270e22224c1a0828d159a1a4cb4b86be80a3027c02381ad032200a4015856100a2297431383e12cae1b42028c6f703222a742b08627071614342348711111a2254406884b08764f1c028818f2b8d00a61c3802918ba00aca0d882d13e2189c0844029805600a405d802b070e2f540148503105a189c1c6913480530e1c4f980550c4e00a202ac02b13e100a605b882d032204fc023850d10920e2c23483e10e2a538c057888d11262254260884f101a2004425838103ee10dc21d83f5278e114c046802900aa4d041e440b7805609740d68047016e032c3398a8081970e1c0d68b8d01773d0c31389f0816f00ac0d6870d0a0220b41c387b718ba2e0431391348057064401581ad0e1a02fa015c02b013e02dc1c78049105a011c919971b130902de0238049156d02be416838704ba011c18992470e22223406580ae8057097404f802b016e041c05d858d021e2cb458c83571675043e416825d008e174c37b96950e22223408d83130197032c1c78f43021e2dba08dc25d008e032c416838f0d16188c998874a820f097402394e3071e032e3398ab6817702dc1c385d31b5e10ca05bd325032100ae0d68191008e02dc0158d3116160dfca718a88816f027c12e81ad17722e7c7a186190c462ef42c68bc2815f19cc555409f870e011c0248aaa81330a5c6ef40498ce60972023c04701320e1c02480df29bd011e02388c8813301b4024828d1472012410d85d301be5a5404c837f013e223442785d90da62814367806126ee251a04fc71509de46d4b4f4099acaa0122043c48d08c604bc10f85d52c8901a6083937880930124b83804900d20c644ee4069852a04b44168a171472140c157906b019a1722024c25d0cda06b452a838700920c645dc81ad171a188c44140498c4649b451c80691409011e09f8191063a04b402380af027e01b451c970713ba0674a6485dc808f158c51c402b800e122c02380df282e0124382802b2aea3e94276402b8056016a024c02b2366001c04c804701be00ac24584b90baa12f402491b3010e19d404f408781be122c01580470ce612e42ea84bd009246cc33c8185010d027e3258a7e8113430478a8e4920a63dec84d8421216a05a41209504808f037c0234049a2de012404f8162808f00ac02d804680bf1e6c3e34047891612f42cf9417000e00ac1798673001a011c33e867f0196058c33c831100bd011e2cf800d05e6505c99180130112058cab5817b008e0d1405b80bb13e102de2cf8822811305540188d0a80cf046c4f8405f897255d48b78578805734c41d2839726e634c41cb967f0ce64c9469883a50a2e4bdc003848b02e602dca6c8067101601ec8f0802b03ce05c4003805e8057001c585947b011206ec99292f700da34c41d283970746145c10d812105ea56fc1048ae10692376c33c86450f2a00aa05bc173000e2c2ca1e93251a620e941cb83a30a2e4bdc2458175024202dcadf8209026208dc1aa816c82eb0a641bf9619103a01b461c86dd0e02074466281f90cf219143ca86a51bea332c682886511ad05ce28b8201055105c6179870109d105be00d96451e2105b657093b124f100ae6fa86d90f5e411a003c007264a001c2ed97070a2e4bdc14a848b00da12dc69f837f072e00ac41782852d264bdc0b682950e1251442d985d10cf21a946fa86450f2a05bc46281b501223e720b7c42710e6079c89283172b82235a065d6230979001e14a82af02da20bc14a82850e12122c33c9451000e470c06586430ba245041d440cb852a1bd2003c6790cfe05b414a82850916001c9d295fb019618349d096c10e99032e0b6882f2965001e142816d105e19fc33c80070c86037ca2686a500da032a015c48b28a221748be802a82db0a54157829523365142043c0070c86021a078c2ed170500ae07887092e1a05b41bf84ef0a2e0fe428d851f105a00acb838a57025a1c54521924b0d1d05b600b816d01b22be20b6c017002a59fc33d918e82cf12a418641618c6a00aa01ac4bf006a56520adc6fd191103fe35786d701fd052e24991488293138c11b4103a2e6548c1af40bbab9e046a02cc06510a2056c02c8c452d3e02ec0a4812902960f9c27784ff020604cc06f81e71e91052e394870a80b301641f38c452d3e1ac42e985150d010166b4f825d188a02ec2778129029601645e093d106fe12fc76c970710de01b448481e708e9016612e8c45017613bc0b08059051a1c4c0f8847e82c30dfc13386772a0e0e2c113414b988a0524094917906fe099c1f340bb988a0f9c2779385074621442779385072e4df40a587d901760dfc01d848d02b604a412e944728d221744298893198d056e27f8c8482973114277938b07cd05266228bf509fe05244ab855d18e505261f384ff09de05244ab8567189105269c5806c828f256cb108129158e41ac18e876682870c54396888682831cb4189929e827317b413c88ce826f1bfc8e0413394e221fa095c565071e18e415740698dd611b403486cb0f31048e0968710824312343e482fe822728142b488c90223148c76c410fa8c216aa084c5072269030e0f980c2820f12349ff9363025e041c1b996910ce65aba083d3750589040e290945c8043) (ReplayFast.packedGroup 6 0x2eac0cd84f91f2d00860da802080070cfc0da8b6f0646000c010d72b1f05000e516876703fe04740018f40802f00549c680df0a4a376c77a92f70cd6162200ac0130042295c0158027002e005497b867b0cfe491c2de91ad111a120c3758a2d0e5622a443340278026298459b839f01be12f42488479097e13bc00992f7002e0054516802729ce018c0198cab0aae056c6448cbd05f62b9c5bd84cf0dda20c40a14033805639b44468895106a212c650855710e2587c2d0402780e200ac0ea4017802e047c00b801314c1005e00b80218cfe1d0200bc01500264bdc33d867114ae00ac92380590252075438788951096016465091bf12d90056009938b0a4219ec52b802b1485004e33f8677073e004c33887411dea12349bc82950cf62c4cb8380e101b20a1c0da809110ba1a9432283ee802719dc33d80130042005400b91cf01d1005e1cf80ad097900561cf8015105e13ca009c48f0026005c00a882f073e19dc33d840510be191200ac82f004219c43a0839f242a111401984290032004c022807d04264bdc1cf9215088a10a400980450b163dbc92f9237019a123c343918b2b2619ec33b80270f2a01dc0448015018d00ce03f80450066594a010c6710042409c29281370d49008601f970b007e008433892f70cee1a94300829505d60b8201fc67717060084338839f007e19ec222864508be4cac214403fa742037c8e540218ce2008401f8033008a19dc9d0403f873e1012010c39f097a1b7c3739573234e03ca00ac007112a1dec97b867100b20e7c01f810f0e1a0bac6988015242a19ec33f851500424e2c58980910171008633f85150cf60bac6988015007e001c44a877b07fe00840668119162604e2010c12d0e1a4de40b185890122051c7cd401580120054032867109de01b476c86730241005600484ef0ce20182004c0590042122c00484ef0e1a16a4073400980b2008424584932c421b9c3718479002a13bc26f886b001203dc61180431d090026277800928f6308a004d1090de6001c44686eb00b2002496b85b511021304277888b025a0acc1e583a1014a3cf488d9125009e02d4b77836f03b6070c07787f702d21cec7ae801d22e10296285839a8043005402c800909de00840aa87c50b660294200837f06ee17440e7918b242a04b403b8237008a001c446884f025a0baca3d833b0bb205145698ad71cf62b52052c0110026174200ac05909de1c341fe8021002a01940af86451a6202920afc6e5258a4e5a052c4ef0e1a039c33b8061834a018200ac05909de05543738709242a058407e806100fa01fc02180a51d0a005420496a700d9005602c84930e1213bc16482cd09be16bc036948902ce00540af40618e1a47ec0308b8282c30164277815509261b9c384958100fe4b1a0aac709250e1ba20a6c06501a71c344f8805b1486189c069864d070e05341d7815505e6426a0aac4f713e10536521805b082e064209ec0031ee104eeab08df2812b1bfc04a41318c3e27c201ec0230079048e23589f081830304488412198aa011c64b411b996e1a1465d4117995a064c657410f831e046202bc5b700ad042602c81d2820f0a8c9dd41018bea0002079c39f0889017e02f89f080df01bc4f840e38e564c1a04ec09d089a1db2069c023014319b412e405f80be09cc09d83f107ae028468740cb800e2234375832f10cd001e0038f250245001e0798007282e008c06f92f700d9001e079800701c6040406980ca820304b4288871481c704b438a81230de6038a079c12d17fe1c52071c5111945034e0b08022819732840238ad08177295493689948173051c2c48f968047008c4f840278e0e5a140f6860880474c4c17680b90046184405d80cb0cea192433b8027052a1b048e780d300da595429687b92995034e98982ed14ad032e308805b0c9a019433e9311050e034a05cd31305da016c1e04027a6260bb402d83c106e2008e01180270e0e02e498982cd0bca524205cc0270e0e008c14a80cb237600ec05c8155188d032e01380cb05da193414a87072282016c33b95fb1705032e14a82a9004e008c166968506ee043c6f794de804f20bc14a82af0196009c32396390202008c14a80e305ba0b348a090a71b3637bc08440e38196009c32396390046038c164889c81c7008c05c80cb004e191c0809639052a038c8538d9b0fa60f74079810725dd038e01180cb004e191cb1c829505a245046f781c4804f032cb1c80e3004e0bb444e40e3905e192a065c0e30cea032a071d4df0cea048406f814c80474c4c176811b022e046c98982ed052a016c38380e31706008c96f81eb0bfa04f43189141026104f601d82950c9a1af499a915918b21a72011c2ed00b61c1c1638679004619341d685bf0c26098433986aa81c7537c989811b01c60a549a587070c2a0bb402d9141188e4e8c032867500460fdca6591cf027a1a0c190931114aa19944ed40e380761c1c2a384a101c616fc8ac415589662172048c091027304e40238bb0826359fc6234121ac7219d431e411b852a043ca5f810f26260a5415782ed0a5a1c2414a8c470cf646ba087d639038904261ee90b8820f12d429640f18776350a065c82f0c9102ee989805b01e102de2129316815f0bc4173802c813f42f42f790a4802b474c916821924ce005473b82e8811b0a5409792890eee)))) (q (q (ReplayFast.packedGroup 6 0x2761e583c281370f344f8409187ae27c2046c3d313e102261ec89f0810f0f944f8407f87be27c203cc3e313e101de1e889f080e30fac4f8406d8a1227c2034c3bd13e1019631289f080c714cc2c740618a9e28b202ec553145901662aa8a2c80af107c51640558af628b2027c12f1459012624c8a2c808f124c51640458a4204ca013c375004d010e30b8056805f33940808ce680570e2c4f84029818627c2003c00714ad006e2b685a8802f186c4f840138236045a006c48d145900264a3830d23e1001e317800d000e02cc0094007800e0124004400780120034003888d002e00a4058806d0e1a006c4108b83019a142ca028a2d00562d6a014d7070e5a005c003888d001a1bac014831315b2219a014c017025a0034a888b8c8037001c4468821109e04b43868e8d01fd005e0068c110036005c0048029145a12240154029802e00a414e82f5000e22344318835109e04b4004821b008631a42db9447081a5004017838503f2091c18784872c51010e0148007111a213c096940918d1005e00b970718562e7a00bc29500365aec91a8017001a001c4468863109e223c09686eb2846219c5168029201a31a4a238431243e2b140fc839b04d658ea014c6730011006e006806c802f19e4004400d8cfe00260588017132a2774b41800d000e224c1a080092d3200a2004c00d000e225c3f48893068226540238595002e006c215801307965a0c4ee800901760d3c1a9824d02d600a489d844f01361d0c2384029802e2952006c00d002f005c14680a1008619dc14a812d00522812021c88d000e028200dc017001a006c00388970fd2224c1a0888d2d060a540218b9f02562e32021d683008631040958c6a8087004c1e5802900ba2aaa014c12b142d006e0218012801b003419f9561050e1c3417980bb2091005e009806311920644003888d001a005c00d960d121607a200dc1910036159c55b401b801a1a6c003888d00121bac4334017973e159c5488007111a0034af18b52801b00340148047002e006c4168045009e236c2b480711545013e0068029008e005c00d882d000e223c00486eb00aa28b4038804e80ab0a7402a4045905a0a742b085570ac628b4022805580d2021c06b80dd0e1216b2022c07111a5006e00b800d0052001c446812d008e002437588670e5628b4348948515a2569c5484017801a00a400388970fd22254425888d025a0acc2e9804700121bac00b968f061a04e417a88df15162b2c1a883530a2244dc9ab823f02f20cc404e4017801a0c34032882c801b0024375801700aa20dc5168045025200341168007053a2234447884f02a2006ca1189f2808b19b4b418671002e015441b866d008a016414e8007111a213c0a88a2d0ab2156c2ca806080b3174c0699325070e1ed437b8076808b005c02a8837145a1cac00480450c465b245f4868b244e22341bf86f7000e580432c4045802e19b402a8837008a595c02c8baf00ed016602a80170cda595c41b8a2d0e560024003807f111a07a45724055808a005c084800900aa001c4468079145a1cacb64801700b20424336805500f228b42ca85590ab619c4030ca9f00c2303203fc01b173d01e6097948508c61074083833929962cf202ac01700b20424923805500ef0e1c0048a2d0e56320c9134059802e1c342e98059017e034a02ccc53002f0644003888d109e0a74096805902a201dc516872b0322001c44680090dd601e400b886680f310ac03b85950cee28b40c880090196006c31080610ca501de02c8ded00da19dc20c88c9001206440968007111a01dc2b38b9f0322001c44b87e905ed01de37588670d961b54ac483910a8501c6001801280b30164032c01300c7000c036405980da01640c88007111a20844568983285a261202cc6770322001c446859500120164b64867125f9016652a842b03220164030c0130796001c44b87e911260d040968b9f00bb196cb4c913b29920934227809b08e205ac3a140598e5e00240c88007111a341c464404f81c6508c551401b8a6615640654009928e47c43868b8300ba0a5402780db01aa0184004801b00b2492416580631d0a033c2e684e680c7017403080590596035402780db000e223441087330e1a018c0e992d90c3a019202cc0d501b6013c02e80610012006c0668007111a208414a80130e1a546c9268153145a0164031940500cb2e7c18c8ab680c723d455f40599d0a17345d9830c80130a5400985d30032018c18482bd041e46540e98009076e01640e784dd215a4192031c019052a004c2e982c70556074c116800909de0edc00a4061a626017638682f322f601141c3804f07725444536404f8026000c58980c0808b04a433696828087148476c403f871227c2019d10508a2028a015c12f25124f5cb0794ef040e02342be934f00ba0b5a013c4b315f1008602d82972c360014b3b40178aba1564499401586e2100c4f8401380460532001c0150a4a04dc00a90270a4a376c00b956300260e7c97b8079271a037c77a8a2d28961b9c36f84790a82000c0ee867f0ce25bec0fc871f12b6008401386ed23e2456c20580fd0805009e0da8bb1028a3daa010ca2d0e561d9c0ea8571024a1bb40108cd5107a2184b2d8a32804315bc5134003819a28b4b4e800300421d9c0ea856f2e561bb42c28b6680430cfc0da80211ece) (q (ReplayFast.packedGroup 6 0x576c3568c7b084a1184016402794de001c00a85e903ea0004013803100663c5c014801e8067001c00085f5003e3c34014c64107fe0fe401c8105005100c600380150bd207d400080050022376c05b96e0805b42348c8908a804f001c00a85e903ea00040028011003e52643208c7b2dc2009c1ff83f9007200a42cd90a10bea42da014c0052dc200a48548f752142062c948904c805317d484e80bd216d009e00380011bb6428c2cc834502fe3dd42fa8f7c804700048519499098a4cda00ac007002a0074130901704a600b415082e72ab6292c00f80070542190452a88ff06fa009a00ec05b00260cfa00ac005002200c4061908d010203ec7848177002a08e4042807d003a0d84366802306be04fc1068d8d04aa424422d8d5702b24c7c7208f4d01161cf407a401d80220204ab58028802b007400880310029007600389b1010202140088063003a55ac150955b06fa3c4a00ec007000a4234129801c8063001c150802d802255ac04080410053001409e80b88047001c6ed94fb154900762e08040800b001c008832100460a84173836106be063c0548057003a102c0628005005200b40188255015e52640194031800e004401182a105ce0c841b0818f00ae0074205835f015203140028029006600b401880ae806732043038b2a8063526404f86c508be1ab2016d611165900a6003801100460a84190836106be02a400e80c5000a015caad82e70206005456f400580460c841b082a90dce018400282b0804f015c4d8401d800e008c190835f06c20a8400880270872473400e916300b10076003802306420d7c013805b1bb614940088361157202a4014864105120ac497c801d046a08c410d82a10872460417384eb0066015c1ff83f9253205948e68103015e091412480ad1c86025c3b692bb0f3e4f7c70f402991e2001a013c0070046016c6ed8a5b05521b8413e83f90e41008e02b917b2ac100861378a4a8033001c8dc85270045004600380110a4e21ea008d17b00b6008cab08007283e008c53780070032016c011800f22f60cfc01680950dfe1c8c2918637027606ac10b801119620aa497c86e7006e01ac0144011800e003c011917b00b60cfc01680950dfe06ac00c86370276085c00882a902b21b9c372806b0c26197c0104019800e004402d8023001e45ec19f802d012a1bfca0f807d010203ec09d81ab191a0aa462b81590dce184c0eb86a304b608dc0254011800e016c011800f22f60cfc01686ff0e46507cb9a80310022020407d813b0356229411b8020802307bca38879d002200640d58a5b004d00c612894f50f3a37ca016c007004645ec02d833f001e507c01685232aca0afc011805b2ac100b6011805b22f65584003805b001e008c8bd833f283e00ecb92803105521b9c370872102760564023802d00970cfc4ca95c920421b1c14340478cde19b4323403b855a0a6c07c81aa8063001c02d800f004645ec19f941f196224c4b92813b00de0cac01b8029005b19f40634029991a0cfcae18211004340844ca40159006289a007c953000e00c4011805b00260cfc01e87d1289a012c026954f221e0174380800f00fa01ec09a82af0dce01ac07280151c1240844564015aea63d9c77380d104ed004e0038051000e004c00a829700b6008cb61853501a606d4b95802900be00ec00387010a6a011c02e8027124e2d2c27640138026001c00a80212d86047a009c00700ee016c00a8297004614d406980212d8600b4380809900e201e403f841b23f212542e684ed030e4e1c027806308c201cca3f86c901120e0c52a8065002501fe03f87770eca001c3bb802300b619cc00a80212d860354a65816f02ce049c0a981572762052203fc007002a0084b61805b0046026418693770556532a03cc66f0f5901c600380210e02079414b914100e101de003801503ca0a5c06980212d8600b4380807900ee36da03cc00700f2024400a81e5052e034c01096c3005a1c0403b8db080f3001c00a81e5052e034c01096c3005a1c046d68077a282047c038d6bf26ed00b6016807100f201dc6dd4071811e3702016c071010e02348884021800e034c14b802300b614d40f2801503c20084192935b0a520254016807f1a4236442f78c8101da26a203fc07f0161023e04d8dca808f1394274818701ad00560038297002a1c7415440278dc612c46644015852e016c0118535000e016c0118099052e034c8bd803d0e32033c00a80270c8e52ac27480472a7e590c155867d04160c34047934f0195011e023937722b2017414b805b0046550c05a80d70cde020433e821281970a1c05d80f0804f001c14b917b007a52ac9bb80cb00b6008c04c8719019e005401380d7030e139206bc14b270d009e00382972a7e0744155820b04120c3404786ab2b510056003917b0e3200f433a84e9004e034c00a4027804e4dda069d44d26ed032e003887b054e1c6437440c78cf2191a062c62b018702048d840c18fba1aea05ac297016902fe14b88d926ce053a05ccf711b1a37cc08591e11d55017602e8006816b5d6c739830e80bb146438080570916031202bc82f000d01260278049020e0a5ca9f40498092015c02e40ad815a42aa059c055008e146c591806081633dd40828f0c811343fc04490f4815b42cc29e8f50814b04c452a40a387960e52050c3cb0725) (ReplayFast.packedGroup 5 0x2b849c4847d00aa16ba00ac005067e005200dc0050026007403683af002b5584863400b800e00140088a43002e003c50280010032002c01581e10026007402e9561142e0ebc03690c68017001c0028a51001e28140088a430dda11045258015142e0094088800b249629540108042802b001c00c89b10882292c37d800f0022290c5288017140a15941c78015144e11ec27a80ed2886207c415801b099d0056003844100325b0c41d80b30c2a00841934011800e001400b8675014e292c00a85410156285c513866f0d4a09bc33e84f500210056003800f140a19d452a8017014e292c09180a5002a285c02e8a270df201a43378022804b001c007811280472954528826f0b76030200ac005000e005c0538a4b0cea029452a800f140a277437785650cde4bf4137850f0029005e003800f140a14742938523144e285c2b2803f288620941a08017004619bc5214023800a27743368a550246019489d801f8ce6265200bc0070a3a289c2918a1708f6149c277800f140a294400f8a4315b6005c0328a4b037a295200fc005000e003c5028a510a46285c2b2851d144e149c01f9443104e1bbc4ee8c4d002b19f44ca401181760a1c83e400f800e003c33d84412cba290c0c780051496277433b867f0ce229544ca802129f9003e00380050006285c00c800100da0784009801d0a3a558433f86772df602ec82e4003800e000402e800303c1002e00380050a4a468c32085b9116659aa002c00705e2000698980050002010400382e71495001600280011495001615880070016001431d80152b362954847872505ce0044b928f09043a1f2c0cf8f71042e412435c908880030004005c01d000a003c0334001800250a40034001800e17a400a8005004e002c6ed95db00021ab42128461050100060058027000e376c00a85e903ea000400280112dc21a9c05b80228017001c01380150bd207d4000801109de1494416800b14de00a400f802f07fe0fe401c802d0ada090c98b8937088e1174b0d80cd00623c5c854909d216e42bc1df8025035e10b4a8088070fe2041405080a309e25b2a018c24b0bea3c348509093213e025ca80880901d61dba016c0150bd207d400094990506116c12585f51e1a42848498177012e065a014c001000a5b82005c027002a17a40fa80050052002c356808308c203ecb72908c8017002c0034029806200542f48032804f00542f481f5004e00a4016803100671ab40418075084900c600396b70cb900b60038005005a002e320800a805b17a400286ad0d4a111c22f864f2112421c842800b06de0fe404e90830fee20141b54029800e005400280111bb6))) (q (ReplayFast.packedGroup 4 0x11b40058b13142e14141c785a50f76211a005c00513ba000451c856100ae26c40cf8141139619e452a82970a6a23240da80bf0ca2033406884ef0d2a045401a8a16800f19cc002800713ba265418c80011472158402b89b10dda067c0a089cb052e14d4009866d14aa02ec143846d299221f43f087e70c2a1b3c42591fd19ba4d5c2d184c5144d0006002800713ba003c50280111486000436986d50e5e4bf40058a17071e0034220866d1496295430b93c10192215442b88270fd2129408686730b21003600080131215002e000890b00260004395800d25fa242c00280190e8a02641554001800e00140088a430dda277400580010032007400a8a1700ba009401e8045022223240cc914d06425434ab04015800e002c00e800f003200445218017140a127c1c78015003613d42208a271496024cb61401d800a277418c801e802b001400380111486003c00b8019142e28141c7801b0882292c2da85651362277400a89cb0526057427d8a551076289a00ac005000e00540088a43001e005c00c8a17140a0e3c00d8441149616d44d882971bd214d44778701144e03b412b8f2f0bde3bca00ac007000a00644d8800f002e004450b8a43140a0e3c00d844114961bec2da85650002005414b8de90a6a402c79480ed05720adc51390c70db6) (q (ReplayFast.packedGroup 3 0x28e40cf8003148619d452a8007132a0c64a6487e10012452c50b882d0dde5a3c3378a50801300144ee80011472067c0018a430cea2954003899529921f8418c8287017623240da856319be14c2003c0030cfa290a001c003000e19fc5024003800a00040038a05000620b437689dd1472067c02b89b1132a0c640a089cb0cee295405d828729921f84b4781e914a21cac67080490369001e00286ed13ba000451c819f00ae26c421585610282272c14b80990a6a001c97e800b00122654186914d119206d4a8580531c260ae46fc400b800a001c97e89dd000228e42b0805713621bb40cf814113960a5c009867914aa) (ReplayFast.packedGroup 0 0x289dd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36909 : (runProg 6 (evenMask 217) (s36909,get4 s36909 0) p36909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h94 h99 h104 h118 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have good : Claims4 f s36909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,Z7601,(R u1 Z5 1)⟩,⟨(R Z1044 u5 5),(R (R Z5145 u20 20) u84 84),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5704 u63 63) u127 127),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2646,(R Z6907 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3835,Z7732,(R u71 Z330 71)⟩,⟨Z1224,Z5237,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u118 Z2821 118),(R Z7061 u99 99),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u12 Z548 12),Z4970,Z7813,(R u12 Z548 12)⟩,⟨Z1484,Z5447,Z1484,Z1484⟩,⟨Z2253,Z6732,Z2253,Z2253⟩,⟨(R u121 Z3047 121),(R Z7241 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5062 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1715,Z5591,Z1715,Z1715⟩,⟨Z2432,(R Z6832 u99 99),Z2432,Z2432⟩,⟨Z3443,Z7457,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7634,(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5161 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1919 u69 69),Z5726,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2674,(R Z6950 u82 82),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),Z3875,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5259,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,(R (R Z5842 u63 63) u127 127),Z2141,Z2141⟩,⟨Z2863,(R Z7111 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R Z621 u5 5),Z4991,Z7838,(R Z621 u5 5)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2279,(R Z6754 u28 28),Z2279,Z2279⟩,⟨(R (R Z3119 u122 122) u128 128),Z7262,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z782,(R (R Z5093 u20 20) u84 84),Z782,Z782⟩,⟨Z1751,Z5617,Z1751,Z1751⟩,⟨(R Z2477 u64 64),(R Z6849 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3498,(R Z7492 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3753,(R Z7678 u104 104),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u118 Z1960 118),(R (R Z5751 u63 63) u127 127),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2709,(R Z6992 u28 28),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4915 u20 20) u84 84),(R Z7768 u28 28),(R u65 Z424 65)⟩,⟨Z1368,(R (R Z5284 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,⟨(R u118 Z2905 118),(R Z7154 u99 99),(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨(R Z1602 u127 127),Z5510,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2318,Z6777,Z2318,Z2318⟩,⟨Z3323,Z7298,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5109 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R (R Z5649 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u121 Z2538 121),(R Z6867 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,(R Z7531 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z290,Z3801,Z7704,Z290⟩,⟨(R u71 Z1175 71),Z5219,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u118 Z2755 118),(R Z7022 u104 104),(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u90 Z486 90),Z4934,(R Z7790 u104 104),(R u90 Z486 90)⟩,⟨Z1389,(R (R Z5309 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2234,Z6307,Z2234,Z2234⟩,⟨(R u121 Z2957 121),Z7198,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5035 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5548,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 Z2362 62),(R Z6804 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3378,(R Z7427 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5128 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1829,Z5673,Z1829,Z1829⟩,⟨(R u118 Z2587 118),Z6889,(R u118 Z2587 118),(R u118 Z2587 118)⟩,⟨Z3615,(R Z7568 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7607 u104 104),(R u1 Z16 1)⟩,⟨Z1054,(R (R Z5149 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1870 u104 104),Z5709,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2660 u99 99),Z6923,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z334,Z3854,(R (R Z7736 u28 28) u104 104),Z334⟩,⟨(R Z1231 u84 84),Z5242,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2105,(R (R Z5816 u63 63) u127 127),Z2105,Z2105⟩,⟨Z2832,Z7073,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z555 12),Z4976,(R Z7821 u99 99),(R u12 Z555 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5456,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),Z6737,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u121 Z3060 121),(R Z7248 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5066 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5601,Z1723,Z1723⟩,⟨(R Z2448 u127 127),Z6837,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3452,(R Z7463 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R (R Z7647 u28 28) u104 104),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5169 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z1923 u69 69),Z5732,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2683,(R Z6961 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z368 71),Z3879,(R (R Z7753 u28 28) u99 99),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5266,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2160,(R (R Z5851 u63 63) u127 127),Z2160,Z2160⟩,⟨Z2874,(R Z7123 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z629,Z4995,(R Z7846 u104 104),Z629⟩,⟨Z1559,Z5488,Z1559,Z1559⟩,⟨(R Z2290 u76 76),Z6758,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7268,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z798,(R (R Z5097 u20 20) u84 84),Z798,Z798⟩,⟨Z1755,Z5623,Z1755,Z1755⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6854,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3505,(R (R Z7507 u82 82) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3760,(R Z7688 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2716 u84 84),(R Z6999 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),Z7773,(R u65 Z431 65)⟩,⟨Z1373,Z5292,Z1373,Z1373⟩,⟨Z2200,(R (R Z5870 u63 63) u127 127),Z2200,Z2200⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7165 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z663,Z5018,Z663,Z663⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨Z2336,Z6785,Z2336,Z2336⟩,⟨Z3335,Z7303,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5113 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u3 3),Z5654,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2547 121),(R Z6875 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7537 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3818,Z7710,(R Z296 u69 69)⟩,⟨Z1197,Z5223,Z1197,Z1197⟩,⟨Z2041,(R (R Z5785 u63 63) u127 127),Z2041,Z2041⟩,⟨Z2764,Z7032,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z499 12),Z4953,Z7794,(R u12 Z499 12)⟩,⟨Z1393,Z5418,Z1393,Z1393⟩,⟨(R Z2239 u99 99),Z6713,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7206 u82 82),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5041 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2368 62),Z6810,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,Z7440,Z3385,Z3385⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5133 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1833,Z5680,Z1833,Z1833⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,⟨Z3619,(R Z7588 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7614 u99 99),(R u65 Z22 65)⟩,⟨(R Z1070 u69 69),(R (R Z5153 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1894 u5 5),(R (R Z5716 u63 63) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2664 u99 99),Z6928,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z338 7),Z3861,(R Z7740 u28 28),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5246 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2849 u63 63),Z7078,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u12 Z564 12),Z4980,(R (R Z7825 u99 99) u104 104),(R u12 Z564 12)⟩,⟨(R Z1499 u125 125),(R (R Z5463 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2261 12),Z6742,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5070 u20 20) u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1732,Z5609,Z1732,Z1732⟩,⟨(R Z2452 u127 127),(R (R Z6841 u28 28) u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3469,(R Z7472 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R Z7653 u99 99),(R u65 Z62 65)⟩,⟨(R u118 Z1106 118),(R (R Z5173 u20 20) u84 84),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z1929,(R (R Z5737 u63 63) u127 127),Z1929,Z1929⟩,⟨Z2693,Z6980,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4907 u20 20) u84 84),(R (R Z7759 u28 28) u104 104),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5270,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2166,Z5855,Z2166,Z2166⟩,⟨Z2878,(R Z7138 u99 99),Z2878,Z2878⟩⟩,⟨⟨Z641,(R (R Z5001 u63 63) u127 127),Z7852,Z641⟩,⟨(R Z1579 u63 63),(R (R Z5498 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2294 u76 76),Z6763,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3183 62),(R Z7276 u99 99),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1760,Z5632,Z1760,Z1760⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6858 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3521,(R Z7513 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3778,(R Z7693 u28 28),Z247⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z5766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,(R Z7004 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u12 Z453 12),Z4925,(R Z7778 u99 99),(R u12 Z453 12)⟩,⟨Z1377,(R (R Z5297 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2213,Z6029,Z2213,Z2213⟩,⟨(R u57 Z2941 57),(R Z7178 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z678,Z5022,Z678,Z678⟩,⟨(R (R Z1629 u28 28) u64 64),Z5519,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6791,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3352,(R (R Z7357 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5117 u20 20) u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1821,Z5659,Z1821,Z1821⟩,⟨Z2556,Z6880,Z2556,Z2556⟩,⟨Z3598,(R Z7544 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3825,Z7719,(R u7 Z306 7)⟩,⟨Z1206,Z5229,Z1206,Z1206⟩,⟨Z2052,Z5793,Z2052,Z2052⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7044,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z535,Z4957,(R Z7799 u99 99),Z535⟩,⟨(R u90 Z1433 90),Z5428,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2243,Z6719,Z2243,Z2243⟩,⟨Z3018,Z7218,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5050 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R (R Z5576 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2408,Z6814,Z2408,Z2408⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨Z2625,Z6897,Z2625,Z2625⟩,⟨Z3635,(R (R Z7592 u28 28) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3694,(R Z7623 u104 104),(R u65 Z33 65)⟩,⟨(R Z1075 u69 69),(R (R Z5157 u20 20) u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1905,Z5722,Z1905,Z1905⟩,⟨Z2668,(R Z6939 u99 99),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z3866,(R Z7744 u28 28),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5251,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2854,(R Z7086 u82 82),Z2854,Z2854⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4985,(R Z7831 u99 99),(R (R u12 Z572 12) u28 28)⟩,⟨(R u62 Z1515 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2271,Z6747,Z2271,Z2271⟩,⟨Z3106,Z7257,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5089 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1741,Z5613,Z1741,Z1741⟩,⟨Z2461,(R Z6845 u28 28),Z2461,Z2461⟩,⟨Z3475,Z7484,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7660 u99 99),(R u65 Z68 65)⟩,⟨Z1129,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z1129,Z1129⟩,⟨(R Z1949 u54 54),Z5747,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2698,(R Z6987 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4911 u20 20) u84 84),(R Z7764 u28 28),(R u65 Z415 65)⟩,⟨Z1358,Z5277,Z1358,Z1358⟩,⟨(R (R Z2185 u110 110) u122 122),Z5860,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2897,Z7143,Z2897,Z2897⟩⟩,⟨⟨(R Z649 u69 69),Z5005,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1590,(R (R Z5505 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2302,Z6770,Z2302,Z2302⟩,⟨Z3318,Z7288,Z3318,Z3318⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5105 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1764,(R (R Z5637 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u57 Z2515 57),Z6862,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,(R Z7520 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3784,(R Z7698 u99 99),(R Z270 u5 5)⟩,⟨(R u71 Z1169 71),Z5208,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2743 u54 54),(R Z7011 u104 104),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u90 Z476 90),Z4929,Z7783,(R u90 Z476 90)⟩,⟨Z1384,(R (R Z5302 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2221,Z6103,Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7191,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,Z5029,Z689,Z689⟩,⟨Z1640,Z5536,Z1640,Z1640⟩,⟨(R u62 Z2354 62),(R Z6798 u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,(R Z7407 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5121 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1825,Z5665,Z1825,Z1825⟩,⟨(R Z2581 u54 54),Z6885,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3610,(R (R Z7559 u82 82) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3830,(R Z7726 u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1212,Z5233,Z1212,Z1212⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7051,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4965 u63 63) u127 127),Z7806,(R (R Z543 u67 67) u76 76)⟩,⟨Z1461,(R (R Z5442 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u12 Z2249 12),Z6725,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u57 Z3032 57),(R Z7231 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5058 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5585 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u63 63),(R Z6824 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3430,(R Z7449 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z1023,(R (R Z5141 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1858,Z5699,Z1858,Z1858⟩,⟨Z2635,Z6902,Z2635,Z2635⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7602,(R u1 Z6 1)⟩,⟨(R Z1046 u5 5),(R (R Z5146 u20 20) u84 84),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5705,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2648,Z6908,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z331 71),Z3837,(R Z7733 u28 28),(R u71 Z331 71)⟩,⟨Z1228,Z5238,Z1228,Z1228⟩,⟨(R u57 Z2097 57),Z5812,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2825,(R Z7063 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z550 12),Z4971,Z7817,(R u12 Z550 12)⟩,⟨Z1485,(R (R Z5453 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2254,Z6733,Z2254,Z2254⟩,⟨(R u121 Z3048 121),(R Z7243 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5063 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,Z5596,Z1717,Z1717⟩,⟨Z2434,Z6833,Z2434,Z2434⟩,⟨Z3445,Z7458,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7635,(R u1 Z38 1)⟩,⟨Z1081,(R (R Z5162 u20 20) u84 84),Z1081,Z1081⟩,⟨(R Z1920 u69 69),Z5729,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2677,(R (R Z6954 u82 82) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),Z3876,(R (R Z7750 u28 28) u99 99),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5261,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R (R Z5846 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2864,Z7112,Z2864,Z2864⟩⟩,⟨⟨(R Z623 u5 5),Z4992,Z7841,(R Z623 u5 5)⟩,⟨Z1554,Z5478,Z1554,Z1554⟩,⟨Z2280,Z6755,Z2280,Z2280⟩,⟨(R (R Z3120 u122 122) u128 128),Z7263,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z787,(R (R Z5094 u20 20) u84 84),Z787,Z787⟩,⟨Z1752,Z5618,Z1752,Z1752⟩,⟨(R Z2478 u64 64),(R Z6851 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3500,(R Z7501 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z180,Z3754,Z7683,Z180⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u118 Z1969 118),(R (R Z5752 u63 63) u127 127),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2713,(R Z6993 u28 28),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4916 u20 20) u84 84),(R Z7769 u99 99),(R u65 Z427 65)⟩,⟨Z1369,Z5285,Z1369,Z1369⟩,⟨Z2194,(R (R Z5867 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u118 Z2908 118),(R Z7156 u99 99),(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z654,(R (R Z5011 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1603 u127 127),Z5511,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2320,Z6782,Z2320,Z2320⟩,⟨Z3326,Z7299,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5110 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u3 3),(R (R Z5651 u63 63) u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2541 121),(R Z6869 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R (R Z7532 u82 82) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z293,Z3803,(R Z7705 u99 99),Z293⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5778 u63 63) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2757,Z7026,Z2757,Z2757⟩⟩,⟨⟨(R Z488 u76 76),Z4935,Z7791,(R Z488 u76 76)⟩,⟨Z1390,Z5310,Z1390,Z1390⟩,⟨(R Z2236 u99 99),(R Z6411 u28 28),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2961 121),Z7200,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5036,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5550 u63 63) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 Z2364 62),(R Z6805 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,Z7435,Z3380,Z3380⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5129 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1830,Z5674,Z1830,Z1830⟩,⟨Z2589,Z6890,Z2589,Z2589⟩,⟨Z3616,(R Z7578 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,Z7608,(R u1 Z17 1)⟩,⟨Z1060,(R (R Z5150 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨Z2661,Z6924,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),Z3858,(R Z7737 u28 28),(R u7 Z335 7)⟩,⟨Z1232,Z5243,Z1232,Z1232⟩,⟨(R u121 Z2112 121),Z5817,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2837,Z7074,Z2837,Z2837⟩⟩,⟨⟨(R u12 Z557 12),Z4977,(R Z7822 u99 99),(R u12 Z557 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5457,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R Z6738 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3069 u127 127),(R Z7249 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5067 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5602,Z1724,Z1724⟩,⟨Z2449,Z6838,Z2449,Z2449⟩,⟨Z3454,Z7464,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7649 u28 28),(R u1 Z42 1)⟩,⟨(R Z1098 u54 54),(R (R Z5170 u20 20) u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨Z2687,Z6962,Z2687,Z2687⟩⟩,⟨⟨(R Z386 u104 104),Z3881,(R (R Z7754 u28 28) u104 104),(R Z386 u104 104)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5267 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2161,(R (R Z5852 u63 63) u127 127),Z2161,Z2161⟩,⟨(R Z2875 u127 127),(R Z7128 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z631,Z4997,(R Z7847 u104 104),Z631⟩,⟨Z1565,Z5489,Z1565,Z1565⟩,⟨(R Z2291 u76 76),(R Z6759 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7270,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z799,(R (R Z5098 u20 20) u84 84),Z799,Z799⟩,⟨Z1756,(R (R Z5624 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2503 u110 110) u128 128),Z6855,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3506,(R Z7508 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3762,(R Z7689 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z5761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2717 u84 84),(R Z7000 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z436,Z4922,Z7774,Z436⟩,⟨Z1374,Z5294,Z1374,Z1374⟩,⟨Z2206,(R (R Z5871 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u57 Z2938 57),Z7168,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z666,Z5019,Z666,Z666⟩,⟨Z1609,Z5516,Z1609,Z1609⟩,⟨Z2339,(R Z6786 u99 99),Z2339,Z2339⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5655,Z1818,Z1818⟩,⟨(R u121 Z2548 121),(R Z6876 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7538 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3821,(R (R Z7713 u99 99) u104 104),(R Z297 u69 69)⟩,⟨Z1202,Z5224,Z1202,Z1202⟩,⟨Z2042,(R (R Z5787 u63 63) u127 127),Z2042,Z2042⟩,⟨(R Z2771 u125 125),Z7036,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z500 12),Z4954,Z7795,(R u12 Z500 12)⟩,⟨(R u90 Z1421 90),Z5419,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2240 u99 99),Z6715,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7208 u82 82) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z5042,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5562,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2370,(R Z6811 u99 99),Z2370,Z2370⟩,⟨Z3386,Z7441,Z3386,Z3386⟩⟩,⟨⟨Z958,(R (R Z5134 u20 20) u84 84),Z958,Z958⟩,⟨Z1834,(R (R Z5686 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2619,(R Z6894 u99 99),Z2619,Z2619⟩,⟨Z3620,(R Z7589 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7617 u99 99),(R u65 Z23 65)⟩,⟨(R Z1072 u69 69),(R (R Z5154 u20 20) u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1897 u5 5),Z5717,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R Z2665 u99 99),Z6933,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z339 7),Z3862,(R (R Z7741 u28 28) u99 99),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2850 u63 63),Z7080,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4981,(R (R Z7826 u99 99) u104 104),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 Z1504 62),Z5465,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2262 12),(R Z6743 u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7254 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5071 u20 20) u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1734,Z5610,Z1734,Z1734⟩,⟨(R Z2453 u127 127),(R Z6842 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3470,(R Z7481 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7655 u104 104),(R u65 Z63 65)⟩,⟨(R u118 Z1112 118),(R (R Z5174 u20 20) u84 84),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨Z2694,(R Z6982 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4908 u20 20) u84 84),(R (R Z7760 u28 28) u104 104),(R u1 Z398 1)⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨Z2171,(R (R Z5856 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2884,(R Z7140 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z644,Z5002,Z644,Z644⟩,⟨Z1580,Z5500,Z1580,Z1580⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨(R u62 Z3193 62),(R Z7277 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5102 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1761,Z5634,Z1761,Z1761⟩,⟨Z2507,Z6859,Z2507,Z2507⟩,⟨Z3524,(R Z7514 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z267,Z3780,(R Z7695 u28 28),Z267⟩,⟨(R u71 Z1163 71),(R (R Z5190 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,Z7005,Z2738,Z2738⟩⟩,⟨⟨(R Z465 u26 26),Z4926,(R Z7779 u99 99),(R Z465 u26 26)⟩,⟨Z1378,Z5298,Z1378,Z1378⟩,⟨Z2214,Z6031,Z2214,Z2214⟩,⟨(R u57 Z2942 57),Z7179,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z679,Z5023,Z679,Z679⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5520 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6793 u82 82),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3353,(R Z7361 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z883,(R (R Z5118 u20 20) u84 84),Z883,Z883⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨Z2560,Z6881,Z2560,Z2560⟩,⟨Z3606,(R (R (R Z7547 u82 82) u99 99) u104 104),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3826,Z7722,(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),Z5230,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2053,(R (R Z5795 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z7046 u99 99),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z538,Z4958,(R Z7801 u99 99),Z538⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5430 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2245,Z6720,Z2245,Z2245⟩,⟨(R u57 Z3020 57),Z7223,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5053 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5580 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6817,Z2412,Z2412⟩,⟨Z3424,(R Z7445 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5138 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1838,Z5695,Z1838,Z1838⟩,⟨Z2630,Z6898,Z2630,Z2630⟩,⟨Z3641,(R Z7593 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3696,Z7628,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R (R Z5158 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1908,Z5723,Z1908,Z1908⟩,⟨Z2669,(R Z6941 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z343 7),Z3868,(R Z7746 u28 28),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5256,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2128 121),(R (R Z5834 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2855,(R Z7097 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z599,Z4988,(R Z7832 u99 99),Z599⟩,⟨(R u62 Z1516 62),Z5473,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2273,Z6748,Z2273,Z2273⟩,⟨Z3107,(R Z7258 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5090 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1743,Z5614,Z1743,Z1743⟩,⟨Z2463,(R Z6846 u28 28),Z2463,Z2463⟩,⟨Z3489,Z7486,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z7662 u104 104),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1950 u54 54),Z5748,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2700,Z6988,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4912 u20 20) u84 84),(R Z7765 u28 28),(R u65 Z418 65)⟩,⟨Z1360,Z5278,Z1360,Z1360⟩,⟨(R Z2186 u122 122),(R (R Z5861 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7144,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),Z5006,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1591,(R (R Z5507 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2308,Z6771,Z2308,Z2308⟩,⟨Z3319,Z7289,Z3319,Z3319⟩⟩,⟨⟨Z811,(R (R Z5106 u20 20) u84 84),Z811,Z811⟩,⟨Z1770,(R (R Z5642 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u57 Z2518 57),(R (R Z6864 u99 99) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R (R Z7522 u28 28) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z284,Z3789,(R Z7700 u104 104),Z284⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2744 u54 54),Z7012,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u90 Z483 90),Z4930,(R Z7787 u104 104),(R u90 Z483 90)⟩,⟨Z1386,(R (R Z5306 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2222,Z6107,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R Z7192 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z699 u94 94),Z5030,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1649,(R (R Z5541 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u62 Z2356 62),(R (R Z6799 u82 82) u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z917,(R (R Z5125 u20 20) u84 84),Z917,Z917⟩,⟨Z1826,Z5669,Z1826,Z1826⟩,⟨(R Z2582 u54 54),Z6886,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3611,(R Z7562 u82 82),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3831,Z7728,(R u71 Z320 71)⟩,⟨Z1217,(R (R Z5234 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u57 Z2086 57),(R (R Z5801 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z7058 u28 28),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4966,(R Z7808 u104 104),(R (R Z544 u67 67) u76 76)⟩,⟨Z1469,Z5443,Z1469,Z1469⟩,⟨Z2250,(R Z6726 u104 104),Z2250,Z2250⟩,⟨(R u57 Z3033 57),(R Z7233 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5059 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z6828,Z2428,Z2428⟩,⟨Z3437,(R Z7451 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z1025,(R (R Z5142 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨Z2640,(R Z6903 u82 82),Z2640,Z2640⟩,⟨Z3647,Z7597,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7603,(R u1 Z7 1)⟩,⟨(R Z1049 u5 5),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5706 u63 63) u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2652,(R Z6912 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z3839,(R (R Z7734 u28 28) u99 99),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5240,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),(R (R Z5813 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2826,Z7064,Z2826,Z2826⟩⟩,⟨⟨(R u12 Z551 12),Z4972,(R (R Z7818 u99 99) u104 104),(R u12 Z551 12)⟩,⟨Z1487,Z5454,Z1487,Z1487⟩,⟨(R u12 Z2255 12),(R Z6734 u82 82),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z3058 121),Z7244,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5064 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R (R Z5597 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2438,(R Z6834 u104 104),Z2438,Z2438⟩,⟨Z3446,Z7459,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,Z7639,(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5163 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z1921 u69 69),Z5730,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2678,(R Z6955 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z365 71),Z3877,(R (R Z7751 u28 28) u99 99),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z5262,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,(R (R Z5849 u63 63) u127 127),Z2157,Z2157⟩,⟨(R Z2872 u127 127),(R Z7113 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z625 u5 5),Z4993,Z7842,(R Z625 u5 5)⟩,⟨Z1556,(R (R Z5480 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2282,Z6756,Z2282,Z2282⟩,⟨(R Z3121 u122 122),(R Z7265 u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z788,(R (R Z5095 u20 20) u84 84),Z788,Z788⟩,⟨Z1753,Z5619,Z1753,Z1753⟩,⟨(R Z2480 u64 64),Z6852,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,(R (R Z7502 u28 28) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3756,Z7686,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5754,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2714 u84 84),(R Z6995 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4918 u20 20) u84 84),(R Z7771 u104 104),(R u65 Z428 65)⟩,⟨Z1370,Z5289,Z1370,Z1370⟩,⟨Z2196,(R (R Z5868 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2911,(R Z7157 u99 99),Z2911,Z2911⟩⟩,⟨⟨Z656,Z5012,Z656,Z656⟩,⟨(R Z1604 u127 127),Z5512,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2332,(R Z6783 u28 28),Z2332,Z2332⟩,⟨Z3327,(R Z7300 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5111 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1788 u3 3),(R (R Z5652 u63 63) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2542 121),Z6872,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,(R (R Z7534 u82 82) u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3805,(R Z7707 u104 104),(R Z294 u69 69)⟩,⟨Z1191,(R (R Z5221 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2031,(R (R Z5782 u63 63) u127 127),Z2031,Z2031⟩,⟨Z2758,(R Z7029 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z493,(R (R Z4936 u63 63) u127 127),Z7792,Z493⟩,⟨Z1391,(R (R Z5311 u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2237 u99 99),(R (R Z6543 u28 28) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2962 121),(R Z7203 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,Z5038,Z705,Z705⟩,⟨(R (R Z1658 u94 94) u128 128),Z5552,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2365 62),Z6806,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R Z7437 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5131 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1831,Z5677,Z1831,Z1831⟩,⟨(R u118 Z2598 118),(R Z6891 u28 28),(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3617,Z7579,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3672,(R Z7612 u99 99),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1064,(R (R Z5151 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1879,Z5714,Z1879,Z1879⟩,⟨(R Z2662 u99 99),(R Z6925 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z336 7),Z3859,(R Z7738 u28 28),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),Z5244,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2115 121),Z5820,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2838,(R Z7075 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4978 u63 63) u127 127),(R (R Z7823 u99 99) u104 104),(R u12 Z559 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5458,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2259,Z6739,Z2259,Z2259⟩,⟨Z3071,(R (R Z7250 u28 28) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5068 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R (R Z5607 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2450 u127 127),(R Z6839 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3456,Z7466,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R Z7651 u28 28),(R u1 Z44 1)⟩,⟨(R Z1100 u54 54),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1925,Z5735,Z1925,Z1925⟩,⟨(R Z2689 u20 20),Z6973,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z387,(R (R Z4904 u20 20) u84 84),(R Z7756 u28 28),Z387⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5268,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2162,Z5853,Z2162,Z2162⟩,⟨(R Z2876 u127 127),(R (R Z7132 u28 28) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z632,Z4998,(R Z7848 u104 104),Z632⟩,⟨Z1574,(R (R Z5493 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2292 u76 76),Z6760,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7273 u99 99) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z800,(R (R Z5099 u20 20) u84 84),Z800,Z800⟩,⟨Z1758,Z5625,Z1758,Z1758⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6856 u99 99),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3517,(R Z7510 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3763,(R (R Z7690 u28 28) u99 99),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5187 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z5764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2718 u84 84),Z7001,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z440,Z4923,Z7775,Z440⟩,⟨Z1375,Z5295,Z1375,Z1375⟩,⟨Z2207,(R (R Z5872 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z7173,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z667,(R (R Z5020 u63 63) u127 127),Z667,Z667⟩,⟨Z1614,Z5517,Z1614,Z1614⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6788 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3339,(R Z7353 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5115 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u121 Z2550 121),(R Z6877 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R (R Z7539 u82 82) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3823,(R Z7714 u99 99),(R Z298 u69 69)⟩,⟨(R Z1203 u20 20),Z5225,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,(R (R Z5788 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7038,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4955,Z7796,(R u12 Z503 12)⟩,⟨(R u90 Z1424 90),Z5422,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2241 u99 99),Z6716,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7211 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5046 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R (R Z5565 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,Z6812,Z2401,Z2401⟩,⟨Z3388,Z7442,Z3388,Z3388⟩⟩,⟨⟨Z961,(R (R Z5135 u20 20) u84 84),Z961,Z961⟩,⟨Z1835,Z5691,Z1835,Z1835⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,⟨Z3632,(R (R Z7590 u28 28) u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,Z7621,(R u65 Z31 65)⟩,⟨(R Z1073 u69 69),(R (R Z5155 u20 20) u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1899,Z5718,Z1899,Z1899⟩,⟨Z2666,Z6937,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z340 7),Z3863,(R Z7742 u28 28),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5249,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2123 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2851 u63 63),(R Z7083 u82 82),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4982,(R Z7828 u99 99),(R (R u12 Z570 12) u28 28)⟩,⟨(R u62 Z1509 62),Z5466,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2269,Z6744,Z2269,Z2269⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7255 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1735,Z5611,Z1735,Z1735⟩,⟨Z2454,(R (R Z6843 u28 28) u104 104),Z2454,Z2454⟩,⟨Z3471,(R Z7482 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7656,(R u65 Z65 65)⟩,⟨(R u118 Z1118 118),(R (R Z5175 u20 20) u84 84),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z1937,(R (R Z5742 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2695,Z6983,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4909 u20 20) u84 84),(R (R Z7761 u28 28) u104 104),(R u1 Z401 1)⟩,⟨Z1353,Z5275,Z1353,Z1353⟩,⟨Z2177,Z5858,Z2177,Z2177⟩,⟨Z2885,Z7141,Z2885,Z2885⟩⟩,⟨⟨(R Z646 u69 69),Z5003,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1581,(R (R Z5502 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2296,Z6766,Z2296,Z2296⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),(R Z7283 u104 104),(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5103 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1762,Z5635,Z1762,Z1762⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R (R Z7517 u82 82) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3782,(R Z7696 u28 28),(R Z268 u5 5)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2740 u54 54),Z7006,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u90 Z472 90),Z4927,(R Z7780 u99 99),(R u90 Z472 90)⟩,⟨Z1379,Z5299,Z1379,Z1379⟩,⟨Z2216,Z6041,Z2216,Z2216⟩,⟨(R u57 Z2943 57),Z7185,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z680,Z5026,Z680,Z680⟩,⟨Z1637,Z5525,Z1637,Z1637⟩,⟨(R Z2347 u125 125),(R Z6794 u82 82),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5119 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1823,(R (R Z5662 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2563,Z6883,Z2563,Z2563⟩,⟨Z3608,(R (R Z7548 u82 82) u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3827,(R Z7723 u104 104),(R u7 Z315 7)⟩,⟨(R Z1208 u20 20),Z5231,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2054,Z5796,Z2054,Z2054⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7048 u104 104),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4959,(R Z7802 u99 99),(R (R Z540 u67 67) u76 76)⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨(R u12 Z2246 12),Z6723,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3021 57),Z7227,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5055 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5581,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z6818,Z2423,Z2423⟩,⟨Z3425,(R (R Z7446 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5139 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1839,Z5696,Z1839,Z1839⟩,⟨Z2632,Z6899,Z2632,Z2632⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3706,Z7632,Z35⟩,⟨Z1077,(R (R Z5159 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1911,(R (R Z5724 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2671,Z6942,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z3873,(R Z7747 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5257 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,(R (R Z5836 u63 63) u127 127),Z2131,Z2131⟩,⟨Z2857,Z7098,Z2857,Z2857⟩⟩,⟨⟨Z609,Z4989,(R Z7834 u104 104),Z609⟩,⟨(R u62 Z1520 62),Z5474,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2274,Z6749,Z2274,Z2274⟩,⟨Z3117,(R Z7260 u104 104),Z3117,Z3117⟩⟩,⟨⟨Z774,(R (R Z5091 u20 20) u84 84),Z774,Z774⟩,⟨Z1746,Z5615,Z1746,Z1746⟩,⟨Z2472,(R Z6847 u28 28),Z2472,Z2472⟩,⟨Z3491,Z7488,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3742,Z7665,(R Z87 u82 82)⟩,⟨(R u7 Z1135 7),(R (R Z5179 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u118 Z1956 118),(R (R Z5749 u63 63) u127 127),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2703,Z6990,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4913 u20 20) u84 84),(R Z7766 u28 28),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5279,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5862 u63 63) u127 127),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7148,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z651 u69 69),Z5007,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1600,(R (R Z5508 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2310,(R Z6772 u99 99),Z2310,Z2310⟩,⟨Z3320,Z7292,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5107 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5646 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u57 Z2524 57),(R Z6865 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,(R (R Z7525 u28 28) u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z287,Z3795,Z7701,Z287⟩,⟨(R u71 Z1172 71),Z5210,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R (R Z5773 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u118 Z2748 118),Z7014,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨Z484,Z4931,(R Z7788 u104 104),Z484⟩,⟨Z1387,Z5307,Z1387,Z1387⟩,⟨Z2225,Z6191,Z2225,Z2225⟩,⟨(R u121 Z2955 121),Z7193,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5033,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1653 u94 94),Z5545,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2358 62),(R (R Z6801 u82 82) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,Z7421,Z3375,Z3375⟩⟩,⟨⟨Z932,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),Z932,Z932⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨(R Z2585 u54 54),(R Z6887 u82 82),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3613,(R Z7565 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3832,Z7729,(R u71 Z321 71)⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z5804,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7059,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R Z545 u67 67),Z4968,(R Z7810 u104 104),(R Z545 u67 67)⟩,⟨Z1470,Z5444,Z1470,Z1470⟩,⟨(R u12 Z2251 12),Z6729,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u57 Z3034 57),(R Z7238 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5060 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1706 u99 99),Z5588,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2429,(R Z6829 u28 28),Z2429,Z2429⟩,⟨Z3439,(R Z7452 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z1032,(R (R Z5143 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1860,(R (R Z5701 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2643,Z6905,Z2643,Z2643⟩,⟨Z3649,(R Z7598 u99 99),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R Z7605 u99 99),(R u1 Z15 1)⟩,⟨Z1051,(R (R Z5148 u20 20) u84 84),Z1051,Z1051⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5707 u63 63) u127 127),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2657,Z6913,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3840,(R Z7735 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1230 u84 84),Z5241,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2102 57),(R (R Z5815 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2828,(R Z7072 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z553 12),Z4973,(R Z7820 u99 99),(R u12 Z553 12)⟩,⟨Z1490,Z5455,Z1490,Z1490⟩,⟨Z2256,Z6736,Z2256,Z2256⟩,⟨(R u121 Z3059 121),Z7246,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5065 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5599,Z1720,Z1720⟩,⟨Z2440,Z6835,Z2440,Z2440⟩,⟨Z3449,(R Z7461 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7641,(R u1 Z40 1)⟩,⟨Z1087,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z1087,Z1087⟩,⟨(R Z1922 u69 69),(R (R Z5731 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2680,(R Z6957 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z366 71),Z3878,(R (R Z7752 u28 28) u99 99),(R u71 Z366 71)⟩,⟨(R u90 Z1317 90),Z5265,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2159,Z5850,Z2159,Z2159⟩,⟨(R Z2873 u127 127),Z7119,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z628,Z4994,(R Z7844 u104 104),Z628⟩,⟨Z1558,(R (R Z5487 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2285,(R Z6757 u99 99),Z2285,Z2285⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7267 u104 104),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z794,(R (R Z5096 u20 20) u84 84),Z794,Z794⟩,⟨Z1754,Z5622,Z1754,Z1754⟩,⟨Z2487,Z6853,Z2487,Z2487⟩,⟨Z3503,(R Z7503 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3759,Z7687,(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),(R (R Z5184 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨(R Z2715 u84 84),(R (R Z6996 u28 28) u104 104),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4919 u20 20) u84 84),Z7772,(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5291 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2198,Z5869,Z2198,Z2198⟩,⟨(R u118 Z2917 118),(R Z7158 u104 104),(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨(R Z1605 u127 127),Z5514,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2334,Z6784,Z2334,Z2334⟩,⟨Z3328,(R Z7302 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5112 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u3 3),Z5653,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2544 121),(R Z6874 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,(R Z7535 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3806,Z7708,(R Z295 u69 69)⟩,⟨Z1196,Z5222,Z1196,Z1196⟩,⟨Z2038,Z5784,Z2038,Z2038⟩,⟨Z2761,(R Z7030 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u12 Z497 12),Z4952,Z7793,(R u12 Z497 12)⟩,⟨Z1392,(R (R Z5312 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2238,(R Z6567 u28 28),Z2238,Z2238⟩,⟨(R u121 Z2963 121),(R Z7204 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),Z5039,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5558 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u62 Z2367 62),(R Z6808 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,(R Z7439 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5132 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1832,(R (R Z5679 u63 63) u127 127),Z1832,Z1832⟩,⟨(R (R Z2610 u82 82) u122 122),Z6892,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7613 u99 99) u104 104),(R u65 Z21 65)⟩,⟨Z1067,(R (R Z5152 u20 20) u84 84),Z1067,Z1067⟩,⟨(R Z1893 u5 5),Z5715,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2663 u99 99),(R Z6927 u104 104),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z337 7),Z3860,(R Z7739 u28 28),(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),Z5245,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5822 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,(R Z7077 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u12 Z561 12),Z4979,(R (R Z7824 u99 99) u104 104),(R u12 Z561 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5462,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),(R Z6741 u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3092 u64 64),(R (R Z7252 u28 28) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z758,(R (R Z5069 u20 20) u84 84),Z758,Z758⟩,⟨Z1729,Z5608,Z1729,Z1729⟩,⟨(R Z2451 u127 127),(R Z6840 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3458,(R (R Z7469 u99 99) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7652,(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5172 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R Z2691 u20 20),Z6978,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4906 u20 20) u84 84),(R Z7758 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5269,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2164,Z5854,Z2164,Z2164⟩,⟨(R Z2877 u127 127),Z7137,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z635,Z5000,Z7851,Z635⟩,⟨(R Z1578 u63 63),Z5496,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2293 u76 76),Z6762,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u62 Z3182 62),(R Z7274 u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z804,(R (R Z5100 u20 20) u84 84),Z804,Z804⟩,⟨Z1759,(R (R Z5631 u63 63) u127 127),Z1759,Z1759⟩,⟨(R (R Z2505 u104 104) u128 128),Z6857,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3519,(R (R Z7512 u28 28) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3776,(R (R Z7692 u28 28) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5188 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z5765,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2719,(R Z7002 u99 99),Z2719,Z2719⟩⟩,⟨⟨(R u12 Z444 12),Z4924,(R (R Z7777 u99 99) u104 104),(R u12 Z444 12)⟩,⟨Z1376,Z5296,Z1376,Z1376⟩,⟨Z2212,Z5959,Z2212,Z2212⟩,⟨(R u57 Z2940 57),Z7175,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z675,Z5021,Z675,Z675⟩,⟨(R (R Z1628 u28 28) u64 64),Z5518,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6789,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3351,(R Z7354 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5116 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u121 Z2551 121),Z6879,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z7542 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3824,(R Z7716 u99 99),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z5226,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2047,Z5789,Z2047,Z2047⟩,⟨(R u126 (R u118 Z2803 118) 126),(R Z7043 u28 28),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R Z519 u3 3),Z4956,(R (R Z7798 u99 99) u104 104),(R Z519 u3 3)⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨Z2242,(R Z6717 u82 82),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z5049,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R (R Z5571 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z6813 u104 104),Z2402,Z2402⟩,⟨Z3390,Z7443,Z3390,Z3390⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5136 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1836,(R (R Z5692 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2623,(R Z6896 u104 104),Z2623,Z2623⟩,⟨Z3633,(R Z7591 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,Z7622,(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1902,Z5719,Z1902,Z1902⟩,⟨Z2667,Z6938,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z341 7),Z3864,(R (R Z7743 u28 28) u104 104),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5250,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2125 121),Z5832,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2852,(R Z7084 u82 82),Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4984,(R Z7830 u99 99),(R (R u12 Z571 12) u28 28)⟩,⟨(R u62 Z1510 62),Z5467,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2270,Z6746,Z2270,Z2270⟩,⟨Z3105,(R Z7256 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z768,(R (R Z5088 u20 20) u84 84),Z768,Z768⟩,⟨Z1740,Z5612,Z1740,Z1740⟩,⟨Z2459,(R Z6844 u28 28),Z2459,Z2459⟩,⟨Z3472,Z7483,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7659,(R u65 Z66 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5176 u20 20) u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1945 u54 54),(R (R Z5746 u63 63) u127 127),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2697,Z6984,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4910 u20 20) u84 84),(R (R Z7762 u28 28) u104 104),(R u1 Z405 1)⟩,⟨Z1355,(R (R Z5276 u63 63) u127 127),Z1355,Z1355⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5859 u63 63) u127 127),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2888,Z7142,Z2888,Z2888⟩⟩,⟨⟨(R Z647 u69 69),Z5004,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1582,Z5503,Z1582,Z1582⟩,⟨Z2299,(R Z6769 u28 28),Z2299,Z2299⟩,⟨Z3317,(R Z7285 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5104 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨(R u57 Z2512 57),Z6861,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R Z7518 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3783,Z7697,(R Z269 u5 5)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2741 u54 54),Z7007,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z473,Z4928,(R Z7781 u99 99),Z473⟩,⟨Z1381,Z5300,Z1381,Z1381⟩,⟨Z2219,Z6043,Z2219,Z2219⟩,⟨(R u57 Z2945 57),Z7189,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z683,(R (R Z5028 u63 63) u127 127),Z683,Z683⟩,⟨Z1638,(R (R Z5531 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u62 Z2351 62),(R Z6795 u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,(R (R Z7404 u82 82) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5120 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,Z5663,Z1824,Z1824⟩,⟨Z2576,Z6884,Z2576,Z2576⟩,⟨Z3609,(R (R Z7557 u82 82) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3829,(R Z7725 u104 104),(R u7 Z316 7)⟩,⟨Z1210,Z5232,Z1210,Z1210⟩,⟨Z2055,Z5799,Z2055,Z2055⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7049,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4960,Z7804,(R (R Z541 u67 67) u76 76)⟩,⟨Z1458,Z5434,Z1458,Z1458⟩,⟨Z2248,(R Z6724 u99 99),Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z7228 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5056 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5583 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2425 u63 63),Z6821,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3427,(R (R Z7448 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5140 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1844,(R (R Z5697 u63 63) u127 127),Z1844,Z1844⟩,⟨Z2634,Z6900,Z2634,Z2634⟩,⟨Z3644,(R Z7595 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7633 u28 28),(R u1 Z36 1)⟩,⟨Z1078,(R (R Z5160 u20 20) u84 84),Z1078,Z1078⟩,⟨Z1914,Z5725,Z1914,Z1914⟩,⟨Z2672,(R (R Z6949 u28 28) u82 82),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z361 71),Z3874,(R (R Z7748 u28 28) u99 99),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5258,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R (R Z5837 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2858,Z7107,Z2858,Z2858⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4990 u63 63) u127 127),(R Z7836 u104 104),(R Z620 u5 5)⟩,⟨(R Z1521 u26 26),Z5475,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2276,Z6753,Z2276,Z2276⟩,⟨(R (R Z3118 u122 122) u128 128),Z7261,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5092 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1749,(R (R Z5616 u63 63) u127 127),Z1749,Z1749⟩,⟨(R Z2475 u64 64),Z6848,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3495,(R (R Z7491 u28 28) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3750,(R (R Z7668 u99 99) u104 104),Z141⟩,⟨(R u7 Z1137 7),(R (R Z5180 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨Z2706,Z6991,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4914 u20 20) u84 84),(R Z7767 u28 28),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z5283,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5865 u63 63) u127 127),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7153 u99 99) u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z652,Z5008,Z652,Z652⟩,⟨(R Z1601 u127 127),Z5509,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2316,(R Z6774 u104 104),Z2316,Z2316⟩,⟨Z3321,Z7294,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5108 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5648,Z1779,Z1779⟩,⟨(R u121 Z2535 121),(R Z6866 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R (R Z7530 u28 28) u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z288,Z3799,Z7703,Z288⟩,⟨(R u71 Z1174 71),Z5215,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5775,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u118 Z2749 118),(R (R Z7017 u99 99) u104 104),(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u90 Z485 90),Z4933,(R Z7789 u104 104),(R u90 Z485 90)⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨Z2228,Z6305,Z2228,Z2228⟩,⟨(R u121 Z2956 121),(R Z7197 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5034,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5547,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u62 Z2360 62),(R Z6802 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z7425,Z3376,Z3376⟩⟩,⟨⟨Z935,(R (R Z5127 u20 20) u84 84),Z935,Z935⟩,⟨Z1828,(R (R Z5671 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2586 u54 54),Z6888,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3614,(R Z7566 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3833,Z7731,(R u71 Z322 71)⟩,⟨Z1223,Z5236,Z1223,Z1223⟩,⟨(R u57 Z2093 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7060,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4969,(R Z7811 u104 104),(R u12 Z547 12)⟩,⟨Z1472,Z5445,Z1472,Z1472⟩,⟨(R u12 Z2252 12),Z6731,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3046 121),Z7239,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5061 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨Z2431,Z6831,Z2431,Z2431⟩,⟨Z3441,(R Z7456 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z1041,(R (R Z5144 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1864,Z5703,Z1864,Z1864⟩,⟨Z2644,Z6906,Z2644,Z2644⟩,⟨Z3651,(R Z7600 u104 104),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36909 ok36909)
