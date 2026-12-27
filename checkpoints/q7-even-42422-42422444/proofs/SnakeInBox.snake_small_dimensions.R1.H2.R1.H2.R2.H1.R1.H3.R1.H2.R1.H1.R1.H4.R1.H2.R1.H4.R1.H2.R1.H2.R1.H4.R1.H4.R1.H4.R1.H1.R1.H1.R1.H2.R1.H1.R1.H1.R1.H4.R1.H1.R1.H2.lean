import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s22861 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (node (lf 12819226795) (lf 7969714092754625363980) (lf 12819226795) (lf 12819226795)) (lf 12544308438262711230532) (lf 958549)) (node (node (lf 9731940489) (lf 119858310889516) (lf 9731940489) (lf 9731940489)) (node (lf 106115691372719) (lf 8191093047033168429088) (lf 106115691372719) (lf 106115691372719)) (lf 1008925627905638600) (lf 3244301)) (node (node (lf 14832345243) (lf 119860189937736) (lf 14832345243) (lf 14832345243)) (node (lf 8412670170696942895236) (lf 7969876242132420296752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15101321377) (lf 3359063)) (node (node (lf 11611185285) (lf 6051207670890045292552) (lf 11611185285) (lf 11611185285)) (lf 12249124504285601153092) (lf 66527500755045) (lf 7822257242551085383708))) (node (node (node (lf 11074084997) (lf 125358016593996) (lf 11074084997) (lf 11074084997)) (node (lf 3959873587) (lf 972878683977744396) (lf 3959873587) (lf 3959873587)) (lf 119311441748167) (lf 1693419988264583272)) (node (node (lf 14161240211) (lf 8486466144289054965814) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 7305793446681575456800) (lf 141300197744825) (lf 141300197744825)) (lf 999920078253867162) (lf 3522845)) (node (node (lf 6375858207) (lf 123158993305676) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 972886383511928902) (lf 127008023044291) (lf 127008023044291)) (lf 15504007331) (lf 3342697)) (node (node (lf 126456052433063) (lf 7231844327605877866504) (lf 126456052433063) (lf 126456052433063)) (lf 1695823) (lf 1117020816129425608) (lf 8265096193911231774748))) (node (node (node (lf 1155085) (lf 1835104) (lf 1155085) (lf 1155085)) (node (lf 135802505322647) (lf 7969732112650693017622) (lf 135802505322647) (lf 135802505322647)) (lf 9076798001593970114710) (lf 1153058409375531192)) (node (node (lf 117659959279767) (lf 8265096210403906191418) (lf 117659959279767) (lf 117659959279767)) (node (lf 13356277955) (lf 7969786163542802956324) (lf 13356277955) (lf 13356277955)) (lf 14832853205) (lf 3178801)) (node (node (lf 6510092321) (lf 8412724221582542372950) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 8560181067388035842110) (lf 57729259970569) (lf 57729259970569)) (lf 1062977070778040516) (lf 3187075)) (node (node (lf 26941055082509) (lf 7969759126551875895304) (lf 26941055082509) (lf 26941055082509)) (lf 13893214409) (lf 7315693645) (lf 105564659515436))) (node (node (node (lf 385055) (lf 105564659515436) (lf 385055) (lf 385055)) (node (lf 105015911211163) (lf 8191210135125922136086) (lf 105015911211163) (lf 105015911211163)) (lf 5973385289) (lf 17248821441)) (node (node (lf 120409073868947) (lf 9150548936441364922432) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 1044936279760633894) (lf 117111478853827) (lf 117111478853827)) (lf 122610245099727) (lf 3162439)) (node (node (lf 2885984291) (lf 720652914045222924) (lf 2885984291) (lf 2885984291)) (lf 8560262138234951729288) (lf 135805324288199) (lf 119857237147676)) (node (node (lf 1433647) (lf 7969876220142187741192) (lf 1433647) (lf 1433647)) (lf 6107619411) (lf 202317388120112) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 1572928) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 8560027917512914272268) (lf 16040583343) (lf 16040583343)) (lf 14832804051) (lf 8121147447)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (node (lf 864796144299327662) (lf 7969786161343779700768) (lf 864796144299327662) (lf 864796144299327662)) (lf 1117015867454554312) (lf 3244303)) (node (node (lf 14832345229) (lf 9150611991234194735176) (lf 14832345229) (lf 14832345229)) (node (lf 56630151028807) (lf 8560262124484747264048) (lf 56630151028807) (lf 56630151028807)) (lf 17248821465) (lf 3277151)) (node (node (lf 1026915284114751620) (lf 828744803935240200) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14832738507) (lf 8121032805) (lf 8412580074508629049372))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 7969885229540465754124) (lf 30239992635415) (lf 30239992635415)) (lf 135804250415303) (lf 141303956299961)) (node (node (lf 1286277) (lf 125356540198966) (lf 1286277) (lf 1286277)) (node (lf 141300197695665) (lf 7969885240535582031904) (lf 141300197695665) (lf 141300197695665)) (lf 1810525) (lf 3195173)) (node (node (lf 14966595743) (lf 8412679184486756958292) (lf 14966595743) (lf 14966595743)) (node (lf 1035945575462789314) (lf 999910180299456586) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 57731139018789) (lf 3482023)) (node (node (lf 11745468587) (lf 8560009900915381501960) (lf 11745468587) (lf 11745468587)) (lf 7449731143) (lf 16040960171) (lf 117658213859356))) (node (node (node (lf 9887797121270329483268) (lf 136354877866086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989974287310998) (lf 7969759134248457289750) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 66526426882133) (lf 1007709)) (node (node (lf 5972877321) (lf 117660227125306) (lf 5972877321) (lf 5972877321)) (node (lf 13624729795) (lf 7969849213937586257956) (lf 13624729795) (lf 13624729795)) (lf 15101305037) (lf 3359035)) (node (node (lf 123708011454623) (lf 9150621006130030886998) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 8560181070686570725444) (lf 128106595147973) (lf 128106595147973)) (lf 1062977070777794724) (lf 3441021)) (node (node (lf 130304007577771) (lf 8560081958509419560968) (lf 130304007577771) (lf 130304007577771)) (lf 13758963857) (lf 1941709) (lf 117659287601196))) (node (node (node (lf 1695889) (lf 7896125292435443646508) (lf 1695889) (lf 1695889)) (node (lf 4362575931) (lf 8560172038198548529174) (lf 4362575931) (lf 4362575931)) (lf 8120967257) (lf 3318163)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377182403) (lf 828759099868315690) (lf 125908377182403) (lf 125908377182403)) (lf 1008928926440472734) (lf 3342663)) (node (node (lf 15235063971) (lf 101165808181280) (lf 15235063971) (lf 15235063971)) (lf 120410416455883) (lf 127008828350631) (lf 1277980)) (node (node (lf 7449485359) (lf 7969903241739952013320) (lf 7449485359) (lf 7449485359)) (lf 14295916691) (lf 1007715) (lf 109963645616186)))) (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 828759097855049740) (lf 106114751783085) (lf 106114751783085)) (lf 14832804037) (lf 16712130775)) (node (node (lf 1319057) (lf 105565330604086) (lf 1319057) (lf 1319057)) (node (lf 860289795624386718) (lf 882806692772347936) (lf 860289795624386718) (lf 860289795624386718)) (lf 104576584825608357357961290) (lf 3490073)) (node (node (lf 2214846487) (lf 8043735291414593568844) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854519879) (lf 972881985465417790) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1859683) (lf 3490145)) (node (node (lf 10847144912193109418018) (lf 7969669054559328321544) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 112713566560397) (lf 13282196222757368004680) (lf 7896125283639350624284))) (node (node (node (lf 1122313) (lf 119861129461846) (lf 1122313) (lf 1122313)) (node (lf 105015777091751) (lf 8191048005539336503318) (lf 105015777091751) (lf 105015777091751)) (lf 122609976631447) (lf 141303956185305)) (node (node (lf 116558702723204) (lf 7527136375461634375738) (lf 116558702723204) (lf 116558702723204)) (node (lf 1153027620231119024) (lf 8781623044573571514400) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 6241869853) (lf 3227943)) (node (node (lf 12819095703) (lf 8265123246295321624660) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1044957171689521246) (lf 48933166964805) (lf 48933166964805)) (lf 107598678076773038304034852) (lf 3252619)) (node (node (lf 12550791339) (lf 7969732104954111623176) (lf 12550791339) (lf 12550791339)) (lf 1827023) (lf 130857723248810) (lf 8412724189696705167388))) (node (node (node (lf 95118293049477) (lf 7084387488397454164012) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 855785094336987158) (lf 16711622839) (lf 16711622839)) (lf 6510288983) (lf 761917)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 828755801064947750) (lf 15235375299) (lf 15235375299)) (lf 14832738461) (lf 3350935)) (node (node (lf 123708011454609) (lf 123159932829786) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147913) (lf 8560262136579375169606) (lf 128106595147913) (lf 128106595147913)) (lf 57731273252903) (lf 3383707)) (node (node (lf 130304007577765) (lf 972878683709308936) (lf 130304007577765) (lf 130304007577765)) (lf 1008919579920498832) (lf 15906480301) (lf 136350985551916))) (node (node (node (lf 113261375897744) (lf 7896161321232462676012) (lf 113261375897744) (lf 113261375897744)) (node (lf 4362575901) (lf 8781623039076013375510) (lf 4362575901) (lf 4362575901)) (lf 136903762043093) (lf 3383707)) (node (node (lf 33537319477275) (lf 112163608428616) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377215173) (lf 1044936280029069354) (lf 125908377215173) (lf 125908377215173)) (lf 1585320401457348696) (lf 3391821)) (node (node (lf 1017906985415508131) (lf 101166881923120) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14698504387) (lf 9076870068535266394310) (lf 7822194192156302082076)) (node (node (lf 4228243495) (lf 8560289124092278980616) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 679987) (lf 125356808634426)))) (node (node (node (node (lf 4630585349) (lf 1638472) (lf 4630585349) (lf 4630585349)) (node (lf 97318457409680) (lf 855785093665898508) (lf 97318457409680) (lf 97318457409680)) (lf 52232775720983) (lf 16577650871)) (node (node (lf 1269907) (lf 112162400469046) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702560) (lf 1044936279357980704) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 122610245066907) (lf 3391773)) (node (node (lf 4228112411) (lf 117661435084876) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 891820490707484740) (lf 127007083520195) (lf 127007083520195)) (lf 15369789635) (lf 3391845)) (node (node (lf 127005875364007) (lf 7969687068957837836296) (lf 127005875364007) (lf 127005875364007)) (lf 13758931085) (lf 136904835899593) (lf 8486421093999130017820))) (node (node (node (lf 109960827576452) (lf 136353804124246) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669479) (lf 8560009908611962896406) (lf 135802102669479) (lf 135802102669479)) (lf 8191327264458147414166) (lf 1153058410315186392)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (node (lf 1597507) (lf 7010528450110397169700) (lf 1597507) (lf 1597507)) (lf 6241820749) (lf 3195179)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 7969876249829001691198) (lf 48933166964745) (lf 48933166964745)) (lf 130307766132933) (lf 3449251)) (node (node (lf 26941055131685) (lf 7305658325498614562824) (lf 26941055131685) (lf 26941055131685)) (lf 16040714443) (lf 1941613) (lf 125354795368476))) (node (node (node (lf 918820095555379332) (lf 102266124582956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1531963) (lf 999900282413105174) (lf 1531963) (lf 1531963)) (lf 53332287332425) (lf 1941725)) (node (node (lf 102814874558611) (lf 112163071557696) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 891813892429758502) (lf 55530505183301) (lf 55530505183301)) (lf 123710025195727) (lf 3473729)) (node (node (lf 1008911880453079184) (lf 125359358771296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 8781695132953935151192) (lf 128107668906181) (lf 128107668906181)) (lf 128108608643239) (lf 105563585773596)) (node (node (lf 1062946280693907620) (lf 7305766411889671651336) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123158994157712) (lf 131407076245678) (lf 112162400469046))) (node (node (node (lf 3288473613) (lf 9150539918246993887276) (lf 3288473613) (lf 3288473613)) (node (lf 96111964126363120197550110) (lf 1044936278955327514) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709622493385) (lf 3260681)) (node (node (lf 10478164998020038606860) (lf 116561655005256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377182341) (lf 972878686393663536) (lf 125908377182341) (lf 125908377182341)) (lf 15101321433) (lf 3424597)) (node (node (lf 1315106069256880132) (lf 828739306377019400) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 59928551710789) (lf 9076870068535266164902) (lf 94568469331996)) (node (node (lf 11879702695) (lf 6493929530858903093260) (lf 11879702695) (lf 11879702695)) (lf 102762974726248130400632900) (lf 1859795) (lf 112163071557696))))) (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 8560009903114404757516) (lf 16040452267) (lf 16040452267)) (lf 121510599237843) (lf 2023543)) (node (node (lf 10805715085) (lf 9150593961442522431532) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372703) (lf 828753601639006240) (lf 106115691372703) (lf 106115691372703)) (lf 1117015867454570708) (lf 3260685)) (node (node (lf 10805813389) (lf 9150593976835685220424) (lf 10805813389) (lf 10805813389)) (node (lf 8412670172895966150788) (lf 8560172052492199690288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15101305049) (lf 3391835)) (node (node (lf 15369347237) (lf 6124994647185017716744) (lf 15369347237) (lf 15369347237)) (lf 12249124504285601153036) (lf 57731273498697) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 126457528238156) (lf 13221568645) (lf 13221568645)) (node (lf 1515685) (lf 1044936278015803404) (lf 1515685) (lf 1515685)) (lf 119311441748119) (lf 1693419988264583256)) (node (node (lf 1286291) (lf 117659958689846) (lf 1286291) (lf 1286291)) (node (lf 106115691323553) (lf 7969876233336327274528) (lf 106115691323553) (lf 106115691323553)) (lf 999920078253801626) (lf 3178785)) (node (node (lf 10805829787) (lf 125358016593996) (lf 10805829787) (lf 10805829787)) (node (lf 127008023109831) (lf 999907981276201030) (lf 127008023109831) (lf 127008023109831)) (lf 1859779) (lf 3285391)) (node (node (lf 1400875) (lf 7305631303900850290696) (lf 1400875) (lf 1400875)) (lf 5302214727) (lf 136355080093896) (lf 8486457122796149047324))) (node (node (node (lf 42334217805837) (lf 126459138850916) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 828753600967917590) (lf 135801968320663) (lf 135801968320663)) (lf 1777753) (lf 1007707)) (node (node (lf 963870386419851410) (lf 8486457139288823463994) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 13624713411) (lf 8560081973902582349860) (lf 13624713411) (lf 13624713411)) (lf 14832853197) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 9150593984532266614870) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745161) (lf 8560262132181328658494) (lf 57730333745161) (lf 57730333745161)) (lf 1062977070778040484) (lf 3219847)) (node (node (lf 33538393350157) (lf 7231916385199915925512) (lf 33538393350157) (lf 33538393350157)) (lf 15101190349) (lf 7315693613) (lf 109962706092076))) (node (node (node (lf 1216014783430770704) (lf 7822320301741961707564) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12752216234) (lf 8560145016600784257046) (lf 12752216234) (lf 12752216234)) (lf 8120901717) (lf 141303889002688)) (node (node (lf 837756402579759250) (lf 117660629778496) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125907571876035) (lf 1071957877524906022) (lf 125907571876035) (lf 125907571876035)) (lf 1008928926708973774) (lf 3211591)) (node (node (lf 2886000675) (lf 720652914447876108) (lf 2886000675) (lf 2886000675)) (lf 1663051) (lf 128108608413863) (lf 125354795368476)) (node (node (lf 3288719403) (lf 8560172030501967134728) (lf 3288719403) (lf 3288719403)) (lf 14430150867) (lf 1007735) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 112163608428616) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 828753600296828940) (lf 1450033) (lf 1450033)) (lf 14295916741) (lf 7986798647)) (node (node (lf 11879456905) (lf 136350985551916) (lf 11879456905) (lf 11879456905)) (node (lf 864796144299327646) (lf 8191147090228696973344) (lf 864796144299327646) (lf 864796144299327646)) (lf 1794139) (lf 3260687)) (node (node (lf 990879889489084556) (lf 125357748158536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687899719) (lf 882809992917844030) (lf 56630687899719) (lf 56630687899719)) (lf 15101272225) (lf 3318163)) (node (node (lf 1324087980348203042) (lf 7010438362724686807048) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 15906480331) (lf 7047258185) (lf 8486367050803601473564))) (node (node (node (lf 1351813) (lf 126458065109076) (lf 1351813) (lf 1351813)) (node (lf 34638307581975) (lf 8560262104693537964044) (lf 34638307581975) (lf 34638307581975)) (lf 119311441649815) (lf 136905775456473)) (node (node (lf 14295474309) (lf 126456051843126) (lf 14295474309) (lf 14295474309)) (node (lf 141300197695649) (lf 8560181050895361425440) (lf 141300197695649) (lf 141300197695649)) (lf 6510321755) (lf 3227941)) (node (node (lf 10671579287) (lf 8486466160781729382484) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575865450695) (lf 999917876880851032) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 107598678076773038304280644) (lf 3506545)) (node (node (lf 102815948431523) (lf 8781370829800298774536) (lf 102815948431523) (lf 102815948431523)) (lf 7449862223) (lf 15906463915) (lf 8265123215508996046876))) (node (node (node (lf 95118293082253) (lf 1884262) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107986675685179542) (lf 7305703369191469744150) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 5973401685) (lf 1007677)) (node (node (lf 5972959241) (lf 8412697184591615311930) (lf 5972959241) (lf 5972959241)) (node (lf 14161600707) (lf 8191210142822503530532) (lf 14161600707) (lf 14161600707)) (lf 15101304989) (lf 3391803)) (node (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564270279) (lf 8560199085085080240196) (lf 14564270279) (lf 14564270279)) (lf 1892455) (lf 3473789)) (node (node (lf 95119232770189) (lf 855785093397463048) (lf 95119232770189) (lf 95119232770189)) (lf 15101173905) (lf 1941677) (lf 119858310889516))) (node (node (node (lf 1433759) (lf 8265060173910305767468) (lf 1433759) (lf 1433759)) (node (lf 4094124077) (lf 7969885235038023893014) (lf 4094124077) (lf 4094124077)) (lf 8120901705) (lf 3350935)) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117111747322053) (lf 7969786166841337839658) (lf 117111747322053) (lf 117111747322053)) (lf 1004422578034032798) (lf 3457353)) (node (node (lf 11476983971) (lf 855771897982861344) (lf 11476983971) (lf 11476983971)) (lf 13893214411) (lf 135805726941351) (lf 6862963500321660567580)) (node (node (lf 3154468903) (lf 8560199052099731406856) (lf 3154468903) (lf 3154468903)) (lf 14698602707) (lf 1007699) (lf 112162668904506)))) (node (node (node (node (lf 106663500726404) (lf 125357748158536) (lf 106663500726404) (lf 106663500726404)) (node (lf 106114751766673) (lf 7010555458514021908492) (lf 106114751766673) (lf 106114751766673)) (lf 990910679573217476) (lf 16712130743)) (node (node (lf 1450129) (lf 109963377180726) (lf 1450129) (lf 1450129)) (node (lf 1581121) (lf 891813892027105312) (lf 1581121) (lf 1581121)) (lf 104576584825608357357961242) (lf 3522841)) (node (node (lf 4228128799) (lf 8412670172889455689804) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511682) (lf 999903583229689918) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 6913040483) (lf 3514795)) (node (node (lf 100617059360931) (lf 8559964864919107715080) (lf 100617059360931) (lf 100617059360931)) (lf 121509793849485) (lf 136904835916005) (lf 8043699236229295472668))) (node (node (node (lf 4899086345) (lf 123159664394326) (lf 4899086345) (lf 4899086345)) (node (lf 105015777091735) (lf 6493974572352735019030) (lf 105015777091735) (lf 105015777091735)) (lf 118211661586583) (lf 141303956185273)) (node (node (lf 1237015) (lf 7822284280641524072506) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119008) (lf 8560289137286418513952) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6510321749) (lf 3309863)) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1071978769453793374) (lf 57729259987013) (lf 57729259987013)) (lf 128108474425541) (lf 3375481)) (node (node (lf 12550758563) (lf 8560027915313891016712) (lf 12550758563) (lf 12550758563)) (lf 1958095) (lf 130857723052202) (lf 8486511165991677591580))) (node (node (node (lf 112711552835717) (lf 7527109346167288709164) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 882806692101259286) (lf 136902151184567) (lf 136902151184567)) (lf 66526426882121) (lf 14020074998952721350716)) (node (node (lf 10404224882845128286226) (lf 126456320278586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8338874188302428700867) (lf 828759099599880230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332690034775) (lf 3375425)) (node (node (lf 864779649745649808) (lf 125358956118106) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270277) (lf 8560289158177139441734) (lf 14564270277) (lf 14564270277)) (lf 61029808136231) (lf 94568469331996)) (node (node (lf 130304007577741) (lf 999900281473581064) (lf 130304007577741) (lf 130304007577741)) (lf 113263389507728) (lf 1957999) (lf 1409068))) (node (node (node (lf 1187857) (lf 8043735273822407524396) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 828753601236353050) (lf 4094009373) (lf 4094009373)) (lf 123709622509769) (lf 3178761)) (node (node (lf 51129505521691) (lf 7896161336625625464904) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571875973) (lf 7231979454286396899370) (lf 125907571875973) (lf 125907571875973)) (lf 12986944728738600517664) (lf 3457357)) (node (node (lf 1351717) (lf 6051162634893771505672) (lf 1351717) (lf 1351717)) (lf 981897982156300482) (lf 9076870068535266394278) (lf 8043555121041219354652)) (node (node (lf 7449468967) (lf 8781695088973470040072) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 111830139851395718072385586) (lf 126456320278586)))) (node (node (node (node (lf 2483134469) (lf 116561923440716) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544912) (lf 882806691430170636) (lf 864788446912544912) (lf 864788446912544912)) (lf 52232641372183) (lf 1117028512710705334)) (node (node (lf 1728659) (lf 8043735279319965663286) (lf 1728659) (lf 1728659)) (node (lf 1441187618913386528) (lf 1071957877122252832) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 122610245001371) (lf 3440925)) (node (node (lf 6375596059) (lf 8265123241897275113548) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 972885284000301124) (lf 118211393167559) (lf 118211393167559)) (lf 15369789603) (lf 3424613)) (node (node (lf 100067236438178) (lf 6493974564656153624584) (lf 100067236438178) (lf 100067236438178)) (lf 14832738445) (lf 1117020816129425608) (lf 9150503880653881835548))) (node (node (node (lf 109960827576452) (lf 1753174) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669463) (lf 8781370837496880168982) (lf 135802102669463) (lf 135802102669463)) (lf 9076798002144061571222) (lf 1153058410315186360)) (node (node (lf 100066162565266) (lf 8043699252721969889338) (lf 100066162565266) (lf 100066162565266)) (node (lf 4765294659) (lf 7969759141945038684196) (lf 4765294659) (lf 4765294659)) (lf 6241820701) (lf 3244331)) (node (node (lf 4362346525) (lf 9150621005030519259220) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 8191237178713918963774) (lf 57729259986953) (lf 57729259986953)) (lf 130307766132901) (lf 3473785)) (node (node (lf 26941055131661) (lf 7969741112153366380552) (lf 26941055131661) (lf 26941055131661)) (lf 14966972615) (lf 893029) (lf 126454307012636))) (node (node (node (lf 918828891648401540) (lf 7527136367765052981292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 94905178124558541550665770) (lf 1044936278686892054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66526963769429) (lf 17181802716)) (node (node (lf 120407060603027) (lf 7896161332227578953792) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 909828290939273254) (lf 55531042054213) (lf 55531042054213)) (lf 123710025195679) (lf 3506497)) (node (node (lf 1008911880453062800) (lf 126458870415456) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 15638143177) (lf 135805726957799) (lf 112160655638556)) (node (node (lf 1062946280693907596) (lf 7969849198544423469064) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1728595) (lf 7449944113) (lf 116560447045686))) (node (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (node (lf 106115691405495) (lf 8191210137324945391642) (lf 106115691405495) (lf 106115691405495)) (lf 136904298930389) (lf 3326217)) (node (node (lf 10478164998020239958028) (lf 8265105225299742343240) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8412670172896167502018) (lf 1044936280431722544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 141302345490649) (lf 3473749)) (node (node (lf 11611185315) (lf 7969624018563054534664) (lf 11611185315) (lf 11611185315)) (lf 42336231399437) (lf 9076870067985174806694) (lf 100066027552796)) (node (node (lf 12819243183) (lf 7969669056758351577100) (lf 12819243183) (lf 12819243183)) (lf 12544308438262711230546) (lf 16510632146) (lf 116561118134336))))) (node (node (node (node (node (lf 548899) (lf 126456722931776) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 7010501415318493364236) (lf 12819226791) (lf 12819226791)) (lf 119311307530437) (lf 8121147495)) (node (node (lf 11879456909) (lf 123156845821996) (lf 11879456909) (lf 11879456909)) (node (lf 105015911309487) (lf 8560036935707285307424) (lf 105015911309487) (lf 105015911309487)) (lf 1117012018962530504) (lf 3162383)) (node (node (lf 14832378013) (lf 123158724870216) (lf 14832378013) (lf 14832378013)) (node (lf 8412670172896167501956) (lf 7969885249331675054128) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123709890961569) (lf 3440987)) (node (node (lf 125905692565637) (lf 6272568599774962565128) (lf 125905692565637) (lf 125905692565637)) (lf 12249124504285601103884) (lf 8121032807) (lf 7527136358968959959068))) (node (node (node (lf 1155205) (lf 136353133035596) (lf 1155205) (lf 1155205)) (node (lf 1507492) (lf 7231979437793722482700) (lf 1507492) (lf 1507492)) (lf 122610110881991) (lf 1693419988130267224)) (node (node (lf 14295474323) (lf 8486511180285328752694) (lf 14295474323) (lf 14295474323)) (node (lf 141300197744801) (lf 8191237162221244547104) (lf 141300197744801) (lf 141300197744801)) (lf 990912328639266970) (lf 3211553)) (node (node (lf 10805829783) (lf 126457528238156) (lf 10805829783) (lf 10805829783)) (node (lf 963883583378350274) (lf 1044943977549987910) (lf 963883583378350274) (lf 963883583378350274)) (lf 1859747) (lf 3408241)) (node (node (lf 10994520702001000833058) (lf 7969714090555602108424) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6375989323) (lf 136355080077512) (lf 9150539909450900865052))) (node (node (node (lf 9887652997286160605188) (lf 136354743648356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 855785096552431766) (lf 7969741119849947774998) (lf 855785096552431766) (lf 855785096552431766)) (lf 53332287348821) (lf 1007675)) (node (node (lf 2214780937) (lf 9150539925943575281722) (lf 2214780937) (lf 2214780937)) (node (lf 14161584323) (lf 855785095276511268) (lf 14161584323) (lf 14161584323)) (lf 14832853149) (lf 3244337)) (node (node (lf 106113677910173) (lf 123159664394326) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101532535098123534404) (lf 8560289153779092930622) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1044961022799544484) (lf 3391869)) (node (node (lf 90673421238059478307651620) (lf 7305703361494888349704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15101190345) (lf 7315497005) (lf 112161729380396))) (node (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 12752216218) (lf 7305793441184017317910) (lf 12752216218) (lf 12752216218)) (lf 66526963769417) (lf 3187075)) (node (node (lf 981871590655615122) (lf 8412724209487914467392) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 117111747289283) (lf 7969876236634862157862) (lf 117111747289283) (lf 117111747289283)) (lf 1008928926708973726) (lf 3227975)) (node (node (lf 11208532131) (lf 792721503199559712) (lf 11208532131) (lf 11208532131)) (lf 12175256455500821782594) (lf 131407143526599) (lf 126454307012636)) (node (node (lf 3288719399) (lf 7969885227341442498568) (lf 3288719399) (lf 3288719399)) (lf 14698586323) (lf 974947) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 7969759128750899150860) (lf 4362477613) (lf 4362477613)) (lf 14832836821) (lf 7986667575)) (node (node (lf 1187977) (lf 102266795671606) (lf 1187977) (lf 1187977)) (node (lf 864796144299262110) (lf 8560081971703559094304) (lf 864796144299262110) (lf 864796144299262110)) (lf 51133398212635) (lf 3293455)) (node (node (lf 1302559) (lf 9150620998433449492552) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419458) (lf 891817192172601406) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 17248821409) (lf 3408225)) (node (node (lf 1324114368627269666) (lf 7231799291609604079624) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13758980237) (lf 66527500738633) (lf 105563585773596))) (node (node (node (lf 1613957) (lf 136353669906516) (lf 1613957) (lf 1613957)) (node (lf 11437512784544503578662) (lf 7010456384819777716246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 135804250415255) (lf 136905775456441)) (node (node (lf 1745053) (lf 136351656640566) (lf 1745053) (lf 1745053)) (node (lf 141300197630113) (lf 8191327234213792120864) (lf 141300197630113) (lf 141300197630113)) (lf 6241869909) (lf 3162407)) (node (node (lf 12819095707) (lf 9150548947436481200212) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442498) (lf 1044953873154637912) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 107598678076773038304280612) (lf 3359091)) (node (node (lf 11611234467) (lf 6272631650169745866760) (lf 11611234467) (lf 11611234467)) (lf 1695947) (lf 16040681643) (lf 8412697168098940895260))) (node (node (node (lf 112710479126669) (lf 2031736) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974220062870) (lf 7969786155846221561878) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332287348809) (lf 893021)) (node (node (lf 153937533730838) (lf 119859250413626) (lf 153937533730838) (lf 153937533730838)) (node (lf 15235342531) (lf 8560181053094384680996) (lf 15235342531) (lf 15235342531)) (lf 14832804045) (lf 3440955)) (node (node (lf 123705863938193) (lf 136353804124246) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638012103) (lf 8560262135479863541828) (lf 15638012103) (lf 15638012103)) (lf 61029942616135) (lf 3506557)) (node (node (lf 130303739125925) (lf 882806691161735176) (lf 130303739125925) (lf 130303739125925)) (lf 15101141137) (lf 15906676941) (lf 123156845821996))) (node (node (node (lf 1695903) (lf 8412634126500250615852) (lf 1695903) (lf 1695903)) (node (lf 4094124061) (lf 8560181045397803286550) (lf 4094124061) (lf 4094124061)) (lf 123709622509781) (lf 3482023)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 8560081977201117233194) (lf 125907840344261) (lf 125907840344261)) (lf 1843297) (lf 3162443)) (node (node (lf 15235080355) (lf 972865488294707232) (lf 15235080355) (lf 15235080355)) (lf 13758980291) (lf 131407143297191) (lf 7084324429206577840156)) (node (node (lf 4228243499) (lf 8560262102494514708488) (lf 4228243499) (lf 4228243499)) (lf 14430134467) (lf 811091) (lf 116560715481146)))) (node (node (node (node (lf 872488965) (lf 126457259802696) (lf 872488965) (lf 872488965)) (node (lf 864788446912544912) (lf 7969786150348663422988) (lf 864788446912544912) (lf 864788446912544912)) (lf 1761367) (lf 16577781975)) (node (node (lf 1812127763) (lf 7822338321638029361206) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 972878685319921696) (lf 35738356162593) (lf 35738356162593)) (lf 104576584816600607743361050) (lf 3195163)) (node (node (lf 6375612447) (lf 8486457149184428113996) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 1044939579503476798) (lf 113812943986883) (lf 113812943986883)) (lf 15504023779) (lf 3539297)) (node (node (lf 127005338427555) (lf 8781325793804024987656) (lf 127005338427555) (lf 127005338427555)) (lf 14832738501) (lf 128108608659657) (lf 8265060165114212745244))) (node (node (node (lf 1188989885118226436) (lf 125358687682646) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 135802505339063) (lf 828750302432985110) (lf 135802505339063) (lf 135802505339063)) (lf 135804653068487) (lf 141303956054201)) (node (node (lf 5838921751) (lf 9150449853951027707962) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231053472) (lf 8781650066171335786528) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6510321741) (lf 3326247)) (node (node (lf 14966841503) (lf 9150593983432754987092) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1071984267011932264) (lf 40136939708425) (lf 40136939708425)) (lf 128108474425509) (lf 3408249)) (node (node (lf 837765199746654370) (lf 828753600028393480) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893198023) (lf 129757540335786) (lf 9150593952646429409308))) (node (node (node (lf 112711552966797) (lf 7822257251347178405932) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711688377) (lf 891813891356016662) (lf 16711688377) (lf 16711688377)) (lf 5973401673) (lf 2105581)) (node (node (lf 10404368998033204142098) (lf 136351925076026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1613893) (lf 855785095410728998) (lf 1613893) (lf 1613893)) (lf 105784551419033653416149022) (lf 3408193)) (node (node (lf 1008894837821505680) (lf 126458467762266) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012101) (lf 8560262138778398425162) (lf 15638012101) (lf 15638012101)) (lf 131407277777123) (lf 100066027552796)) (node (node (lf 130303739076749) (lf 1044936277747367944) (lf 130303739076749) (lf 130303739076749)) (lf 123159128408208) (lf 16040911055) (lf 105565330604086))) (node (node (node (lf 1140957193) (lf 8265096202707324796972) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 855785094605422618) (lf 1564735) (lf 1564735)) (lf 136904298930391) (lf 3211529)) (node (node (lf 51129237069837) (lf 8265096218100487585864) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377247941) (lf 8560262121186212380714) (lf 125908377247941) (lf 125908377247941)) (lf 1585320401323098144) (lf 3490125)) (node (node (lf 1315075282931302404) (lf 6272523563778688778248) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1679437) (lf 8781695141208057757862) (lf 8264916049926136627228)) (node (node (lf 7449600047) (lf 6051207673089068548108) (lf 7449600047) (lf 7449600047)) (lf 8043744303020015894674) (lf 2023651) (lf 1523770)))) (node (node (node (node (lf 9463472261) (lf 117661435084876) (lf 9463472261) (lf 9463472261)) (node (lf 105564995960976) (lf 891813890684928012) (lf 105564995960976) (lf 105564995960976)) (lf 103367511432038939215151126) (lf 2039929)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 7969849211738563002400) (lf 106115691389105) (lf 106115691389105)) (lf 120410684874907) (lf 3473693)) (node (node (lf 4228112407) (lf 8412697194487219961932) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 1044942878038360132) (lf 127008023060679) (lf 127008023060679)) (lf 1892579) (lf 3457381)) (node (node (lf 126455515504802) (lf 828750301493461000) (lf 126455515504802) (lf 126455515504802)) (lf 15906480269) (lf 136355080093924) (lf 112160655638556))) (node (node (node (lf 13422895236) (lf 1785946) (lf 13422895236) (lf 13422895236)) (node (lf 105015642742935) (lf 6272631657866327261206) (lf 105015642742935) (lf 105015642742935)) (lf 9076770979996205891734) (lf 1153058410315055288)) (node (node (lf 117658348609682) (lf 112162668904506) (lf 117658348609682) (lf 117658348609682)) (node (lf 5033730115) (lf 8560054952304818077732) (lf 5033730115) (lf 5033730115)) (lf 6241755165) (lf 3309867)) (node (node (lf 6509830173) (lf 126458065109076) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745221) (lf 8560172060188781084734) (lf 57730333745221) (lf 57730333745221)) (lf 128108474179749) (lf 3506553)) (node (node (lf 24741897609229) (lf 8560036922513145774088) (lf 24741897609229) (lf 24741897609229)) (lf 16040714439) (lf 893005) (lf 136349911810076))) (node (node (node (lf 918828892453732493) (lf 7822284272944942678060) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 94905178124558541550665754) (lf 1071957876451164182) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510288981) (lf 17249018081)) (node (node (lf 120409073885339) (lf 9150539929242110165056) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 972878685722574886) (lf 55531042086981) (lf 55531042086981)) (lf 123710025162959) (lf 3522881)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (lf 14564270217) (lf 131407277777095) (lf 116558702215196)) (node (node (lf 1062944631225090188) (lf 8560145008904202862600) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5839167571) (lf 202317522370664) (lf 117659958689846))) (node (node (node (lf 3288473609) (lf 9150548925446248644652) (lf 3288473609) (lf 3288473609)) (node (lf 106115691405487) (lf 8560172040397571784730) (lf 106115691405487) (lf 106115691405487)) (lf 136903762026697) (lf 3178765)) (node (node (lf 10805813403) (lf 9150548940839411433544) (lf 10805813403) (lf 10805813403)) (node (lf 7822338331541218279556) (lf 7969849220534656024624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123710025179297) (lf 3490133)) (node (node (lf 125905692565667) (lf 8559919828922833928200) (lf 125905692565667) (lf 125905692565667)) (lf 51132458688525) (lf 1908841) (lf 7084387479601361141788)) (node (node (lf 16040468655) (lf 8559964867118130970636) (lf 16040468655) (lf 16040468655)) (lf 12544308436063486623812) (lf 991349) (lf 117660629778496))))) (node (node (node (node (node (lf 1204357) (lf 136352327729216) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 7969732107153134878732) (lf 16040452263) (lf 16040452263)) (lf 14564368595) (lf 8121147479)) (node (node (lf 1187981) (lf 125355869110316) (lf 1187981) (lf 1187981)) (node (lf 105015911309471) (lf 828759099197227040) (lf 105015911309471) (lf 105015911309471)) (lf 1117015867454570696) (lf 3211535)) (node (node (lf 121506840682637) (lf 8486529204579442917448) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 8560181059691454447664) (lf 1630279) (lf 1630279)) (lf 15101304993) (lf 3490139)) (node (node (lf 15369281669) (lf 6493929528659879837704) (lf 15369281669) (lf 15369281669)) (lf 13758980293) (lf 7047274569) (lf 7822284264148849655836))) (node (node (node (lf 11074117765) (lf 1671244) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 8560172032700990390284) (lf 1499191) (lf 1499191)) (lf 122610110881943) (lf 141303956299993)) (node (node (lf 1745043) (lf 123157516910646) (lf 1745043) (lf 1745043)) (node (lf 106115288670369) (lf 8560172043696106668064) (lf 106115288670369) (lf 106115288670369)) (lf 999919527894007962) (lf 3277089)) (node (node (lf 12819112095) (lf 8265105231896812109908) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177416278210) (lf 1071965575314260038) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1876069) (lf 3457393)) (node (node (lf 1342097980676988962) (lf 8191075019440519381000) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6375989319) (lf 16040960203) (lf 116558702215196))) (node (node (node (lf 9887797112474236461060) (lf 1867876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1107989974287311014) (lf 6494019608349008805910) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 48934106603593) (lf 1007725)) (node (node (lf 5972959255) (lf 116560715481146) (lf 5972959255) (lf 5972959255)) (node (lf 15235326147) (lf 7231979450987862016036) (lf 15235326147) (lf 15235326147)) (lf 15101305045) (lf 3359031)) (node (node (lf 123705863954589) (lf 125358687682646) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512069) (lf 7969885260326791331908) (lf 13490512069) (lf 13490512069)) (lf 1062975421309026468) (lf 3416479)) (node (node (lf 97318390292645) (lf 7969786148149640167432) (lf 97318390292645) (lf 97318390292645)) (lf 15101173961) (lf 1941733) (lf 116559775957036))) (node (node (node (lf 1433745) (lf 7822338316140471222316) (lf 1433745) (lf 1433745)) (node (lf 12550750362) (lf 7969876227838769135638) (lf 12550750362) (lf 12550750362)) (lf 6510288969) (lf 3219847)) (node (node (lf 981886983952629915) (lf 8486511185782886891584) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125907840311491) (lf 8560262118987189125158) (lf 125907840311491) (lf 125907840311491)) (lf 1008928926708908190) (lf 3293511)) (node (node (lf 11476967587) (lf 792721503602212896) (lf 11476967587) (lf 11476967587)) (lf 1486230763086635074) (lf 131407143526567) (lf 136349911810076)) (node (node (lf 4228259887) (lf 8560181037701221892104) (lf 4228259887) (lf 4228259887)) (lf 14295916739) (lf 974931) (lf 1490998)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 8560054939110678544396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14564368581) (lf 16712130791)) (node (node (lf 11879587985) (lf 7379562420672666271798) (lf 11879587985) (lf 11879587985)) (node (lf 864796144030826654) (lf 855785095008075808) (lf 864796144030826654) (lf 864796144030826654)) (lf 52232909840411) (lf 3326223)) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347394) (lf 909831590682116158) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9445746397716005191840) (lf 3440993)) (node (node (lf 1324114369164197927) (lf 7305586267904576503816) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 121509793849541) (lf 8121032777) (lf 7822338307344378200092))) (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578646) (lf 7969687076654419230742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122609976631495) (lf 136905775325369)) (node (node (lf 1745029) (lf 7379562422871689527354) (lf 1745029) (lf 1745029)) (node (lf 869299194036617376) (lf 8560262115688654241824) (lf 869299194036617376) (lf 869299194036617376)) (lf 6241869901) (lf 3211559)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1071975470918910040) (lf 1646665) (lf 1646665)) (lf 107598678058756990325784612) (lf 3506547)) (node (node (lf 12550774955) (lf 6493992579054663139336) (lf 12550774955) (lf 12550774955)) (lf 1695943) (lf 130857723248842) (lf 119857237147676))) (node (node (node (lf 112711552868493) (lf 100067101294636) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953526455) (lf 8560081966206000955414) (lf 12953526455) (lf 12953526455)) (lf 66526963769431) (lf 892989)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8560262117887677497380) (lf 14161633475) (lf 14161633475)) (lf 14832803997) (lf 3244351)) (node (node (lf 123708011454621) (lf 8412724223781565628506) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107668906183) (lf 8560289157077627813956) (lf 128107668906183) (lf 128107668906183)) (lf 61029942616103) (lf 3539325)) (node (node (lf 97318390243469) (lf 891813890416492552) (lf 97318390243469) (lf 97318390243469)) (lf 123159128408264) (lf 15906676909) (lf 125355869110316))) (node (node (node (lf 1695919) (lf 112161729380396) (lf 1695919) (lf 1695919)) (node (lf 4362575917) (lf 8560262110191096102934) (lf 4362575917) (lf 4362575917)) (lf 119311441764553) (lf 3514795)) (node (node (lf 18143888236557) (lf 136352327729216) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 855785095679164458) (lf 112713432342661) (lf 112713432342661)) (lf 53332690018337) (lf 3195211)) (node (node (lf 15235113123) (lf 972865488697360416) (lf 15235113123) (lf 15235113123)) (lf 14698520779) (lf 135805189808295) (lf 7527046286976412385308)) (node (node (lf 7449468971) (lf 8781623031379431981064) (lf 7449468971) (lf 7449468971)) (lf 14430134419) (lf 811059) (lf 117660227125306)))) (node (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (node (lf 105564995961004) (lf 8560081960708442816524) (lf 105564995961004) (lf 105564995961004)) (lf 52232775721031) (lf 16577781943)) (node (node (lf 1237139) (lf 8043699250522946633782) (lf 1237139) (lf 1237139)) (node (lf 1441187619047702576) (lf 999900283084193824) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 122610245066955) (lf 3244315)) (node (node (lf 2080595991) (lf 116561923440716) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 1071961177267748926) (lf 118210990497987) (lf 118210990497987)) (lf 1876195) (lf 3375461)) (node (node (lf 127005875298467) (lf 828747002958528520) (lf 127005875298467) (lf 127005875298467)) (lf 15906480325) (lf 136904835915977) (lf 8412634117704157593628))) (node (node (node (lf 9664798852) (lf 126458199326806) (lf 9664798852) (lf 9664798852)) (node (lf 101717107859607) (lf 7010483406417541988374) (lf 101717107859607) (lf 101717107859607)) (lf 9076798002144061571270) (lf 136904835801273)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027619828400288) (lf 828753601907441700) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 6510321693) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745223) (lf 7305793463174249873470) (lf 57730333745223) (lf 57730333745223)) (lf 125909316706469) (lf 3424633)) (node (node (lf 1417261) (lf 7231871349203642138632) (lf 1417261) (lf 1417261)) (lf 14966972619) (lf 130857051963562) (lf 123155772080156))) (node (node (node (lf 774704907479523460) (lf 9150422824656682041388) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 136352328261814) (lf 972878684648833046) (lf 136352328261814) (lf 136352328261814)) (lf 8120901719) (lf 2105565)) (node (node (lf 102815008792731) (lf 109964048269376) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 882806693175001126) (lf 46734412161093) (lf 46734412161093)) (lf 123710025195735) (lf 3440961)) (node (node (lf 1008911880453079196) (lf 136354072559706) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490495625) (lf 8560289168072744091736) (lf 13490495625) (lf 13490495625)) (lf 128108608643271) (lf 102265050841116)) (node (node (lf 792728653582860428) (lf 7231979435594699227144) (lf 792728653582860428) (lf 792728653582860428)) (lf 123159128375440) (lf 16040911023) (lf 109963377180726))) (node (node (node (lf 2214731789) (lf 8412670155297269645356) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 972878684917268506) (lf 35738356244535) (lf 35738356244535)) (lf 136903762043081) (lf 3227913)) (node (node (lf 10478164998020239958042) (lf 9150539933640156676168) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125907840311429) (lf 855785096081817648) (lf 125907840311429) (lf 125907840311429)) (lf 15101321437) (lf 3391829)) (node (node (lf 10773348923200854310916) (lf 6493884492663606050824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 51132458688581) (lf 9076843046387410583718) (lf 9150359765465805717532)) (node (node (lf 11879702699) (lf 6272568601973985820684) (lf 11879702699) (lf 11879702699)) (lf 1744981) (lf 2023635) (lf 109964048269376)))) (node (node (node (node (lf 1122437) (lf 119860458373196) (lf 1122437) (lf 1122437)) (node (lf 105564995944592) (lf 909828289194442764) (lf 105564995944592) (lf 105564995944592)) (lf 103367511405016791359471638) (lf 13872496543863466164312)) (node (node (lf 14161207443) (lf 8265105215404137693238) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389089) (lf 8191210140623480274976) (lf 106115691389089) (lf 106115691389089)) (lf 999920078253867210) (lf 3490077)) (node (node (lf 6375596055) (lf 119860458373196) (lf 6375596055) (lf 6375596055)) (node (lf 118211393151171) (lf 1071964475802632260) (lf 118211393151171) (lf 118211393151171)) (lf 15504007363) (lf 3506533)) (node (node (lf 126456052375714) (lf 7010483398720960593928) (lf 126456052375714) (lf 126456052375714)) (lf 8707854107422429315212) (lf 128108541542600) (lf 8043735265026314502172))) (node (node (node (lf 13422952585) (lf 136354475212896) (lf 13422952585) (lf 13422952585)) (node (lf 135802505322663) (lf 6493992586751244533782) (lf 135802505322663) (lf 135802505322663)) (lf 9076798002144061472918) (lf 1121531562716496056)) (node (node (lf 117659959222418) (lf 8043735281518988918842) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033746499) (lf 7010555471708161441828) (lf 5033746499) (lf 5033746499)) (lf 15101305051) (lf 3391789)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 7969885257028256448574) (lf 48933166948361) (lf 48933166948361)) (lf 130307497435301) (lf 3539321)) (node (node (lf 33538124898317) (lf 6494019600652427411464) (lf 33538124898317) (lf 33538124898317)) (lf 16040845519) (lf 892973) (lf 100067101294636))) (node (node (node (lf 918828892453707908) (lf 9150449846254446313516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 94905178115550791936065562) (lf 7969849206241004863510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 66526426865737) (lf 17249018049)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (node (lf 112713432342723) (lf 999900283486847014) (lf 112713432342723) (lf 112713432342723)) (lf 123710025162911) (lf 3547567)) (node (node (lf 2617548835) (lf 9150621013826612281444) (lf 2617548835) (lf 2617548835)) (lf 15638012041) (lf 131407277777063) (lf 117658213859356)) (node (node (lf 1062946280693858444) (lf 7305793433487435923464) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6107603027) (lf 1657385143260479536) (lf 123157516910646))) (node (node (node (lf 3288604689) (lf 117659287601196) (lf 3288604689) (lf 3288604689)) (node (lf 106115691405471) (lf 7969732118148251156512) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930377) (lf 3195149)) (node (node (lf 10537361549) (lf 117661166649416) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 7305793455477668479024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17248821471) (lf 3539285)) (node (node (lf 15369281699) (lf 5682272789415183171592) (lf 15369281699) (lf 15369281699)) (lf 51132458639373) (lf 7047274597) (lf 7527109337371195686940)) (node (node (lf 11745452199) (lf 828750301761896460) (lf 11745452199) (lf 11745452199)) (lf 12544308438262509879364) (lf 958565) (lf 119859653066816))))))
set_option maxRecDepth 524288 in
private def p22861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d201dc08d007531b61d7832498d7019c032828c83ab075432d4109810e04241cd805898d30b0417e4c6780220bfa632cba30311318e10485d88d471a8c0a14c61877a139262fc021006d31761d7832c980b172c0ec4beb824e054a5d7c5bb0de11d462e4865a8e9f021c1cc805a8e9b02440aa47478ca61b7414c4745858e0b142fd474384120a3a278c74b0e2213c23a0c1e50e6301e400d81c118011cb604883d08e531ca405e46bb8d76304c5f547298c32091a391c18f180a0c3a389c4cf175d1ab60f586ac8923190c248452f8bfe14ba1fec60107f91006300840087ff18041ff43fb8c020fea310c5fd0c411256321849484bf191412f425d8c8a0972312c5fd0c490fe630083f8838b09bc0e245318bfe14c2295c5ff0a5514b62ff852c8de31d1c3a246ed8e8e1bc235fc7470d7d1a663a386988d571cc435546858e821a1236fc7410dd91b7636f86dc8d431b7c35046938dbe1a4a388c7130e211c1e38987068dfb1c4c37e46f58e261bd234fc7130d3d1bce39486f28dd71ca4375471d8e521c72390c7510e591b4636887208e131c8c38446a78e461a9a354c7430d51194e3a786528e971d3432947458e8a194a3a4c74b0ca51cbe3a486528be71cbc2f9472d8e5a17ca249c64309252f6e3088bda972302445c84ba185922e8260bc209182d316e291801298b319845b74c1f88ee184431c4bff812e307c05d46b997fe1ae262bc66116e113f609484fd02a93156280815698a7139c2748c5187d61292627c5cb03b51b3e04883d28d631ac439886ce989b01e40e0801b00891b860b281888d17020c37040638d16018a5cbc021172d312e04983af00e119a60498c42810319a4024401d803a0202624c4fd08791bbe34a867280bb021c02e468780c61bbc3434beb83d62faa377c7430ddd311e0fb8070988b023c0aa4c43876201c2620c015009130fe034821c8d131a240314c3d8cd20112344c6890cee00d2069c09501a530ee2078488987301940358218986f083440446858d0a018a61ac06500d60872385c12517e51af638586bc9863025c6184c3380de0f5a618c133084e02f2374c6d10dd119a63348062892712ac1f084d3092530be2698958985b07ec14646cb8e8e1b2a615c24f049130a604281cf04291ace04281cf0d65309e39b86d6984b07e40cd4c238c42308632987350e8e1d1260fc06517f9188e2fe83df08c612b4311466f8cde1bf260ec1f917c51c0e3a387028e73050427a46d3813203aa364c6c90ea21b4a39bc7390e6d1a3634680628def1d1c37b4671852e19c43644c1b8b022dd25fcc08317f130660108c0e982f0ecc0384bef82622fba35bc7410d6d305609a807098271cc4358408981122ff2608c01f181f023401b46778e6219da606c13104662fca040c081006d302e03682908cff1d0c33f4c03810e1ace01380568d5b058c60181a70d1f1abc3a186b88cd7053c15b46698d0a1d0433e46658dd2018c335868e80071ab435986650cd219cc373800298131a240314003800600d2603c063061e1a24372c7310dc93016359870b0dcd300e0b1818c98030114107867f17ff1d0c3614bfd803e00da5fdc3ad00e1000e001830e97f3040c5f44bf7868e0bfa370c10302a5022e015808a8d2b1d0437046678d2a199c5fac68700c52fce04b80ba97e319a43594bef846602ea5f6c6b300c619a43464beb82c6062a5f4c02500ad2f9e033829097cb08145f1c16503351c9e102866d82ca0672145c66d0e4d00e6011803885130a2c035828897c301b41464bdf85d62f76266841297b711c431e4bd982da17ea5ebc5970c71188e1fd86fd0c4619be337873c8da71b4c14c4bd581a203da5e9c20b052d2f4609c82b6979f184c128863c979b184c32f82530c792f2e5d180128ce319c43694bc982ce009c0c44bc78da61b1e3a886c6978b01bc2744bc3826a0a3a5e0c5fd0c452efe261865a845f02d41174bbd8d361be639c86f89777024415b46918cde1a425dcc02b03111c063a88700883b183422880b508392ede10081b48e1f11ec32e863887b313c439b87390e1d0f3e1e7806907b12ed62a0865908252ece003800f05f92ec60b382668117022c01b4baf8cae131c0ab8155024e0ac221fc2c9087d2eb632e86409757019403484e6975301a40368154974f0c9c5d2c5570ac217ea38dc6530e361ce43a44ba382d217ea5d0c3b506492e7e04d83f4973b17d42fc843a9737197c3204b998c1e18fa5cbc089006d056e04b80b082af056c032815680770d7c01d4b9588fe19025c9c5d10cb52e462808b8f87620f5a5c6c5a50b3e183c2fd4b8b83fa176221fc3b506e510e621f85f7087113fe28685070cb513de27f84f70cb52e261d883d700ca139a5c3c43b087218545c24b8185862e025c2c3af068e1396160832689c7139403684e2970704a428083578762139a01cc08d06ae00e25c0c38716ff0eb41b94b7d87da0fbc1128b7b830e05fc0094b7989a2196a5bbc16b03692dd62fe86210a5a2dce39a87198e8e1c625b8c5d116df132432d4b6d878a0f340384b6b8bfa181c22b862296d302840724b678bf217dc2bb857116cb081c0cd4b6387ce0fa40094b618b7e08342f0425b8c8a088413b826904b52d7e255864309a60f842484b5d8b7a12d41c041c5841a16fc0e2461f8bfa187a5adc30b0689) (q (ReplayFast.packedGroup 6 0x105c08d86651b59364e2e0852a8d5718142898d930c411a062e08b7482ef1a0435581769a6312b41ef83f88d7b16ec2ee468d9a6213d224dc49b01c906960d286bd0d190fd61fa85fa9bcf17345bc4de58a12140c32d4d4f8382379434086ab1a9d37960e0804485370834137829a9bc719fc0224de18a1605526efc5150a81377639d86249bb7057c0c54dd98cde189258ccdd9139e0cfc58c4dd986720cc44e64dd78c0e2f025a4c337067a277a5a3cdd7168e0d0c5a44dd7867e0d045a84dd5866a0cec19c8b4c98271aa4361430993ce0cc44f1404983ca057c0e0808100920c243408c130319374e06e82648c1b12b43064dd18a122de2390c61f0e421cca6e7c5150a8537362fc85f50879372e2d285a30a2a151a2bcc5130a5515d62bc85f50ae9372619c8b2494a7294c0628a909b8f0d0419a8b2494cb29940628aa09b8b0dbc2d746ef8982196a000c00500021bba6e1ca6d018a2aaa129c61304a635e26e0c5cf0cb536fe1ee83f89b7b29044d880c514fd36ee1f1843c9b73274406389889b6f031454b4db59646154c5994215838e08526d9c4c50cb536c60c18224978f14542bb40038006063214ccbc7053136be2fc81709b5b0aec198830c9b57057c0f9818c9b53133c2094da7877a0c9a6d2c06d00d205621c8c3911b470b0c1b94da183d201e46044499893203aa6cfc29f04c536761f68d9b85a217ea6ccc1eb0321365e07f8d0e86d3130c1b484e09b2b053431246d38da6042a6c9c7350e3214aa6c8c6050c3d363e1f18d8d8c3217ea62ecc5d06c1362e00f803c97bf11f45ef4d89824e34ba6c3c36f073d35ce28a8d7299fb150c2a0802f19f9361630c84369b07174402a81da9b030b8c17980129aff167c6bc4d7d936a2b5c19a8ad89af7183c6bcc65f0c7535de25d8d669aeb132433087509ae716542a04d7188ee35826b7c4751ac117ce2f98d6d8dfa0fe26b5c22303ad35a623c8412957f04f423484f494f729ec3974a13837a06e45094a05940a06ec55f460d87be0fea117c60d045d359e1ee844b07f5359632c810a8aab15542fd47498e921c742954c7d98fa16ca6b1c66f07f53586308863c8df31be43974d5f99f20fe26aec7190de217a42964d5b83fe05ac0ce4d59868214a44094d57811e07e410c4d5583f219b26a9c82910361c3616c880c89e71c0c38684f28d1b078c3464d5181260f5264ec2c11939353e0af81749a9b04b413080e29a97049c0384d49825201c26a3c1f7043135161d783d29a8707dc0e38d4182ce06d269fc00f0d722d8c0584d3d8b76346a5b9c5890a622dcc310443587da10d416685fa9a770c5c0094cd787d6335a69cc02f18e934de145873a9a6b16dc2e4837286cb123c1b240d3822e034a699c1fb042934c6388874a9a5f08040384d2d8b9216c2695c205033534a61ce8d009a4f06ec0b181a49a4b00bc0094d2382c206f40d246b98a3e1a7630b85fa870b084c2e8804f03b50c3e0f1820f0d720692182c3a90a9a0c3a061c12b013a030a10fc3b5060903e625e827300860e1434e80f883a7074c042805a842f087c03382169a4309ec1314d1f83f60a4268ecc7f056d1e063c082711165346e289852c9a330f7422283fa9a2f197c32d4d15898e2982689c4c7082534461f584a09a1f02640714d0d882617e42a04d0b87ca2f7a684c201051d341e1f284129a0b0efc2ec430585920c9a17dc2fb00160c12681c74905161782680c08700b533fe014839119fb0b0c17e4cfb8c7217d42a14cf98dfa1d2a67bc50f075a1b3a67ac65d0cb533ce25584f299e30dbc65f4cef81ba099a676c6f70e3214ac2f683f899d718642204ce98c320922673c5f90a86150401782c505f9339617a854699c706bc1334ce18a2e16ba66fc661029e0aca66ec27504c9336e261836f093d33662628cd68d3f1a7c3a54cd781ba128266ac2f11769334e28d80128df31be41fd4cd184020a32667c5bd0705333616a852a9997146c28c8012984f0f9424f4a31895a28c20a6cc270531051e0a6814700e133260d785b08d371a6c35087370ca6178c5e04c219842187a663c1af04c51c16249870514f71cdc5e04a618cc2196a518c3df09291a76379869c945b130c25241218052016208cc119022e298208cc119145a047c53d4119823a04640908a3094c3046c08c8a608ddf0c3c3778034988704a40488c42960b006403e834100692c0628e85ae95ff2c04582833f15fd2c0619a83391601138627083eb093d33162e8839e998712645b44cc1825602ea65fc3eb097e135c24f4cbd8132048c07e80e298df171c6374cbb81c6039c050849e86bb086403783d2807f0d7401f4cb9826a13a265bc093043132d62928c5a99670a9c5fc81cf044932c6267865a995f0b3416585fa995b2fe4081802503a6042427f8ca502ad32ae28583ce995313fc0ab4ca78e8a0bf2652c2ad0cb5328e1d7832699430d2c1954c9f8552196a64ec349064d326e042821c993314040ac4c97826602ea64ac5c90b69324e28b8540992312ac3974c8f83fa0862646c06b02a5322e049821c99130a8c0478c82990f01bc1e84c85899a196a641c1fb0439320613f807098ff07ec09a866898fb176428e85b498f711bc1f18bde98f30aec1864c178262305a63bc0bd001e0c9263ac745060131ce1df8c6298e309042fd4c6f8a2e) (ReplayFast.packedGroup 6 0x116622c8463120524fe0c181de88b3243c49f845912b923ce22e88f29e0300b46534ceb817233aa77fc4cb19e93bf604d85fa9df704a4274428d824e0a3277cc4d119893bde303883a9deb16f46104e198c0e18144a54931835e33bc77a89310a2e172c0d785b50b6201542688e191b060db40ee81fd02fa0874047801301b2042a77ac5170b9606bc2d885b507720dcc16181830a8d320613e8c809de7172c778c4cb14c1399e025821303b524c60d7818304c6089414e818a91c3399c49848dd91c2237246dc46311b53bbe231882e91b7115c46d48e188962382431c46308d6218a776c46310f523e6235846311f121c6231845710e10e2e1c5865a9dd718542b948f79dd623da774cee91dd7118422588fe9dd323e422a892e91ef24b422a88f690fb21e4225887c9dcf10f464b84369dcb03742524ee380ce01941474ee185820ca244bc4ad0972225a76fc6170ae538c62ff8e309dbb12e44134cd789ae335a76dc25505652f5e307865d08fe2f5a76cc06909d53b5e1e583c300e1250622b89409d9724e4311895296d73b2c5b54ed58c2a3b4e2fd8df18a3e37c2768ce7b00253b3e01782ff1d9b00440c44ecb8e6a1bdc6b34ddd9bba14b2382c44f0e093b261f686b89d0f1b7c33e4ddd8e3a37720d2c1e30349358e6b1861e8e13095c11244d59d0e01c2031c0630e1213525ccc2510b2e2e62763c1fb196d2d7e16d891689e712ac22884f316bd3b1601586e09d8711dc31f4ec19a123afe032806d07ad111e26280dd19b2129473f84469d7b094411246d98db20a5a75dc0b5149d3ae63a282fe9d6f10ec21e83bb09cd23ce233845111e523ee230844b11f51b6614586d88e0b181c3824eb580da0f4210dcd51012601bc10d4eb387da2dea758c599183d3abe04881591d5b01b41ea4eab87da0c5c1694ea99ac61892753c3ed0bf53a961b18a30883b18ec320861109010f861f084d308393a8e5b087c49d4308c41314d0984ce34241324e9f841a177a74ec2f30a893a6e10688009d3305942bb4e538a2a394a74bc5150a89394e18e8e529c67181c71943d987b22f02712c00900220bf26ecc5150d39240e49b846511f11ac6234893684f31ac413c44539bb20ff2226c70b170d111e1db84e8888b111c2228e250899111e2298903088d114e493893508a623d2481c44908be23ea223c903088e250a226c92d089a23da74ac6090c0a22aa749c5fd14f53a4632a85409d1f021410c4e8d88ae11ac47d4e8b80de01a410c489f8c0e182444f4e898b2618fa743c14b05693a161f1847108253a0e2bb85731d030ef41924e7f826a099271cc5cd1c7139963218e648707010c1c148fd896e23f273ec4d3114539ee30b85210bf539e62fc85f7032e15ea610c5fd184139de1618e75805a0bfa0d5c1ab03b939ce30a85fa9ce30a141314e6f9cde248425e87b69cdf12d425b879c99bb033c66e4931926612bc48b47a1926212ac25887a0926324c425b879e9cdb170c3784d6d9ada1c7a734c4bb1cd139ae2e082dd0dfd39a625684b30f55399e256891f8972247a732c3df0dfd398e16e8cec9b3b18646ce4e61909e02d443f4c1b8a26181460d4cd38a92150c17b8cd297a709d45e94d5f8c2e092a37fc6011abd1a4e05a86ff0d26033272fc02700bd366e1678d9a9cbb09ec1324e5b87b60fea72cc02700b1395e09f87468417082c0ec4e55810e0162355c5c10d5533e667c84009ca718542b84e51850e098a727c263025a0392726c71b0a59383670684389c97183c2bd4e498c2a15ea723c13d0f113916036828e9c8732f4287404980f20122718c5bb1c6139061f680129c7f0ffc71ec6fd0e3d38ee2fc85f5086d38e61768d729c6f04ac04e80e49c6b02441eb4e33889229ea718c5891c5f1bc4716c7350c4938ae34f80fa9c53144c2bf85bb0e91377e2c98dde9c4f184423b84369c4b113c23288f29c47004c710c3ef0bf507d66768734810307d40404e1f80d6056270ec5970ae5386e17685469c330bdc0c285469bab048c03846538b76194a600c7350c3d23f609f80f6888b116422d844511f91b4e26586d28d3717f434d4a1380f23002332c3a70cc91aae2c086aa940b284c50240f98b8a03e25eac26d17a9062e2e5818a968f37545a34d878986361a6b4c4c71ad138562628e14893704bc24d4e17824a02f269ec57f1a7934662598d1899af131466b4cc1813a3302620c07518812e5632e8b9499c3171c67040a1825e02826b7c65d1add330e0978cc2821300940844b7783fe2dda000c553000112562f684949c2b03742514e13840601c2708c7370c41383e23d863c9c1b36143854e0b88de104a704c47907ca344a703c1f9034138160b2819e9c0716ec2954d998a2e171c2a14d359a6a16c2001c5e11a6e1892000c00100051e1e0b18d988f031e04134826d0f0d38063d4826d119137fe25684bb09721e4a484c58b121137f630c86170651257e2c585870b1e257a6fdc6170a2a15c26fcc5851029243640989098b1e2112405c2dd05b6202a483c57f0b16162448644999212161448340a1814212626fbc167031137d61f284a09be704bc6874bd589622f526f8c521002537be1608c6c9bdb099c148468b824a1a2a6f5c5c90a460db42d74de982620a3a0c5c1af03b105e60af818b02f21aa43574dad8896114422b89348ccb))) (q (ReplayFast.packedGroup 6 0x2b401c840f0cd21a940d2829309da19e40db89b100ee006c022867d0d061adc3538143021a0184089810f022225fc04c8d0f04b2348c39880cb1492098452f4731931635344c246798072103c33486a50cf226c2352cdb90196031452b467989da0a4c03b8039034a103c09c8661098e143c334873100361ddc0de80930d4a19e406280c71a8e270233cc6791a8e261233cc2930196295c14e803514be19e408989e88eef01dc0228c7f0d061a9c0a181130222262c0658a5e8e6319a420781a500720a4c27689870e6204e4330874184460ada352c13900ee00e420786690cc2131c28783b1034a0a4c276832f159a263c6f789870e8204440a18bd10d4a088c33f8c4d13011d062768a4b132211ac4c48223130207043a087771306327477c4a4b819603145258a569363088c4c04987930e032c0628a4c930f26c44c34acd865e0ec46b5498f931e198409c829309da0adc525c2230e631cc44c0c98101963dd2398c077189a1cc4341806113d31a9c0a1498f931e03144d8c0c7138d26064d880c7130126ee0d0819d04722f624c7ca4d130e0ce452540d593660ce45664095812a0352334c4c7081e198409c850f012e04cc64b8139049e0adc15981fb0cd123c6096826119750c3e24580e4834b3e9401c80ed01de23c419781390cc20a4c263802d081e143c1d881351ad63ebc12c865b04fa09ec15b8397181a3eb404c8d4d01ca126c65f8def061e0694063898f066e264c29c82ff0e8a18b42d241a580ee26444f289e9138e270408883a3037606940ae8163033626ea187cc0d061d29061a1833914d90c3e0658077018a29345248223061e29027d7c4c70cc204e4207850f01da37cc478832f007203bc7d283b11ad60adc7d6cc0d12fd3eae148806707a53e9609c8661098e3e94207850e9f4b198409c84c711e20cbc1d882b51ad7196c1cb8bee91e303bc076803902721984263840f0a1e0ec405388f105660ad412780931ad6325c4bf4d6b825e3e9468748f1814e3454263840f00723eac4784bef81260f4a478c3970cc204e428780ef11e225fc3308bef0a1d23c607680411a9a31fc15b8d6b11e13eae26386610272103c2878135014e0ec40768039079a3eac6408d0e9f57198409c850f01de25fc5f7cbef1a3928be0f8868493330d1c6f7497f9332032c063897e933326640628a2e9f53019403683d291e3219402188f09f47001c7d14fa7801e001c2e485c705fd0976110825c9f4b311c131430f82c206e41874fa3801e0bfa01fc08d007d1ece2e58efe8f171ecc0a0878a86af04cc1ab4f398a2a164c2a141ff82d607fc0cd409d813a3ce27d0c3b505920cb27cfcf9f11d204f43c64f9f828204ec3db4f9d83fa30fc5c54f778b8e3dda7cdc36f14593e6604b80be9f2f081c0d04f95826203027c9cc8104c6311c1584f9188c612ec7494cf389a633ca337c66f1bad3be632e8ef89d871844761488390f21174441487588d2118c43a487d90e221f27c7c5c91a2d3e3630b851d0ae53e2e1b8849e9f130fbc21e4f878ada0d827c2c26d0de13e0e12782249f03154c2a78b249887310c1d784369eff048c0714f7d8ba2085a7bdc0ff01c932762b18c9c854b0a9432d4f79810e0eb41c6805900160dca7bbc5170b6137d62608df49eeb03145204f7380fa00d27b8c51d19913dbe528841b16193db625a86f09ed72c5c2a98b0c9ed30d8c2d7471b8e36364a69bcd370c413d9e2fa824a845b088413b822c9ecb101c2fd4f638e6a1bdc6df4cc98b9633227adc2f11ae523f613888fc9df318447ad4ee580aa3be2734c4c51dc91e8673487a099cb17346724d878b92361a575c4bf15d53d262e78f489a0f13046834e17812e385a69fc0111a7d353e03a8d4e9cdb17fc7364d5d8bfe35727b0c213042201c27afc4af0e5d3d760168bb301613d6e23a86389eb311e42874f578212077a0a6c14d0c413bd62c28ef4977b12c41ef83fb177a2f527aacf3f04313c765a389e11e3a27b27a9c43d1e4a10ea7a8c0b704953d3e28c82e90a8139962568e648ad715ac2fd4f4d8c2e15da7a5ccd1024e04b40854f498a3605f42a14e1f80ce387a456c8ad11dd3a9e30c8ea69e8f03f4688c265024e3422575c4d71a212b06321864511992aee30a8e209243048c0ac48dd91ba24dc25c8920942b03ac0854a0d896620ba503ca0715d628540de8ac0940f281c0dc81c11419281e50381bb15753d163f584b90fd931466288f0909453d0e2ba8eeb17413d061f58d8c9e7f07dc0fe85b09e7b07dc0da4f3b804600f275ac0651d693ce609580bc9e6f2bdc50c81c115893cd611a82649e6709a442c4d3398d634ca643c067190d3cc616180129e5f00b417e4f2d859e0dca795c24b048e04c405e4f299b1a3ace7818eb29db3019476c4f27840a0672792c3bb064d3c8e55789ed11ab031453748ad91aa09dc4564f2181523c3a717c5fd1c5d1ca639482449e3f122421c4f1d8666279278dc5c5104d3c66135826f116d3c5e0518b7a9e2b1f9c3fa827710113a362348e8c813f092c04f85fa9e2720bc698883c9e23150c28c851b1e1f028c0094a7b8bfa3a5453d474f80521d3a786c06d064d3c2e21684230bf53c261d884e89e0f179c1fc4f05896a13d26dbc9d31b6e296246ec4b3096a245a46dc8db11b93c0e30c8e2092072a644ea80c514b5) (q (ReplayFast.packedGroup 6 0x124e28985810892124a383c2c117ed124625a82dd08b6263a1bcc74b1cca1c1c1bc849083eb07d4312413388e204ca808c61108e218e2507c0b5141d33ce1ca8c9e892740446df40f1892603c4679501d8b2e35ea80dc47d1a1513a61d8806509d1330e661843ca03316f42ee5017832e05c280ac221045d404e04b80bc9a3b198468e8cde9cc712e47314437863a18541f184369827132c609472f84e616fc3974ac387662b0a226c44d1a25404671e852a96d712ec5b5500f80563192806c66907a525de4bb89ca947b0ecc1eb46a982be070400d86a893ef1ca405d47238752154c391492f86de26441f980b1005a00946c3492788c624ba47dc5b50b5e23d610185d891e723cc47d88f508aa249a4d6c02d1359220e51e888313ed1136226850ea01714547395009887a025c773500783fe40160d0820504c5400e0d9817097b30924125820517b1347e0fd821900ca347a800ca83148603144da4fff83fe098c1338205025a0a3a7fec25504493fee23d8bac9f73171c1f383e916f6102c7dc4ff98c62196a7fbc5131b5904ce1f18413005a0bfc00782c7058210dc21e81331b1e02ea7fac5c916f13bae2e38fb89db7197c12a8d709b0b3dec2fc8f9a9aa7113c6eb490f921e241422788fe92f70f743038d6280af0314063897a804f145c7bd85cd1f72361c01381cb00ad34ee32f8eda8efb157c7cb476d9dd6361405b8d3a8ed71df43b682690ed51df6137826b0ef933e63008cf8948f038c074812f093d202e4058d53104128f60208883147a07045234ff3995e0c927f8c009001a02c2646c06719193fbe00680111c4a334c1804d539aa6202c16b88129fdb02a40518df09f0b00b463a480b9016354a46bc6451f0913c613b88d686f30de42784365874a0d927f5c02502153fa639785e90a55390604d8e409fcf0ebc21c4fe58b96345a768c6b91da13f8e66581831f953f86136869f17a93f7e04c80e49cab009472a4fdd8132048c0724fdb8106016601280589fb332bc194495f87e60fc45bd43918b6a07741dc8390902b20542bf85871025205640a858b108512664af84989b8b17246e24fd7802206d41018dea9fab14947bd4fd3801a001c0c4403d804200f27e8c64504da3a4a53fca7f0a522a8a7e7cccb0a893f362e581af03b93a7613b813b029936b616e8d9296eb17a45ba4d958a2a165474e4d578a3a002c004857b033607fc0378d349a9300ac7c14a178276365237cc5e70bc61be2507c625019a1a4439e46d9863a2f1a2efc6d90bbd282612782b10566355c12346f989761be2496cdad125a118c2348926920f0edc6a444f389a613ca0dcc907142e28240dc8a0e925b36b44a18dad08ba24b2715c06b0339258e28e85170b3525864b089631c552e3e2e883d2884b10941dd8cb893eb024c5c746a58d4a27d27e5c5cf0a8d3f262e98f7687f30f7416e84b907f13f1e1378e6c9f8b172c0d785b49ef70dbc64a41ab82f606aa3dac7b5097612dc49a4d4b8cae19541cf8057810e015a576c5f5048d2b0e1048d4a957b02647bd4907920e2bb40de8ac2920f07040dd8abc8933241c24c4fc38bb20ee42da4fc186d617245804fbf82ca2fc27dec2c106493eee1e98fb707ae1744530421583ee08525eccbd90339008e01180369f73145c2a34fb787a613241eb4fb58b96077a2b7c5690ade17ea2b5c5670ad53ece1a68c6c9cf339e473d4dab877a0cb2692c11303ce1a125f8c7451a491b9e03380690bb10c4e18985530dce2fc46d543138aa60aec1d483129f63073c3a74c49989211022aac55b0aa93ebe2ca85cf1b953eb61128fa5805602c27c7c5c30b8221ba51fc8ed11a609dc45548eb915223ac13b88d0946b10a421085fa93f32184427827710b127d654a899d019228d2441c883037a06e44fc488393ea06ec51f487590ea220a7bac0b91dd7186421d49cd94a6273273fc267025a098a724c19d0499385644e88c704ee237a705c8c9114609dc4714cfd99fa0bea6f9c00900220c0248ac4bb097a24526f7c3e31ce536e61a385409a8f12d43464a1385e21a0a4d7c5d116f125de54780c514a125d600a8a1292e725d44d78973037225da4d7c1bb037a26ba69bc4bf094926fe19989b6935b103c180497592ea26b40e089be99a717346694d238b9a15023dac7a509661ed24a8c7af096e2542687c517001e06bc6648c6f04ce0ee4070837299db06bc0c5808583ba021402c4c9d844a325e0158a2c98ff022c15b4c678772318a5b9c5bb16e513567b084d49827053c2874be5835e34820c6c1e5031909e61b08121810e0e64090414d8c1205320c7c1f1045609e40c74bd18c2e0932566ceeb1c920c742d24a4b8a3a16c2516c1af036606224f4c4cd1f1d27065708a5b04562c52105c26904ee096c14b81a3041526c65f28224932328b46f9849e931f33b460049858ba617724c1c00918cd26062e781831b9d25fe2e785429293133417a841292773c0c009484586de38520bac12f1cfd058603e81e302c2005c0dc820f182605d23bbc3e51f351cc625f84cb01c91ade263846d0d5f00b420946a98d5e1aa40ba46a78b9a1522341c3e31c1519e64a4844b127500061d480008be301d401a432b875e0caa20fc5f1083d19a6048850e834b180425d86f0828701dc422857f1091043e69b85e080ef16242c2884280c3) (ReplayFast.packedGroup 6 0x5fc86b90db124e38e430b85150f36150416a881f0dfa1cf46eb883a903f34c4418881f097228ca874c58f1031439e40d84bd0eb9439625c875a927f173c49f50b18a3242c2576cd230bea17e45ec8097017a01ac0988aec9aa3354487050e3833a07e40ec50e18b0a212a78dc06700de0f526fcc58f1bf136e678d87d285f3145417c90b89aa342ac2e38db8977735445dd83d49b73438428a86170afa15046dc82f3178e065c77e90d6a1c3145430b857d079e17346918dcf05ce437e77e8b7aa1bb3d24853502d87c611b481650db8a2e3c0a86cc76904e2202286bc57d1b02332c2a04aed8a36067457650d58c8a231a869c13b0f15396672c81daa1a33e0c0538b7aa19f2dec28c8f28a163146c8534f6d8a323c92494c45708c624a2495c46308ae24aa34dc0430d3603ea3ccc4b90f3121462e08f6c8ed71dac858826d04e62142866c01100160622444c88904d6234a865c3e30881432670b82449c1b11bc1f18683170a3832863c24f1f063b1412350c59f0635240c450c387ca1304860cfdb0132129285fcc6d1e3942f6809824a8f3f12bc3cf47158e2a1fd285dc3e50bf542d629090b4a1732d8c34e50b78262404a142c285050e01c269fc00b1a7d42d628f90a7815e429a859c6171d063d341f382c11a2542068408264a16309c43b550238bf210bc2b846f984e21be235bc5f90ad2110217fc6b705fe408a493c457124d42be22b8469128942b61d78ff2a15716244234d1d8c8a3472854cfad1fe202dc82650a7814e004a852c4bf0a1e136c5b650a3832e3d326a3c5bd1a8d42863c88ed0a13f025c125409f813e3caa84ec28300e1426e13881a49ce73904739509987da3b5284bc099016109865b182609a970db46a5509586e23f1283ec0a919c6036483e444d87c6131c226509388da408a226c46d089940ee25f8a609cdb135c81d4d1d84d639b254ec05509a2042a45cc66316f122be0a78d1d1825223e2ea85d700e113c645c888f117213c445748b9917209dc4494a5f94be276c0628a9ca12332bc5d3508f896e308a846c3e31da9422e32c81de9da7101c0538ed2a1130494060501580d201b40a94a89930e2a2214cc27702820a6480a50878b4a42164848b2c9e1b3c345f94c9b83b2326c0ee50358bf240d2841c1731a35420604e8248a0ff014c0ee507d996a33226c9c2dd092532ee65d84a29adb1bfc2f38e92892312e416e84910bca179c6b68d929803398c6004e2d88c638b283dc5d100aa077283cc609184538b67318e2c9c5309a4714507784da333a83ac1b304c541ce1df8c5298e717241b78f7b0b66147463948f199b621142fc88f0a0e3171c67a50558c2a121a66cc0dd19b202a482a48f189860dbc7bd88f1094541be2d185429f171e447c580129c7b32d42fd47c3841a1f0a1fccdad1c7a0fe27e4c1a31f9141b62e48bbe9a4f048c07e815284c30b945ee40e784c2039a35dc6bb1a4d3b7e0cb8ede96ef14742e585b716ee392a507c457141d358e2f185eb1ac541ae2e68c58a0d32c8456e8553165d419e2e08f5ea0cb195c15b466b8cc219aa831c5cb0b614186150865a9467112c6df499b933628cc0648a88a0bf25cc50380c9110541762e5865a9ebf190c7af505980aa17440ef466f8b9e3bfa248c5c109211126224866f0976416238dc5c10a261c6a12ec26904b9416e307863ca0b311246df50578a2615fc29550558f22414e0d982669c5317fc714505187ca2da2827cb8b0b613436037829099ab1664178847d0c72195432b8d0c945b17d42fb847d19a9243628d81650a852426484858912192426484881685fb0c0417e85cd1b9d125e6498a2c876f125c1db8f2ca09b373449d4ef58c0e3bd2531c20d0ea524ee753893a949f28e45318295149d301e1d48c0687170e241c54bf7882e29523cdc5fb0f230fcc1f880128d730b3c35c478f8f1e1e6c3c88dff17ed412e3e8820d100d378e6f186e2a093322c03788fca04f145c81388fa83d7102c5cf41a79f8a0ee4664416382c607ac0d350478b9614940d685b0a08b03245585043835e313a820c5991d85308e2fe8c229fbb3f743c148ff89a623fa792cf25173940fe08a811f147140f64058b1ca0770fac21d459b8932166c5964f81966a3e0457049fd808627f281cc661056140de0f18c0891fb024c1eb469f91fa12dc34f50359fe615ea5eac9490bf233925dec1ad0a4a05c238ac13d08ba2ef2364c5ff0b76235a350c2770d92097227ac13d08d22f54350871509e940ce2ca8dcea0631edc22d87a6a05f0ee41b9502d89be3dd2815c5bd104140a60ce8d5b03f2075a792cf251b99409e2eb8b009b730d346dc5025891e0e940314fdd9fba1e325c3cb83170d408e1f18d128cd319a40a9850e970f0f8c5c38d129caf12dc72b502184ee1d1a80fc6451c5d097613b825c9fbb09dc3bd48218b7620820f6c1f103da2b42721caeb09ae390a7edca4709493bd630488a29d3f16fc74f4e638b82398a561c0911585349e0f28d26993304a464c4a3d812628f2609c661182539962e88bbe9793072c5e445f1802a17c2613c4c1184d38ce0818fda9c2703f47ee4c938b8e324a35bc3e30d6d333e3028ef497ef180471945f38c0217ca1c1c4b7070523de47c88f6979712d4667498f8b5e16d41de8e128e4700ac5e5458183e61c8a102c2050341)))) (q (q (ReplayFast.packedGroup 6 0xab4151808f090218ac2828c2b0cb63f9460e85c7191e167c28e8e4b174216da482cc8f1eed0b3e482913f0b4a168c4b18ff1030614ec49a914b0cc20b3c0da8c3380ce30ca167c18718de3ddc2ad85550f360b3c5cf514b8cb60ad45db8f770baa175c14880651f6d44fe12a865f056d241648282550cbe44fc5e6863d0bee17d468f8183171944fe12a815b0cbe12043159149227e347a8a4c5cb1bc934ae6128d2b0569451e0168dd69f6700b48808300937f00b4180474d89fe1d324dcc9bd137e26e22b0c32b0ac23eca8a2c02b174617ec3918519031127fe03a807b13fd450e5898a5904562b7a8a0c25517352f9e5f382ae926b093c49a513f84aa352412582491fe206242c98f269d9b3b34180513d86563c727d5c6610a1e0d747d483b11f560ad289dd057079d44e6033913897cf302c75f8be707ad44e60358154a26f07ec7d48290a26b42c41e750bd8c2e091c1418617217944ce65780128ac3158465749058b4a060c65b835d00de41ac47e490186ba142c15b48ff920223fc482513189021414152512f98da0c265a38308a25b115441c4d6b8cc20a9c6b583b10a1d37266e489d49d3317e42fb8e98a25720e43f2912b016a29b2895c839061621221aec09306b92c8630d8ba2963726a4030897c9287119c22a894292db173464249359f5a185c77e48c5816a20e2455c58710911ed65908b1a8f4b252c05a88aa8d1b1ed43d28935118a04f4136896d0d1944a647e8e35056d302e0378c0a82b70894015815aa24f15a4125512585e216541118e96a2470d546894b2193a20cd45904d0d9a1a0f5a769c0af1da544865d48e349a3f0adc68f82b28f5712d425784bd0f5524ce3d384b11265447e3b884bd10cd115e22b8946a21f1e3425d88de8f2b12c42578794912f227425d877a912b225c44a50ed84e21dea7f0c6210e6a1cdc38c8fe09ca71c6437b852b0bda0ffa4a7c5951ca51e3e326878e8f63253c25887b0a1bb099c73f8fdea1633d6c5bd8cd2a0af17346e586a69427131c509494997aa443c4a446b188c61ac281ac2f11c8d3b9e28a8dee86430c842448ee6a05b095c6d846a393221a8a7f1c61d0e11285e1388a16834b12ec6b181a490a709a413788529163216c13588b09e9f362c788c33513a933962e780a91e211e7e8588ce48f271e7c3c94e47814e02bc7f148e58b9e3d3c86e47898f1204ec72388e4988701bc6214f6d8a2a3db235bc5f50d6d408e30a9022853309a414c449188b612425bac5e316e9334e7ad8cd29fdf40b487646d98b2a1b6276fc5211dbd039e09680e69fd316ec82b4a2d8b3228b20f5c2c503d532660488c989eb714647ad4391872216c27f0c5ff1fd13ace3228fe09a9f00546a741338c2204ca497c4c3125d3a761348e9c9a4b17e47594049803601225bac64716e933b60048fee932301fc692492b8b9633b2459c4c3132119e64958678800307cc000418f823a063a1c1c5c50705217678b82248f131e240a087b090ab215442e826b11652156137826910a9283e09e8a0e8f0b17342a1477f8efe22c4136878496a709a44634b4f8bee40d23bfc27104d21dfa5a0c2d30bee15da4f8cb4f16a60cd44f84b3d9682277419a8b3ca23b24b4596511b8e8a0c0e01683029d7302bc75c4f2f8bf61d142058f2ea23323ac2e189f89697445c6b44a7d913212f43bd4a278f1a12f446c495187d63b5244fc783096223323d6c951095612c43db448d895612dc3d6441f816a107c117437d9c5e308c234889e81eb289c53e8b4b01ea12341be8792a22f0b8485351158826440e1f390a6a16709ac3e9476187c21d823aec75d04e61f1a63fd0b322061d5a5cbcb9718fd444e0a784cb0132042a46dc26f11b5396e72d85faa223118c3ed46f98bfa1be47c8494188d22502729c6d916ca394a887c0a707ce2dea86dcedd105d37fe7638cde9b2b00441658b66977f03047ca8125056510de2378436923b061c6ca4915977e12f448e49118f8e0a6c3fd478f9bfe1e3c25e84b112211e7e25587948f33436c48a87988f1f19243288dff0f3e1e3a886ca510192272a3a1c12d0e85442e1318e7f051d4426132826301ae06c403840df81be05d4251510782ea3422450c605114143d62318938a1b724543d14759a1b643d43ac51058eaa09cc3df510384e62162880c00f001602c287fc615063a11bc87ec3e3201143ee44c88d904ee22f2799c8a708b6227278ccf191e662182873c615063a3f4c87350f984e243d287bc27304d61e0a87ac26f0ef13e961128fd31f49439e77385f91d333a645b350e5a1ce12ec87246d98c2a1b62879c2f71e21208e3b284bd104522863038609114143c626b844c9cb339640ec50ef8ba23212418c515106143b626f844ca1d72c8419d89d0a1c702646844bbf8f5a12bc3cb491d8962247244dc5cd177d225644d84af1129436e13982710f81435e25d84b30f6d42ce136826b0ea515ce6f885729eb70b9c6914ea79ab6438a6ebcefd0161354628a8bc705823a0a5dac01319963a9a418c2f51a45101628c83e717690f36855857d1aa220c46eb84051bf20bc423c8d6907ce31741e68bfc880b35444188dd7215615f428a8c931eb6101434e4f5b8a2a15f42e38c931eb642cc0cb82f89baf131c8558a1307c637646fc4831a1c242ac2e3882f215643a42be8dcf030e) (q (ReplayFast.packedGroup 6 0x27c12a85751f9e242402f912f217d017e04f8255090e35d42ba809f04aa0184004800d1f9e2424008890f090e110c12780bf00be0ca428584f913e240fc00883291212003405f912b0b96228430f8e5500220ca400680bf06ba03d40d985ab02d615e4206897d13d626cc4f389b913920dec024440d866a370a02fc575013e0184004800d1f9e243c12780bf00be05ac72a809f04aa242412785cb01eb0d740dc87cf0f7e1f243e280b505b229a202fc01700c215d4004800d1f9e14847b2860302e2005c04f806104aa101c487840d088606b42dc8909001a002402f81b30b56291c63f8fdb01e915d604f8255083f3bac2d2427d816a20ea030c819002e429c04f827d00c2093c12a861b0e89018600b80af0fb2005c04f9103014e09f420f82550b4e24241278f31002637c416082e50242104403081ff0ad616da030c3cf0cc215d41d988d5201a28ac5c88061155d1f6600b840f04f915e639d86eb0e6a1c642dc85cb18fe1f642bc852b104617a471847d990862d6c41a45a7802e24d413e441f84aa24d42d2427d813e095400b824f04fa440c853861b0a4617ea13ec017013e095440c827d22062f746ba848684fb1f7404f824f083e30941ae8211042609f220fc0172206005c05787dd013e09543ed8e971212005c12780a7002637c42fd86031286195432c84130886245415a8d2b04ea169c183841f0c3e213220fc73b0e661bac3638701068a1f644b1841f10691f663f082d90fb1169e5a085a70ae92456285848681eb21345608c2101ea24544b1c2d9104d250e00b890f1a260f3a487c09f04aa005c243840d14c11f7604f82550b4a3bac3edc223013f362c04f47a19cba09ec224c09d0489027e04f8224880b23542cd409f802e027c2028943005e2c62202c0170f42027e4b18017013e324c48789090fb63f4c86684051aea02bc8538df7196a11243ee89e91032235489e49e9880e2c823eec661098e3a644808412880b324c86684870eaa101468389ed0a3a1f740578b471bee11223edc5cb1a2a1f6c3aa8b2c921f258c00b8ffb121d258e00b89630a7a1694593859e92c7005c4f485a512c6168c7dc85c702fe0ab485382d306da34541e74b5783fe1df47bb49e9802e27a4593859f0b8e345c26383ce964f183c76987b4921f27a41e7409f802e027c4878b2705d24342593cd4916333b3c0c48df70b923f542928b810b69243e00b87a18b9605ec68a87a0813f005c4878b1919262c9c76290bd16ae35d43308901013d2d5e2438404964f352400b85cb02f634543ed84050a3a42e258cc5a50b46294e7dc8dd8921f2f34309840d080e17ec5d18fe50a2e431204fcd130bee0f9c2fc80a7015e027c0b280128fcb2f741e744058fca05fc20290a68eab1d54487494382fe24d617490a691ab11ac89647e5a282126468387dd0eaa44f23eec90f11fe138c5ab47db890e103468b47b58cbe416a3d0c3cf05ca429a3aace8d12851d3684b82668d1b2b740648a428ab72c643da444997423a042db438f871e153c2a88b26871f2b642a68ae2853f371c52942919dd63cc4637427d87a63ea462583b30ae9005e6c5801682f3145c8a38eea802f0a4c13e8f830522121447b838f1b3224244f68acf002e156c557868d053e0a9c5a18b0903ce058457a81ff15ce05e4115908914dd05e60bc87d70fca1d543ed87dd05b61122346c38f04fa0a4447b84851b3242122adc291090a0e3c13e88f71b3224244f68f83083b3e6446a438f852209f42d285a312c6171c77582250d1a1074155865b228e3d742ad838f0b5d1a36112802d228e3d74058855b013216bc132838f20c1107614885a50b8e09f4775841d19fe1d340ef82d512c615f447b8485228e3d743018d75125e1e845608c7f0fa616fc6108cf90d191d3613e82910b4a3bac11285c7193e0e3c7ae441d84fa0a442d28eeb12c6168c670855b228d0a467fe827d852209f4111802b01620264132826704fe32742e3874c84fb088c148827d083a12140ad86a4883b095432f841d005602c46ba80991eba241624b82668aab3f0c2d8427d844609f2156cba10aba338213ec2ad0a76061c148827d02b602c404c826504fe1d341c4c4850d4909f614882ad0a7614d40c381830b2609f40d880b10132099413f874d196e44fa13ec2631eee09f47e142ad8b4a167c28e860f0056375a148c22305220e241568db102fe145c2e38905126a1552482c08f1ea90e2611183888aab324c2e385170aa90e2614882ad1b6205fc28b85c719260e241578bb70aab31bc1c38cfc8713171c28b8f3f196d0ab61c48291055a23dc8424505859e316c7e1438985220ab424242cf996a16c2156c255173635e46bd82530bea00ac1568481016235d42828bb31fca324c7e942ad8cbe095469d913f1a3e302c6a185cb209d0a4616782910b4a168c4b1817f030614ec15682ab0cb60e240da806700de3eda1c4c18702fe31bc7bb85d50ab615543cd83891e590ab616782910b4a14ec0c3818302fe258c2d182ad120a16c449ac1b5176e40e489c49058ab6375a148c2cf055a095432f82b1024e24145e6863d0bee17d43078c0b05222e3463182010a7616c2482c65f059e0ab412a82b1120a14ec898490584aa12042828fe51f490ab6153808f1a860ab448285a50b3e183c0ad89350c7924160c18904926b) (ReplayFast.packedGroup 6 0x29c8908ebf0176074c20786a483a744842d1829f13a9072604f801a833f375c0ad91268103122485440578e163c7a026c0811aea0134040801b04aa015c6f382ab033e0b9c17b82a101463c8485890750b46254426883991d7e28520cfc22320ad01360408057009a0aa44d781619d1623f2026c255009a30ec02682550102015c48485a5049e006c05684591612169448489ed015a03b41118f85159e33b430a819f15ce0e646a78a2a809b09540408057121216941278293015a122422c8b090446169448489ed01da2b3c0b0881915ea0c240ff83af15ce0f5c6a7804d145505ae66585fa8103006c02b8081079e0a9c778829d0152074c1ae82130392098c26583d3075a3ea427086d282bb143c049814f87620f4a040c05701020f3c089c5c71de1020602b816b04aa015c04080ad0912169402b814f04aa242433080ad09f1020600d805704aa0f3c0a784cb0cc2143c1d885a510320c2421783d3010e444c0548ed5086a328a02bc05702ba02041cb8cf28103057416780570552095400d80811eb641ac4b6889b1a46122428a8f6d19460d5c71d408182ba0b3c02b82a9054e09544168b710ba22424642848908b22d3455789ed00f600641538aaf053a2d0c0898213036e0dd47dd839b147a0e84515808116b120b60ae80571d1635d447e439b873a0e6c64f4823881e3d720aec15d104645241e7482386ba015a0aec823106a0b3c02b824f003620b432c82230a86373c0ae483580ae208c17d8411105b35ac1e74823859e015c0498d450a8b0c2440c42cf84aa006c1678823030e05fc2a285a2859f208c12a801b105a3fc441a906b09120b3a41ac01b04aa015c411882d1eba168c7d7835c905b3b9c2d1482384aa16923eec615016239046eb80970aae110202bc22300ad1f6e0178ecc8fb3145c2e3898e86133c745a38b4906111efe28e8e728eab28d42bb474f88c220b22d3c17f0a8b145473940f59b4623ea04fc51d1bdd015e02b8d75013e366402b809f01ea3d7477540f58036131c07a9092813f015c6ba801b00ae027c23682550b4a2424330850b09f30bec15a8c0d089b202c0bb409f84aa015c330824f0036113404f81510e1613ae5c88fe707a5027e17d89090b4a0ad4606880b013e278c0648a68889b09542d2890900ae1984127801b1fde113484982ff17e60b040908b9116363c8c40c80c914810d0e0dc834312e51116431846110f1015e12a801b079e015c3cf84891fe20b3e2e6905705ce0bdc00980971eda2aec837415d8bf217d428c8f6d1e1a402202bc255049e111415585a51212015c24484591e463afc5f9405784aa111415582a1079e093c00d83e3014e02bc846815d187624242d2881900ae0e1c75f8b85116602ec5c4843880af099466080571e45057600d8445014e02bc8468655049e05740ff8f97059d05761278255088a206400d8657014e02bc84689090b4a0aac32a83cf082a3afc05d815d010e0f5c1b4808707ae0ecc1d78b891ef2432c2fa85ae82bb0e7c1d6821f07ae019c2ec815d02ed119e0078300888b448412a841d0912116415a8c0d0b4a2424791441d879e10362e48c848627104c32c854682ef2a9c4f180c514d1057620689e713e626cc18989bc813f299c4f080c51545015e2358467107d006e6c580170036015c12a80ad09023ff466f866b03f6027c0e78e8e813f005c00d8057013e095405684810cd6134466f81fb029e042c0968ed6813f005c02b801b079e095433584cb0cbe3ff432d81d11201015e00b809f0037005c00d82550cbe2e6c7fe8bcf1f32015c29d8d17020a1a9202bc01b04aa1ed42cf8b9a8037005c222805702ba006c173885c8037005c0ae88af0eaa006c842415d8446089400b84450036015c0ae85cd21e5057600b80ad11ee006c7c18057121227b47cc841d155e0a9c081905909f1015e222801702d6015c29f854480af005c222816b003633947c183cf029e132c60983b10e9e3ea4275401b888a006c2d2853d0449006e00b84450b4a02b447b85a7002e14e4268853d193e0b9c790815d049e3e646f382ab0a4e03b46de8a8900360e6402b401b803607040bb8c4c80af27ec02b8a008b4f005c2d284450a72151677883ce888b11142d380170a8a22bc42e85b9801e44d22a2c4450b4e005c11185450a37146c28c8f208b4f111400b85a7029e132c33088af1826093c1d8906b1b823ea41e9808709d7042c60984cb029e13ac06e8faa8b4f005c1e784d1088a173432d8579002e0f3c75f885d0b4e168a2bcc2231b95111600b80ad0af2198422285a50caa195c2dc8f1d103116e61e78ba1075e0e7c02683d68b4f195c32a836d1bd60e7c026888e8af3005c05688f70af2053c457824f0b4a24244f6841d155d15e62d385a5002e15e405688f709a22e4c86690bf1031169e75f8579002e02b447b8b79073a16942688b931f0620640608f1d075e23f448484f88af3005c05688f70b4a24244058b4c8aeb133c26882fa82d702b417d409f815a1212030ca070fa1005e6c5801680bf23143f340179032027c1118017013e093c030800d017e095402f8411081e05ac0908575130624241cb8c59193e1d540ef84f88aeb05ac6cc44f994562c245678a6f038239820b5c017013e017c20882550b4a0bd41e780f584aa169429c8a6080bf0184008800d0012))) (q (q (ReplayFast.packedGroup 6 0x1fcc3f787571b261faa3c7cd810b451d8e112817b214d1a8609f86a08eaf170441043578f1e0a7c63f8356852f09ac6674171814e02bc48d86ef06ba32d40b8425d80be20943e889fd0ecd05363b187531a3a1d5a079c27704ba053414b80f314c50d5e3108c230e6a190c2f4864506ae1c6445f8dad11751ec62be8c92891b12343d849bd878e2dfa4dcc1af21b926ce6cd839e933f0fd42a3498b89623aca4becb251e9e2c72164c2c9002525b64ab89528b570cac18441718b5605c24b1c36d05be3aaa4abcce301fe3f324a9c92b004a3f3218dc31b07a9053e3348ed9029d254655889ef018a29c21fac74507e919a6806806d0cd109860578261214d25362888ccc88931124132479189064472164c7910591250e2e1876e9267029c05780130e8a44521aec35d214d13762f284dc91370efc47d4873926612ec44d47718ee212ec258887292270974489825a92370f9426080ad21811dce3048c008ee31dc42568772886b02bc85385c9086903de09d80f686fb0df474947218bfa118c1ef8720922b22dc136878c9227068c0678d8490b717042e1885a921f32d485d42918a2e05c41484901916e088444848fd85ba38fc6d648cb81ba441c66c48c58b76308a45accc11a1204c413248b392ce1bc2458c4b91cd5228645080cb018e262a450c99f019228da44dc4ad0f5d0df64a0858906f9221e2078fb290f3087c63085ae90ef31b41844843946a1212416c8431059218e59e886313ae0cec59b486386820ccc4ec4857815e16821cdc86310ae0e6a436c49b148d218e59b89d706722ce242fc5b90a1625da42bc33f0662276227cc99d09f22a42429caf3158e06f4512484384d609bc45a483f81ba13141f88371094920d60378e44905b215c134885e8fbb148c7eb82e68da7233c4748277114d147e28f8b408a5f214c45841498292256a18ac5130a5d0b4e36985c10b86219a164c37105a50766164831511f5021604281d88da721dc2e289128d6f1624248466b8cae18f22dcd10d162114a629487888b432d8c5a544f9866a2a4a275c4b712351386307905489bb17fc726443585ca352c642439b93b60cd459f435d86e2430a1abc6430c8a232a190c87504e640c218fcc2f12a50bfe1de83b50b6d06ee4fd8a4d03762922157d0c9055d0b9e1b68c94859f11bc170831706c109fe06b827e853f16fc2de85bb10d909fe13f826482932554269894a810325744ab84d31299015e3bc88870d92216200dcd8b00350136657843c803701340408057003619ac7c18ef103a205220aec4230495006e02b8d49003602040268f8302ba05ec0a881618a4624ea0aec08100ae028c00d8f83219e015c6a4801b0c32020402680ad01463e0c8a286e10bf2092c7858bcd08b2421a02bc08100ae01343358ef10292074411241499bfe19aa02bc04d00ae36c402b808102ba197c0a4415d81020134056829e82a308940a5c17b1e4105264d783ce80af015c04081490cbe379c1e741498102013402b885d0b720204026805710ba006c5be80ad0b46003c30a832080af0584040804d0036089405180ad0152015c65a814908b212240269086829302a4308913f0bf603f45d88e4080af020402680ad02c2006c0a5814917ce38d45c883af00ad052e0b08081009a169432f913f056205140a58d0c829318446bc408181021984026801b02a23e0c6a48149056e057430c8b7103060b3c7d6815b07de31240cf8bd8859f3ae4849415d8102198402681490562006c0a886191a923e0c0ae824b02ca0b3c79385151bde375a167c1511f06006c30c804d01020574762824a82bb006c7c186191a92056c1f190931b1e2e8c29b81888293006c0a886191f060204330804d02ba0a8c0a482cf1412424c5b881831d7105760a880810cc2013400d82b305060574167c6191a923e0c6eb815b0496355428a86b71f4a13747b0415d898e424c0ae81c9872e196a0a8c0810cc2013400d8d6f059e05445b881830b4a24240e482b70e160bfc17341c981020b3c0a8866103022dc40e381d11a2a13fc0408661009a0acc058809904ce44da0a8c04d0102072433082b70e16054400d831f20d62404275431f9f4a0bfe23690f1170d07267638e8b01021984026801b05661c2c04781491f2632f457581c91f4a11b45c342f78b4a2424173c2fb2079074e236909305820bfa0e4d06b06b9057623684c702b9020602680810392006c5be86111af2089429a85fa83930134040801b039218446bf41c9809a006c04086111af2197c5ed81c9044a3fc40c087dd13ea448489f41c98c2235e42c9865f17b63e92040c1c91f06074c0bd801b0c32352402682e71c8202040ad8bd8810318640cf808085cf072400d8d49054f363c0538cb483a7006c0e48d491f06013430c81d31f4a056c1538dd683a70f8c05391448393074c1e7804d0392087c1d78b8522520f5c32a8657010e0e7a0e4c01b03920134167802b0b4e0a7e2d2829e859f013411242a98a7a1682153c4891ed9074e0e481d30b460f3c02682a72162025c24491210d490a9e0e481d30b46013414fc9090912116459641d380360724026822500563fc430a8e41091240220e4c3cf009a006c0e4809f0b46089400d809f043e029c8588ca3099a0b94866831f198a013c7dd41c9879e07242d180a7216201340e488191212) (ReplayFast.packedGroup 6 0x3c1c60040179f06005c2c4845e802f115c00b8603003602b487f8ef5215e187c39a861b108220ec07d8899141e1e7207dce6f0ed21a641398043027a03ea30dc885109e1de4507887e8c07005c249c45f105e2104248882688bf007c423401788ae1874330801b08be02b400b445f803e20bc42388270fce118c3b9419585ba1c3200bc0a708f2005c11280af10ae37c40d9900321ba367c0ca90a488af115c00f845f053e02b473788410fa6209c3b48469027a09cc34d445f88ae187400d80ad014e215c00b80af196a06cc802900288af007c03b8e95003e211c4178143104d0a5e28a82e908ae0a5c17c445787ca1a72229c0b717b105c60b88ea6880340641c085d31ed10ff61858a2887f701bc5f043db832e09321c8c61908910df625a8d0280b71cec14587350dda016a1acce2f06af19143fa435586de37142618fc511f60efc0368cba869306bc1c84297835a411c63785d506e500a649580291f9906f64138f5f107903d62f18e10810b0dbc6e283b311f5016e5ae901906c603d200fc05b010a339428d8fcb003e0d5400d401f810a007c0568eee82e3356c0c98c9a803f016c7f180850a363f2c056801f02e2416483d817983ee322a0b8c2d5105e189439a86f70802114c47084b907ba3d0448c40f58ba63382042ceeb00b6021400d82ed12a6016c042801b206a3bbc042801b00b640d47c187f31d2a0bb416a801f0c3e1cd437b90e502e210044638917127a41dc3d340858a2e187402d802d0b9e25fc07a859502f21e7c49a81ad010905e68168f5d0c2e27c207ac05b12fe187401682d5003e22fc2d1882106b20d248168ff10162025c8268e190c421cd437b892701e9016e775861d02f2016c0de851b1b32165400d87090c2e1d147908197200506f60bc805b0146089428d861d037a0df46cc90030f1d06f60bc805b0a36028c7f1801b1b0236645ab900280b705e4056801f00b614541ab8617037a3a5c2a385950b9a23e431287350dee0a5c41741bd85aa05e402d80ad1b32165447c817906ae016c30b80a9014638f41ed80ad003e06f21abc05b1fc6006c2e3903280b7016c775431388e6390a14bcedd1cb5016e0bc80ad1dde007c1898f830c3a05e431287350dee02a416a80ad0a2e171c45f82970996016c7a080f5905e10041fe84b907ba207202dc73f0dba1cd437b80a305aa03d4034806d00b603ac08581391222247c30c881e862705e40568eef1fc605e400d8e95003e187c39a86f705da0b5405685c71de20a5e46e840110560a5c3f641bd88a620ba0bcc1bd06ae185c189817886fb356c750435786ae3bac1798313037a0fec1be822487f70c4c30e8517117e36e40de8f830ed620bc40487690fea191423186f886af3bac16a81bd0626007c28b835686fb05e484b8f3486af20bc3b48819109612ec22f8d910e6a1bdc6988dbf107a3d0441d4313837a294c30e8eeb1b320bc42d1425d90fe1cbc3d441bd837a007c3b487e7105e12ec30484630c3e1cd437b840105aa3baa0dec61d13f9050e2318c0080af38b444e4017802e31fc14f88470ed2209c3f387f5097a182432285891845007e2be8d98802f005c02b801f0036050c3228ff1129e439463f882f1b72118c53d4143a1ca231c4468783117a216430482730b8a118c0de4057802e0f8c00f801b014e0bc423780af19960c4a00fcd990afa050a00bc84d002e015c77581791b323d742ca861a802f029c4268017003e02c4384801b123a015a0decbc11d261cd437b817080af0a7c77a90e5124e17f45e087350dee015c37881718c8a17ac02fc3fb118d005e426801f00be267c00b86030e121fd432281bd003613041f2866102e23dfc4368f58837b0a7c73790af06fa06f45e041719bea006c05786610b42136c0b8819516d9005e6cc8595002e0a2412b821704ba412c4568af684bb15f42ca801702871da440487e71d3a1fd202fc84d00be31fc0a141bd8e6a015e32890f700ad050e14f8143029b1da4258883c82873bd45608c231d26162422b405f803e1c2400d91250449007e30d8357133e27bc88d805d00be02fc0589101003e05342ce814304b9053677a801b0b3a050c62e84430c3e1cd414f90e50eae3f440a6405f8c360d5c4cf89ef0512017405f8ff104ae06f4456805f14a106f612b828909262b1450c89e91e6e06f479e8aee93df186c1ab8179133f02bc487449391d6385424982dd21f5124e4759119147e382c70a90e509250d5e02e899f13de02fc1ab49ef8e12006c057899f0c36167465a8e3d1eca0f9c0f589ee86af16740a1825d02863bd41ab4a01881638f24cfc61b133e27f6384801b05e23baa4fdc0a302f63c845f886b91dc927d60328eac933f171c28b899e923f1cfc36e87350dee244472d860d123d155e2ab8dcc93e7363c29290a68abf157c7c349f18b9a14548a3854693df303c62e49eb96f63baa45fc5cd117e150a4f4c7c70ea61f245b587d08d1f3c6c64541638d1e058a412cb691c6e10ea3b3c767104a010c3e849d984e2395a48dc8490b0e205a472c36b00e122fe70d85a2903711a471747579e8a1d5a14bc6450f8e0a5c40d480190061fe440088bb89221fea410d0350b4623923f9c59513011fc688b8d06836b3fc40da47ef8b7e16ec3e742ad8b2a0ab23abc7570fe11fae70282248e370b7438d47578fda)) (q (ReplayFast.packedGroup 6 0x149c855861d01e2015c293808501e6100430e851d063a3dea079c61d01e2015c0a681a30cc6399424d80f2829b03c42f285ff15821f9c30486210e6a16ec0a686f0834703c4042851d00ae3dec67881a31dea188439a86cb0fce14ac36585e50f1a22dc48086c904be443c067877681e703c4310873b05161cd43658057010a14746e285d301e614ac40440f391223a7c42740858c3a015c07885c91d2a021433180f30cb641b41c98759064103ce04280f11d2a17940798ac10f5a2312079c0f10c3a021433180571cca03ca042c05701e218741aa80850a4e1002042c5c90bce02121aac05701e23a542f280f306aa2b042dd814d18450d562e483550bcf17e427b8cda81e703c42f28e950c421cfc36e87350d96015c40487e70bce2b0446280f3113d179e31087350d9614ae48987f48727331c0d78221106a318c2d981fb0726410a200d0dd063b095c64e412f9a1611e4097405d82e60172110c1af221503c629390ab01e107d60d990dc81e3015c00d80f10bce182477a8c7b112e22741e38f331d5103c6310873d0e221ccc38087350802088402b801b03ea02bc0538c7b215e1c0c2ff812f196a1eb41bb8ac11c6216ec700869b063a1b2407888cc863b1d843bd422183ea015c29589b900ae07d420085ef0c9e1944295864b003617fc31087350d36088446b88cd0c46231a110c7330e021cec145877b0f061e9c3d782210e420f8428987a90f76261430a831d208e355c3df45ef880207d402b85bb0c8e14ac4dc8ac08a570c5449741f583ea126e30487e683eb100400d805703ea126c63f8057025e43740d98434893704bc190c7ad0f2623120fac0570c3a100431087350dee14ac328875d0c9e0c840fa82d50bde126c13987688bdf1a0400d452b8802006c02b86210e6a1c642f786470bd214ac16a87930d03361c1e48be88c8f308c86b87a7211e24da2f7c6470c9a231224dc8750c1a2202200c01b078e015a1c2c05305de361a1bbc1af198e069c1c28c80825f0dbc1f28c7b184e3e6c0978f08862b06bc6638c7311e1097616a831480af149c02b8826845f06bc7b885d72215015e855861d00ae08bc2e0804302e6306c1bb825d0b96100424d851d0cc61bbc18985e58f2a245224dc8ed04e21eea22fc8e904e21eda200c04302e61704737845684bb015c11785c1008605cc737875908ad08be02b822f04ba170402181731cde115c0c0817b0ed209b43fa8ce31082100428883131f8a1304070849b1f1510062e084691bb909762e0804302e610042f287a2845f010c0b985c100ae2dd400d8e6f08ae31fc88286090d0218842f787350e3214c416a82dd0eba08bc64b90dc845f441430486210e661b1c39b8c7f0bfa130401586831bee09741318275045d10062e086811bba1824799437788be015e413858900ae0ddc2e58043030205ec2e08173103e168440c82d90a621c7c38e87190dea1cec39286210c123a5453e851d0801207e2e0804302e6439422b881f05ba14c438e873b0c42202430490ec903f1e9c13888de86ef010c02b85c102e61d6422b84bd14fa289c3048a6310d9015e855804302e6170402b86090c421cd438c853105aa006c1bb8457103e137423c802b1a0e37dc86e8c7e903f010c0b985c100ae18243d1c6210e6a1c6440f8530862706bc67183131cfe003c072437f8f4609b4461437785aa006c330804309520dfc1bb865b0b96397c86690e508f2341c1118b7f143d1e4e321883c8f1f003c84c40578b82010c0b98a7d08ae441426e80568daf327486e4043803e211c021801721b10a9e05782a689eb424c4a68d8e87ff0b741ff40f58bfa1b5436b80f50de1010e021882686b31b7414d405d998e2f4c0c540438f1e39bc2e0878f002e3e7c0ab835912a61da402e896100861f4a1acc5c10f260f343c7882b111a0d645608c231c5e1814857809f12aa256c27a88d286b317043c983cd0e920b544158d0708860d62446c7b70f0611a480f478f8f1e20ac3c985c1079a1d2416a82d91152223486e81b310ae2062454d093111a2b0477b8c22911b0f946b4881890571e4c1e690e5105521b62e0810e905717043a4881f85ba20ba3f9c51d0d391ee62e082dd0e911e5613882690f051e4e00b8fe28f1f12f43b447498bfa3f842f285e30e911de688f84b909761dba3b9c52520051dae3d587928c9319246b143738b8e0dca3abc521202d1cbe25587948e1b060c67242e78a460b9a37cca2d19a91a7e17a8aec8c3f09c434f44f5896e13d208dc11b204910de21b8e0c8c070a4c86944938c8a38a2248cb7716010dce037902686273f140d38372802f007c8558313002e02b4249445f892220ba00bc31300363e0c00f85fd1cde117c30186210e6a005c30f879d117a40ac46b461f802e007c189845f1f06006c30186210e7a1c4430f87351cde17f42e0869b08d23c1409e87688d371edc46b88ce802f254c00b461f9cde1ee455f8958892312444204313904e007c855861f015a0c4c716882e8627006c00f90ab0c3e132c7c180ad0cc222a449190f51272182425c897b1d96251c66b83128c3f005c26e845e8c073a5487f8ef488bf005c22f8f83003e254c301882e8c37182444e4603a1ca180c44c879d117a182481584631fa1180e87285c105ba3bbc0fa44dd8b96345222bcb7509ba308a07dc4b905ba) (ReplayFast.packedGroup 6 0x1ecc680851d0bf615ec2ea85a90bae4034367910b01423592226c14f0036095c31982170e5a26bc5f7414f8036095c024860f029e18dc769860f1fe244046368b670b551076550833b13410e6e00d8de50533085c6458093089904660dc8a050231053e6c582230036095c024860f029e18e432a86570cba373c14c90b5126617ec85d801108163a0c0ff90dd10ee14a214cc2230092006c12b860f0c7219546e7865d1b1644047c2887711e6055c6c58f991e46204c7cf8a7e829f006c12b86330532107400d8257009218cc14c860f014e02bc6f8840d0bf6102485d801b029d0a6600d82570092164c6c5860f22023e1414c815711e620646368f9f08cd0a6600d825700923e64319839b0532164c30784d91f0a44046c5801b18da3ea468480990e6219a464c8ee908ce202c3af439b8036095c31980490b263e6430784d90ae90a662c9860f1f0a44046c5801b08aa055c479829918da119c144839b1fba04f4369472d80de30fa22ac5930c1e206422a84d989921d4222acf852202362c00d82890e5a053c33484d9064a0e6c64c8e0b11d6385422a82db08ce1d7e53380c513c11cb688084bf173e16ae28e85fa8aeb3e140e4446795462aa419a89a48653369439641c9901a1f5c407880b016a112c533404980921d7c194801b04ae15d40568f8505f618a40e4432980921d7c1118328889b01bc5c743298652362c2cf801b04ae3e642d58635102a02b42408d8b0b3e142c26587e48653362c19480ad0b3e006c12b8f9908ce1134479848112ae1eb2226cd8b015a03e42cf844c88cf167c07e8d110f6623cc240854483af07fc70381d68653006c10b8f9910ca167c3eb87f7101e20541068eba823325cc4298d5915710126111875f1032012419440f98cba2dc206ac00708cd012600d82571f323ecc053841102421fa402480d518660f3c645839703bd035632e905c80933b842cf8f3b110e04847d9840b082200b440a821701f230cc1e78ebf03420a3c1ba83871e123c8c6138f9f01aa3f7c08c804881f3167c79d881505aa197467a83971306053c7988d37019e03e479147e982ae405427f83970d9d1f3e13181fb22150ca63af83290f9e006c12b86351f32362c3f4444d902a11323f4c4810b3e140c28588150fcb05dc3a8880a8fab293c14a80c513911eae2ff8601105101265468aab150a012450145298512138c0ab88ff09e21eac5658b3b0a522d123e7c01b04ae0ca4317c62f015e101c0538e3c8f771f7c05a88328f5b006c2d58545851213c45a18b39159235644ed43298ebe362c111859f0036095c1948d070f5a17dc7ec870f0612055c47f84e31f3e1eaa194cd8b0b3e440419485448f5b344c3f247ab954a2a044d38d5915651e8e6d28e348ebf1d7c05687a30036095c1118d99005a18b43198de7194d1d7e111875e8f4f33841b987768ebf006c28b87a304ae3664316875f05ea3cba3afc02d0f4d03e622a875f103a03e43e447a78c5a14cc6eb47a384463baa0bcc17903b91e56144839b20be27e23c6c5cd16dd1e0e3ea80b50ff90a6640887d70fee1fa414c880e8ef728744bc833514351dde1d985d88e271c4c83243a795b20e9c56f4519805605fc28c8f288ed735c42cf863a8ecf0f3482547618b2618ea164c20d0f9d07660ec82c887fb205c42488390ece23541fe475d8c2613ac05385ef04491cbe23e8bcc8e4b356c79382628d031a0415945198bf2146422947219e92004c0c28cd28e37166412944538c32114c00946c98c323d42358c6130cba18ea323c6130c8d15562df87d081bf145c2aa402781be009a291c523212a26e2190c61706411a6e2ff88508d03311415846478cba383a30ac64510b113ae30a84eb0c4705ec11246158bce14aa2f7cf2b0e4e19b4124806b0179179e11280a901461b84795452b9fe213ae2758f27213e3caa275c249048e38ac809449b884631c2232c00d000e3c0c85c8480889f17fc25c871a8803148c7924195832a2d7a1cfc7ab0ed61cbc2754393941a21021aac7fb0c1a1ffa190cd5f012e3caa0e5c17b0396429a18ec6171f5a056c04d8d5f0ab217ea18cc5cb0d722c02172c72704950aae0cb8f2a8397133417382e506da072c1cf41b184f6091a07dc0fb03620f1c235881884bf02b402b41b18c3a021412b80fb03620f1c30e85270b4a162459641b181f617246e88056834706b483d414d913616ba07dc0850b92015c30e88b881bf068c2fc80de810b162402b8085002e053407d8443044622ba0a6c05701f602b435840fb80ae02b404286250e6a1bdc41780fb104d021602b861d010a02b46ba81b1125a35d400d80ad00aa17440db84d1052603b4241814d06be0c6432d82ab194a0a9451089d115f2097c58842df86da0b7c2918eaa8363006c05180a9036232d44b18150863306c413fcf990d4905360d88b2c810b006c1e38057015a006c02b87d3010a09fc417814d00ae170c2e48e9509a2212c60d8173044a41846e986231079021604283190e69053628e83c902990c6641788410fa61fd42598d1c83b30c640ec40858c4a1884304808484bf079c4ba41b18ba2134464f822320b10536447814c83470dbc734414d8b9234b42d781b111c9037e268836f1b8a211406e80df20e503ce7338c8081e311a423188c0810b229c7998465089e224c63d88a280af))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c570832f01da0064541850b00b2282c03189b50be201645058063136a005403a80050ce619d434a867f060a011c571837507660f52031c01901122a0a02cc0191506040c00c8a83000a00744da806302aa142c3468e33078e0162031c01d136a048456b8019150604340918129024e29cc56f8ad5195a38cc5698375071a01f40f38adb057a0e94343836480b3006c34540318036054a00cc00500322ff44da4019827200c4065900115ba025c00c842b06e602f4190806d19410066018813901962b741888adf20020e9c02c80630222056c2078ad71afa00640988ad514e6045403d8265044a05bc3598c391a86282c0db81ed01de30f20b7c019022a01ec56981e70d110446098806b074e2b7c08a809700f603b411280ad02de073c211842d031a04420e7c0bf0906184c123416f81da2b5409c84ed0996337c0858c2915a60a543514111806235f456b83a715b2025c20a8423085a044450580251c79018e02c80310272032c56e8311074e2b7c08a9001012e01ec30180bd0c3210542118f0b00c6282c0128ccb15b208945d18bc918ca073c5f88ad115a62b5c6be816f206d018e04b80bd1e16108c30c8a7315be01ec00a80ef14e608945d1872317e20b4456b837b15b50166018813901962b7418883a715be0454800809700f600140958cc1013a27dc20a805914160ae4076813d1c6e35342458ad100c607bc60b8ae280b3365c07f8abd050a0da402c42b9813a108c66080970062005420a861915b208945d1802b219e2fc46328ad71afa06dc6f18c7882df1b9463c411195aa00540028c790dc61b9433f8c09008a079c0db821915a5023615d830d0dd219ec2f840738d2e19dc2f84035869e10a42109090800b02344da8087141600540488a8301262b4c03280cb2002180c56e9013012e1054215842715b20e9c56f811500e600d433986770d2a26440028c79061a2b545688ad70572126c0b7807f805a004a039c08d136a024454180cb15ba400403290130856108c04b860300fe2b8c0348d7d005a1ca47688c62806b01cc01a407f811a02440888add00fe2b7c188cc31200101fe0488a83022a021c505808d136a0eac0498ad302222b7403f8ad71b4219dc5828ae106b601942e986e5062235f4046809100d20194800842b18ed0c468009013082a10ac1888ad8822302340488a83019626d203fc08d136a02445418669011a0244032807f2026400203fc091150601fc08a811115be109c521407f8ce22b641d4809315a607a4046808714160244541807300ca2fd4342867f0d824004301807f084610b405b818d156d19c60468091133219c421590008ce302344da8091150619a60658adc8c072fcc80040e581ca09922ebc90d16c909de10682770ce2244a2e6cc9d1bd916ae12a901d00350fce0d78cee81b7036c1f98f9a8b4f185c3cd44eb8c2609443b584ea8a8f183c31c451b80aa173c0c1893f20f6146c2a381f705da006c645422f926208ba2c8cf3f1cb108861108cc7041241f22c0c2510c26006c2ba901d0e5e13aa2bacedb0035105e5898b0d082e2c421bdc2bd06f60d9474380468ad70ec460a454d94da18dc535454582721f5452780c513b914a66658d2289e3122c271431198f20c4458f855315ad0e4669081b30a521c9412784f1193909ee13d8391036114a628e861717ca09ec12790c70bf62df484044f18a2e093c7c18f290f4113663078e8886ef3664649802f0b4d08be28b8315035e33247e2826318ce338c1bb8e7f045e2da43f943498c1e1d82014c5cf0a2e24c40d78eeb06923dec01444678306007a226c25100910b26164880287b717dc1ed441d8036095a103c2070ad626ea0e0c619049901fe03f81c1189a04ec107418d8e8a1c8a0afc15f0d5206321dbc43d08720fac5d5439b8f16180c09e88e686e710ac05f431f93a6123c4cb42db863e251a064c0c7019226a20f9c41d06660d044d1419198de0dcc6a040798a2e38e42e683c111f500e6308863e800b01e481b400195322a6c608899d0002176c5434001992633846cc8f7702ce00bc28b80011526001460e8b8519c2324c28b83471e8500161da82c300263c0c5d08fa11c72185c3cd8da280032a6c6cc8c9315320c1c19d8001044e37ec6aa8a83000a1602000ca99000230644ce40018676176c5438c1d1f622a0c4ff8000800b149c0f98a99079a089c2a680050576064454886b50da20b6c01c899c85b70cec2c841dd9a4e34420e4c8a114bd053e0d481dc82331f2410687fc814320d477183d28093006c12b804904463e640a780a10c6e362c05480ad0c1e07247f685fb1b2a0bf42408e9702320e6c0ff8eff00363ffc144850b215a218c4758e150f66172416d8d0113f205dc20e8883018a25ca08cc60f1b16072405681ff1dfe02a400d8f851ffe0a2427883b70f6617244328d0102310ede0fc8c8a83933fb42fd8d951d0502860a780ad1b16088c00d82570092183c05086390caa19746e788f31f0a3fb42fd8d951d063ffc43b85448143006c12b8049029e3e6411185930c6611340e480a10efa158c2ac84550c1e17ec6c580ad1f0a07fc00d8eff076e26bc1ce81ff1ffe1e52050c0a108ab3fd41e740a189961d4430780a08393164c0e443b7899616dc1db8cf6839302b43078f851fea0722050d0ad09963bfc054860f0036) (q (ReplayFast.packedGroup 6 0x25608b809484db17547e041a588c60692133c8310d3d08fe17a8296809b0fb4026423d8b7a178207bc27101ed07d613686a083d312e447e41c7865e11120e2c47f0035067e31d825117ae3be4024418b8b7a0df20aec57d089d04563098251179e3af42f380a901df1b840ae8c6481cf0c7427540d38c421cd439d809b8d7e0a2c0e28fc91d3d01ce08a802880c3142c3d14019803e0182000c001038e00640c5817b030206bc6718cef0132148c0094019909a0004039801f003200ac4af817f01a6039c49a809a81cf000403980190a2e213400f817f00561e6c4af85c71b16324c2d18ba501cd034e41f885c81373d7484b8f9a80e701cc40c407d815a10d2039c01b109a11ac077873b0516242403940198a2e000420e82231b323bac2d1802d0c2e1e6c0d98756800300041118019006e169200cc001083a006430b82231b16071c00d851d1b32062c2fd890900fa034c7c2809b13922c0c40c833f066a2c244218b068137026c23580ef0e6a1bdc1aa820d0f9618343e340d3815a07d4881409b8f861fda03ec001044636644848019038e062c00d904b044610746c5801b100e01f411b823104ca15147098a8c80fb205c30b851d0bf63d343b98f8d077a3fcc51a91030e9e2c2200cc84d0002088c0e3818b0032242400d884b0c0a188439d828b00e720245b087d28033168c6cc40019b16006c112802b00e601f47ff88b500323eb484b9101013634241328d1100da0ae406985a3064e318c0ac8001100a04ec3b240d3a0160e2200cc2250032059c0158d8b214e440c069878f216a17ec64e89350b8e089424b82ad01cf20642ad8de509c1034e112801902ce00ac8538d8b0b46125c2d182e9081e0b0448488191b92166a03ec073044a00640b3807d02b6025c11e90a680fb089400c8167005601f47b38d5f056a24ec85380d305d2103c202881881a701f46af85a3044a00ac24b801880fb01cc112801902ce00ac6c581c70e4a152c30b8d3f0492429c073831d033e375c28a8567121231d459a8afb13aa296c58e8b2512fa29e40f4807d0576045c6034073844a00640b3802b1b16096407680ad01463c84133823d052a384c0818265056a1c9411f8ec917e232bc47b84850ab629dc51089d114ae01cc06942b5838e006c7b38d5f1276168c47b848515f2166c5968db10ecd08f61128167047a0ad48678c9c856b42dc224423d8e4a08f41218ec921010a5611281670056362c14a87251d920e2214acf6712760e22133c2250032059c0158f21015a362c00d8f47003622d4133878f0711099e2d189031bf2246a00cc2250056362c00d82631cfe099c86e8abd1c2602640568295056a006445a910b04123ddc15cc5a51212240a00cc225038e096411390cf00310ad624290130d4900662d289090dc22bc457d8a230d76006214ac225038e060c6c182f6838f006c10b82b5044a071c14a87ce856b006c14a841c854b3d6c39042958e5a30d40498c8b188e39c213dc72d17dd08562c9898083df184c7c241ed95562a9c19a89a883cf0bc43d840218b3200820f1c5930a8d073e1c88084834742247ca82b4831b17dc1f485ee830b2c445868339139505f626d84a282df3e7c5574159871e3e020a9d0b1060104c6477895d027e1ef2094c4710071049631188568247042c7f58063810e018a08dc49d16d1045628b8fc502fa061468783710025044616a87b0821b068c79040efa1561892071c2150f9d023602881da81131fac002407b9ec6354a01bc01f1099008e5d58438804311dc308807b0042025c7c4402180f63be43088477183e195404480211b9a0edc0118540804311dc01c8c1f0caa02240468021006e019412880ba811b15242a182f31995022603d84771df2184460f865501120d8417982ed07620f541db8d81199610c45d18542811301ec23b836105c6307c32a8e3b16f6150a03dc4770072088c60f8655068e1522031c39d171e340202cc39507a2131c17d4047875e0d345d340319b62086200cc5a512122b82002c00500322a0c03189b5008e2b7434681251c2e1c2c30c807b006205645e6845907c6310c71a4031800a00645418063136a011c346812515ba025c385808914e601ec70b861900b2282c00a80750a02143456f8aeb006203b427f808d044a1ca46448ad3219e2b0c69c8ae315ae07a41bd866515b62b641c5843e811b141c286850121260f8c1cb8c432019022669380fd04f6038a03dc0191506018c4da80470d1a1c2c04b8125000a02341e2807b011203f414280e28113022456980191506018c4da80470d1a049404683c5000a01ec6978ad103c6140456f84ed1c2e10543858059141601d45398aeb02362b6c6ce89bc811b00645418063136a011c34681250e16025c39480191506018c4da8047000a1a34092815501fa29cc08280ed02b2385c385861900b2282c00a807505020a945fd8c5115b62e0c56f843706f62b5c1cb911b0a7e0892044c0191506322403dc0191506018c4da80470d1a025c09289f6808f01645058063136a006454180050a16011c0aa84fd024a2b7c521807b065e0d2c1a98ad9074e2b5c20d808c80f70064541850b2242011e00c8a830a1601645058063136a005403a800501da01ec1eb83cf07420ebc1d6837515b22b6c02382bf0cfa1b7c1b3407b86a62b5c1a58ad90576) (ReplayFast.packedGroup 6 0x24e5e884330a3a3632032c0930122021c03280671b16328c636829304a237f40cb85630ad215b42b78231046e39cc6f78f41146a408c11180a9104a09947da81b50546281c44583cd01910a8e1a181c685270a4c6518c6d0752065c2b480131bde02a47d642939bfa328c63683a91abe10cc391822484a72f8c112421387da0c5c7134211906a32e2107c65f172e3ff2071c2891dc6038a0f2c36d00f106b632e847b057e344a0d1c3490caa3ce20a2c17b032e06b46d741078b8e196a041c2550b560222022c7bf0641005600a81251af217d46bd884b0afe161c42388190b9e0d4c2a04015824a084c00a8083008a041c0938de0820f005432f821319660ac2022c0150cbe084c083905c802b197c6bd8253056e081400281a313aa084c6bc8611177e296c09281b70526288c00a807503ca08441518b15023a006c5ca820f01da051402284d50cfa0e84517420f975217641a5815883cb275403a8015000a2bec0f2820f0d8a1b0c33b867f1ee63104197837519550ade01f81248427197c15b821317fa094c32f8d790c222efc48141a38346197c6bd8253040a35e43088bbf12060a8c4e087e28347197c6bd82531af218443f18837016a068c52d41cd839a37da14ecb310aa22c8a01ac3af006a1582027ccc7035e30144ab8fcd044a0a740fd821d009e254a063c311018e032c4ca426b907e2dea06fc1af045e037a12dc5ff0ca508b63078e1c83af32d47e241c5838a0492079c1a70b9606bc079414989c6052459841d3801e1d8c7e941b1874e126c1724185854e07ca09fc1af0b96331c67187430b6504c61f483e507ce0e3c0558012821f096c356822c81cb0394087825f0262229c35b889c82630e4c2e0808500ae017c29386092156188439a813f04d20ba4098887a827f149c04290ab00ae18241c985c100be04fc611887b0442435209fc3930b820b742c4874882630884463410f810a2022072c08501f6236402b80ad01f6017c43785bb01ca187404286630726172c02b80fb010a08846d98589158241e444c40e5810a03ec02b8269044222f202fc05f01ca1da202fc0ad00bd03d61048d3481e30f94223405f826202140db85271f06093c6a481731d8a37dc690805f0b8606dc0878c1b0642222202fc3930b8606dc29380f5079a18640988f83049e05cc76281b1021e09ac07886251bba1cd42f686f700bd04c607a81b7021e1d6430e80f5021e09bc33183cd0a4e3fd4400410f879a0e4c2e1882f1082116c3248e2e81eb021407d80f504de23a404288d90b1222ea07ac5890b8630dc420810f104d039607680570b8604c413983cd02e6039407a88411f06202409f829a826303b402b83cd04e6170c22b80e5896e2102050d10322022e7a045c2812139008e0568023054e022c38580a1081e074c62a84388143022c056909302ad022e1538257015a008c153813103ae103c7d18e7503a639dc163808b059e028407281851031039665f8fa901c9061614488ad03090b3e02b8fc512160a2447581859b160612045c0ad054e022a0ebc131015a0a9c849808a83a70b0473a4131804604c454981d3079d04c601183cf004611b454a8d8b133a02ee19c8818811704c402b8788804702b401182e1054e048404590ff03ae2ef4853408b82f6445c011c46f054e424c3418d0721fe195c05d808b06c2095c7238763062e008c2ce82ce8047317c5ff802281171a0c04580bb0cae088c3a080910e25022e05d82a721fe424c2378c7b01160ec40928213063640d42ce43b1a12631ec3474361844635c205dc6830cae11bc6839093054e0f8c1e2836107a235c40538c3501760ec21e8c2a70e120d861e28c7b054e43fc849846f024a084c410859d17fa0c6e18d8360878b1a0c32c8f568763095c3088eb6871f00442e58525035a0e3a1d6c52119450e3e2d8902f0b69032679180c9071d0ea61f7856f0d910e9e7858ce8874b3204132439d8b3233ea1c7c993019628e214acdad0bda0a52092c25502490e366608cc308710e261f58b6886f714f469c41bb876623d200ec01d18be077a092c37b0cbe19046b0801b1ffa16640b981bb071222bc5b88125108e439469e871f0dfa20ec6b3882e87133ff40dd817b02e6197c320801b0b320dec6b08bcd108e1f9c41d88411a7a1c5c38f87010dfa0e3c3f883e1107906ee5e687e70712197c7fe802b0c82006c2cc8df71ac20e3489f8e1717f206ea1c7c83b1082346441741bb8fa620ec42080b508a206ea1c6c3890cbe18f47fe802b0c82006c2cc8df70f6a17d47458b8b1a5a2eea1c4c65f0c82006c2cc863d0bee22bc8918fa486fb0e5c1e7437b8f6a212a1b9c0f91f4908161028e0705610da63db87a909a61eba1b3c09901fa3eb21b2cd3f0ec50d56322826920410d1e3e2820d0ff10c7674d87cc862326ac8228a3a861b0bec40589cc81bf145c83180df0dce1642182c5ff175d0bde2cc870c85eb131c88b911485e7170425c82e985ba394a087c5fd06fa178c08742d1879a1882099c65d08f60afc68984c70e1e18f42268f2f0a6604ca15fc5f707c6113431e42bd904e12f4056876883e709443ae41ed83e607b215dc01b0e36160215cc5190a2a3ca215ac77d0bad053e2e5814e83af38140eb42ad865e205214bc51d08010a5625c83fe84e3162435e417d897e05f208bc5212145))) (q (q (ReplayFast.packedGroup 6 0xdc184801b044600646e585a504f6173c00f904b15fe271201bc00f00120c240088251066a0cc411180190036372c2d2827b0b9e007c82589c6805f0044111800f0022094489d8009001e0044128802f1b161694184402f8022094424382a70911006682b85a48023003c004801b0032156c008806109f10046112802b001e002400c855b00221dec0848037005e300c0568481057200ca017c2250032003c004855b00221dec01e8055005d00f60158109079e00de2848de503aa34a2008c03d006e003c00c80090ab600f401780410272132c0858509015a004404e8485022a03e41864011801e002400c8d6f002100f601780ad044a00ac00780090032156c2408619057200cc1e78ee51b360542019c61901dd00be00d8f9f001e002400c8037002200bc07c8032806f006400780090ab6171c6f240338012003c00c855b0a12004430986b10266039a017c009001e00647d28647002316944848010803300f41124011963a3c44592400f801e002400d80110c2e006428a802f04a208dc5e3857b0a7a14e46ec87451e5e102c8a388b91e421d5c2d6820304da0f2c03880b9025605f40f5402f8a2a185c6ec8745081621748a340198022185c007802d012e00647c240118022167c017825103de04a43ae402f8022167c79d82ad001e00240178243046e1d1459289d5135a03a2017c011001e00bc12090b70e8a27cc7c2402f801e025c008859f055a3cec004802f164a27543948339017201fc2cd402f801e025c0168011047628047c24011801e00440178033044600da019c01b1b62085c79d80090022003c0178063164a275457d833920962cb400f807f0a6e18640d8402f84a21ac404b91348023168c29e8ebc801f003c12880110b460044017800f04a2185c019805917a2065c2ac802d0b4a24d43cd8efd176a0fd202cc251005a185c11885a50a2a2ef411f87451e42375a019c009001e00bc0088033015a185c2be825100361d147c28dd9003e00044168f211cf20f6c2e982752096201c2aa85de806700b430b80331f6602c428a8efc806700b40194011805e00240088617022e1d1401690a705f900ce053801988163b42008c011081e0044017800f001233b412884850c3212240168e41088213ec7c2878d1e010046017800f04a200240088235003236647c24019806636ec00c4033815a00b40538ccb058e016200cd0bb03d617ea008c009005e003c1288227003209340e085f500223cec03288f700d23c841618d9909322b9c5a18b5113da29bc5678b5503e200cc08e8ddb07462fb2034cfb30f0a3d72032c0ad02423cec00d893504c2126402180c9012232a480a8b8f07f900460088093015a366402ccf3b0036126473a83971952032200cc00f047200640ce801102da024c20585fa8033356c0078239005a0024017825103f2064c82687451e42429c09089bf11ee40a400c402f8446003e00786171abe065c1128fbf00b200bc06a837b0a6e1364358846480b3065c30b8f3b00123efc01780d506f60ae447b848521d62cb2017c2f903a5003e79d8009003601a41248ce9048a184c112802f055219b40b2806700de01643708065001e3c8464680bc80d301a40a385a280d301a40a3c61304961c9c75e406980d20892074c339165901a600087270496186479d8009003631ac1fd805900d205fc032800f1e422fac05ec6a500ff103c2424069803612643ed8903015a2faa02ccf3b1b622e3c24c80590cb62c944ea8339165a14242434065a1620f4a031c3cd11550026031800900d201941608dfd005a44ca032c2c118da01941608dfd003601fc03783fb0646392203fc2c11e060c9c28a80e880d3018c03f809700d101fe0318009016e0b0403f400980c60b041d6800880d33ef403680bc801300340048065058237f400d8e3d00d20c9c1928197013e051451a84330602024c1ed8f3b0b263494148801f04020a34699904b026f261c4cd406980d201b41da87d9131e17244c14065826e149403281b305fd04de160807f000e3e9c09b88791e0642e47de826d18d104de28b80e9814e0352049c00d0012054c712406585820c9c1928e7b032e10cc6af82510001018e03182cd0596002c007801112763b44195406398da328c03180e900ca066404940e9885628d42b48bd080cb01941d783d701d231b48498ca300ca0ebc03181c7043a37f432a865900e202e426f8bd11cda2e74287856d1baa051c13281b51a6903a603283af00e20a4c6368ca300c602e45e881970ad215bc7818f411ce610bc128801b015232a409b800101d108761d7807101722f440cb85691ce6060401282be838f006c10b801b00c6328c6368065038e36342198bd1033208720e3c01b0532328c63683af0a4215a45e880b70172004c623818120fe09ea031c01b00ca320c149806500c60ebc00d82851946071c1118f210eae33447a584d109963ad20e3c2930446328c63682b700ca0ebc00d82850526018c15f82331946362c6368251013e3fc40e342bf971e077a0e3c275176e417c0e383cd0fa1071e82f81c70ea61f4450b87c0856f147451a42a39ce614540c440638466328c6c58c6d04a20a8c03180250f7d018e1d78ca304a2002476f80630af10a8e6518c6d158615942ae8a351a8a348c48480c880cb01946518c6d0526094400d800118d6) (ReplayFast.packedGroup 6 0x69c3ce40638ed2015c01e8735006e018c05580d506ae3f1a06ac4bb105d02ae02b80ab097621ea055c0370c2a020401e87350066149c2fe86f1078e0a7a031c8df0976218401e8735006e347445b403781aa039402f8037072603c40318775097a06c4435406381aa039402f80370726193401e8737006617f4055883d0362018a078c393096a12ac25b883d01ea02ae07880a50156186448740f583621dba01bc0d50a4e00dc06a80e5007a1cf4388805f10c211a439c40d58b12058406a80f519ae03dc0ce83cb078603e20cec0d501ea335c0b080f70c9a00f439a871909ea20f425684af033903de05680fb112a182407b416181aa03d466b883d0c8600cc2c485bb060a38c43a48c230e6a0b54304803d2126444207ac58901aa00cc0b0803d0e6a06cc41e8643060a035407a8161036620f404084ad095e0f1c0cec19d10cd06ce06e883f032b414c790416181aa03d477a88cb01ef149c07d829f006620f432188e1184503d605680d580ae035430c80f521261d144f940f581ea20f402b80330b7601040b0819d0ee103d606a80571e822bac28880cf19e2015c01e87350d321c641e68527008605cc296864d0b82216c07b80e281ab03d406a819503630034040419587ca015c293804302e6403c30b803d0e6a1c641e68081109609746b440d581ea02040ca90dd001a03520d3c2d505b23d7c40c8e09107903d602b819f034e170c0ce804302e603d20d3c057079a010c0b98b75007a1cd4019852710e21de40d38e630ede2dac43441a785a638ba0cfc3c70101067601e873b05160f345b088de80c7018c7af886a82c3122c256804081eb00cc1fb8057079a00f439a90e51ab900ce78c875901ea02a405180330446067c009816101ea00cc0d9823501460674054803d0e6a1bdc328861d034e32d472d81b08367028c054819d01ea00cc111819f002600f439a86f70c3a374c41e8161034e18340d8c8df04de21ea0d3c8db10f9067e83a82310ee500ce05480f5033a193c293822502e606240b28df718362ec442580ff064200cc10b800f15f22ba450881bf1dd903d6293861d00ae095c0cf88cb044a3274866802b031205a4885826300de03d20cfc58901f606742978e2d10a906760568758832b215c04041918a2216ec296414985c63c5a06dc22711960654113814921b60e4c328860901b6244c67882770d9a1cdc3108bc10afa21c415289288293231c25c88bd01f60dbc468851b00f206440a44195844e03ec86d4193869a10e20c6cc2d19a230120c2c2d7103105f623988ae82db35dc2258692811b03640d781d71f8a16cc046851d1f3904f61ef84b306f104be0be80008257102c4df411b80360d9c688408b850e046a040c001025501f660885b8801b01f423e812501020f1c0458c7b1f3202b480d8bdf07ce1be4006883d025e04f41b482db09a63e7c2ff85bb1316232209ec28902ae05b47ee8e0b027a1144556416d82ae05b2097c28902ae1b4c097416d9f3e2a7a097cc110391020603e901b18f60f1c271407d81160f1c42680e5015a04bc63d8ef500fa2504246808107b2256203ec07d1c7220843cf817f0fba429a040c08101ca0b6a03ec0ad078e172403e400d801a429a03ec4cd0cb6198c097800d00fa0794853407d801a1b5c1508cc700f9022e056818502da31ec04580e903e5022e1e3808b0cc610320c2c18504460bac5ea835b0d4d061671c82eb099a31ec133835b082606345ea408b82da0f041e482eb18f602bc0538f83049e022c294835b1291022e762808b0e5230e4157416d878e17440be816d03963e0a0bed03508fa02f40c2416d8cc643ba0b1cd491f06093c3708d5e82a717e449d41518c3618820a4c01f0251051e261883c825743a4094801b08ce007c0c3817f101204ac0b9813381a61f4a095ce9505463bd2094c61d1032006c423858d0b4a03ec09482fb0256095c58e412b832a2062094c25f108d048e30488908243184c31d4073862a01ca04bc5c7056a025a08ecf1512ed045e307865d033d04562cc85c70a8104262c388188097012c7e640498002012207cc285221103be2548b93073d03ae2c781e7103103a612880bd08fa3e92073c59d0291038e4a1879681bf331c0d78ee301c63962006c525001a06cc8298f7b1c9d03560b38042817b2e64000409783fe292a027c223009d024e49880de810f18e432086110899014611290b51fda00ac0e6874c8097012c0288cc7050a338c0d380d9196901fe32184b10de101a63a289b280cb058c3c340638c863242030c6330c6a27b202cc0010022088c00f4041807a1cd42fe87930de100f601e8ef705a100f615383cd1dde189201bc959005f017c4424019877e32e2008c0110b2a324a008c617044a0b8c28a90de801f30dc3e94009814617ba000c81900220944017800100c6006c00c8de50886171c2e58036800300640178de50b9200441118251001e107c7d48617001200441288223003200bc6f280010a3a3bf47b284851e8203ac00d82990a06142c0078e970ae224241d983d30246172c2d48087008606e444540378fde21343e98c37000500666c58011001e09440048309003200f41118dcb0036195432c8299006e270a01ec00f00120c2400882510036088c6e586550cb20a6457f80378b4a007c6e0904a8033003c004801104a2)) (q (ReplayFast.packedGroup 6 0x35cc7c881490ed100ce0118809003e05cc233803300b2212a019c605079a04ca00bc841002e00760018467108d005e040801d08e600cc2be85851aea005c0208377109501061e6857d21ce01da019c003108e020400f8a130fa620bc2df84630c4a1cd4019876904e60692019c22302f90076040801d001a11e400b802302fe0bd200ec003124e00741e68ef517821cd437b88470f62171c16a903b1e25008e0018846803b189439a86f70006211c41d882f1aee044c3b44003800600740198023009e010c0bd9102804700cc12f80230b8200cc00e85270c3a0f3401e87350e32010404080ad008605cc2968d1b0a62144416a8d69008a1a740ab839b0b3a2a62022c033015a007411180428083008c2e083cd007a1cd438c801d002e05cc0198d1b0006149c30e80ad0081008e01980ad0b7616240118085003a010c0b98c1b000600cc293861d008305ec1c8824f054e13741b2835d01cd008e00e80330006008c1f2838f2205008e00185cb0b76162400e804f008605cc02b803d0e6a1c6429882d500461dfc22b84a90066104c32d861d008a198a011c01d0066149c30e8003004624640018033003a149c3038041098e012c0948057027e11e41f981311b521abc1c780a51e61012e00185cb006606bc00e8e711ca2338c02983f30262012c06c838f00563b44282405380660074021905102e62dcc16a8d690101010600185cb0b7600cc30e80e50cc6338c3778cb101de033c41e80410e0a117a027c0ad0065011623c808080671624022801d006602143fc85bb008a00cc02b80030b96021400e81b71132182431087350e661cfc38c86cb0d8e1b7411088bd021e420c10540458066015c0018085044200cc0428045009e12e42c487b904d2048c0a1404f808a1624019808511be09a432285c100ae17f40a887350e6e1bc4833883d01b62272022c7ed0b1238b2019c3cd008a38b400185cb0066014c022803d0e7e1b7439a8703079a00742dd88bd009e338c067805d21361e741f9808d1d4a20f202ec0030c9601745ba4033808a00f439a86f70e320f3414a803280a7011401e87350dee1c641e6829500a600ce022801d0b76000c01e87350dee1c641e684631f0635240b9817b1a36064430680331249014e3228045007a1cd400e85fd0b76013c1348edd0de1013e02283cd003a38b446c4045803a245c00e804f008a000c2dd803d0e6a1c0c38c83cd0b96073c671804b07e6033c046817311c220f41b184950a590116027801d0b7600f439a8719079a000c293861d00a601142ce805f0152093c7798f830f2205cc0bd852d0a2224ea022c0030102149c30e861700be3bcc88d8f8302f6093c05487bf008a052c2418c190abe0c6202fcb5311bd014e0278003007a1cd486a869b126e3bcc2fe873720ce20f405480810b761c641e685cb00a6152c3558d1b05aa05cc0518171196a2ef40ec8f2080a7013c01e85fd0e6e419c41e893d000602a405190a1028a3b42027c01d0b7600f439a87190e6e0f3400185fd008605cc5ba852d1a3614440c0817b009e419c378883d0b4e1e62027c01d0086000c0c0804f0b760f3401e87350e3205cc29685111a360dfc30b8dd6809f0f3400e85bb007a1cd438c804302e614b42888d1b000606040bd884b0c2e1e6c18940338b4e20f2017c1ab1e1d0076040800d000603ec01e87350e320f34293861d005e1674019805300be013c00e8065035e018c16a82ef00fe0dbc0508f0f011502867f4867881172b0441e8081001a03ec01e87350dee34c43c088731c6101fe00185d101f600f439a8719079a16bc2888e0280c7149c2ce80631dca0f1c0068157125a120c0b740658ba216cc031c3c70cc60e2a00ec5d10a4e167402f800d1f3a36ac373801d00c6360c6278279078e120a031c1a90eed017e6f581bb05cd014e0068c57049e1e42019c02f0006020400680fb05be013c0198d49049e054c229404f82f604347f84033800603ec04082df005e00cc0a98453009e03ec00185d101020b7c0178033002602dc0a984530c32088c753824d031a04d4675834b1ee900ce0c08032805f000c07d802f03023524019c0531f6a053c645402f8006020407d86170a3a17ec0a287bf005e067c019402f8c2e14742fd8145005e3e0c4fd80a0806703ec30b851d0bf6000c2e8861d117200cc6638fc50116338a019c0030ba2187445c808101f6185c28e85fb028a00bc0068393107a190c49685e51c6100be1c2879a800700bc0018085007a1cd438c83cd044e149c30e8f831a92093c0b98ec5031237dc69e800502d20194578859d0c2e058c86382830066174c5669012806f127c41e402f80be000c0428527010200bc141828116d900ce01e873b051609c2017c6611f06093c1588ec51fa6091461c89f68007000c02f819f0006017c276802e800700dc01985fd0102185400184ed01ca00f439a869b10de00341c98bae800702042c4800f0b7600bc0068eed000500be0178063015a00f439d828b0e6a162403f88df05e6236203fc5891d460bcc4174063806e0a2478a82170c3a095c0078af6805f00bc02b80330102018c0068479008605cc0558f8f007a1cd438c83cd0bfa14c416a8d0700fe20f2055c08100c6003429380ab0b82038a055c5fd0066015c1e6803d0e6e1cd438c80630102003402181730a62) (ReplayFast.packedGroup 6 0x278a02fc0030036001c0168001116a362c01e8ef9008e01347ff825900be026c02889b713c226342a886351fea321c75a8329051e26844eb822b031e05043ef405f8006006c003802d000222d46c5803d1df2011c02689df00a3000c01e86110e8a001c77c801b0002031c83a8f20809b01340018051010a025c4f2863508a9014600189e70116018422a404d80060b5404980a101562d442a68635018a3fd419480a8808f362c000801b116a02b401680070236240c02389cd012e024c4e740478006089401e8611015a1d1442e8d38807b000c6c58001003622d4056802d000e113408d86a51206120408b8089007a26244e785510f4900f605280d88077006c00089211a2100e621c843d02ea0352016c003007201240168a350c2232bc28e8ca2805b000c01c8049000e3be400d90490006001c043865500720124308803d007632bc6c58001003622d409b80c90bb601fc0168da71b9e211a01ec003000e00e40248ef90036000468880fd02ad00ee11180398006001c00d8001044a00ec3088ef9007232bc210872301323b0201dc003044a00ac003801b00023ffc01d860f065500ee6578fd91fe63a0403690e30ae5001e00180070c6e0894015862b0036000401d804d008e17ec85a803d212e3794760404d800600ec2c980070c6e08943158631003600047ff80ad1fda17ec028865b00be442c131806f04122d3c51a8e4a8077000c0038637044a18c401d80ad009a01442cf853b0cb50146015810109962ec47208480809b000c0038637044a18ac2fd85350b3d00ee003803b0b3d011e2fc84071bad00ee0018637044a00ac31586310a7614d432d85fb0806375a003c01b000222d4001801b00023ffc01d80490c5a013402880470b3e3c940388efd00d2001c0584047800600ec024862d009a000400d863300a2155c06b8fff00e2035402387511f5103561c48d0880e31dcc79040478006196401d80490c5a0134319801b000201c406a84c9018e3afc132838d0712011a06ac3cf1f5213dc6848389087501c60018eff16f20f3a028c2230077014401d8003006608942cf8b8d0c1e42d41bd403b9b1600ea028c2251b1614f401dc6a50006006c000811b015a06b40ab4025800612a432b812500d2133426384cf00a2190c01d86390bee183c2788157004a036c78d877704363e7c03880d509a61d644748959110a0d6412d40d595662a2c2ed8ab480e3190c471894b21f2251c43f8919128a17fc2bf820d031500ee01d835f0006049426784c702ae00ec37c80510c8613340348409004a085c4fa9013026e3e7c3ac811905920d1c18e84510bfe351a01dc0030cae035431e80690c263e6409284cf098e01c2012c4110006104c32c8d1317ba36a401281251caa00ec347822303bd00ee001865700d2049431e86410c2600ec0ab827e81b7000c37c83ce81af000c112862d0bf5009600181250d5e1964015802502f2422a06ac069009102fe8098db6815f241c039c06b1789018e03185c901aa01cc2fc814c8103020408480d2815326a455380ab1555029e4ec8cdd0c3d027e5f9897680e3362c0ab86a480d3000c23882a70c2243f4034800d00e202bc3838e850cae0d348084069813e11c4153861121fa0f8c05382c100d21392053c471054e184487e83e31d0a195c8088caf008d01c630883e3015e029c0b5406980da2fcc7a9405f8056073202ac059032a015c02f8072805f17442688055135e02a4051802f00d202fc1e083c92212035c0388d2f03f6360a06bc0d71cfe362454e40bf8002006c33186110c4e18a405f8d8b0f461a9206cca93018a2952063cee3106a0f5a016c0c712a1002e3f1857f0fc1001e0058007005a27aa06ac14700c601da069c345103102ae19a8818814b0cec40c40a1867e206204dc3371031025e199881881270d0440c408d88c22062045c3311031021619e881881030c2c40c407f8b16206203dc48b09cd01e6250883c80ef128c41e4073894a20f2032c4a71079018e1b7883c80bf0dc441e405d89ae20f202dc0e11079016606e883c80af0fc441e4053898a20f2028c4c11079013e25f883c8097054c3b6404581d20002021c5c7012500f628a8050806b0d2c01a4033858a04aa013c5170229008e1d78ca0803f07b440c40038006213200ec5831031005e1f2883c80070204019803d0fce182400e8023003e000c00b85fd008a1ec431087350e761cdc376828b00860034013882e80871f4c2df8827047a40642e98ce106c60e0c5e587690386010c0de40278e0613b403c802706c60dac41e8a31019e0f241d24045807a1f9c3048023003e005c27682d505da14f41788827072620bc22d807b178220ec02d837721c100ce01e87e70c1200743e98023003e05cc00b84ed101204cc2c280330f62212c1c9882f05aa025c22d86d900f620ea01ec01d0fa6008c00f817300060f3401e83910e6a1cec04d88088087028c13540038046000c00b84ed0102119c0568357001a079c63f8e6f0fa6209c2e2881a8007000c42387f508ce42cc2338357002e13b41c9882f0fa6116c2df8e2f022235b2020c79300e60d5a019c0eb003e05cc0694017802e2104040861d0046007c233818702fe05cc01982570b42202402086050b0a04ca020c5c70102119c10b801f0fa6003c3f3884b105e09bc2df89710c12)))) (q (q (ReplayFast.packedGroup 6 0x642ec8835077e0ef420b40198006005409280390026152c0d08005001200b400c802304220eec77d8b1716222a3c2a780cb162a0d444e540238006152c01c801500323e8409280130012008c0618de914ea2c3c589848f00ca01dc2fb866a804700e400a80190026152c0d080050012008c2a780371622294420c8b12806f000c0098fa1024a00b441a828f065a04b409382cb00ca007c5958b3116522a5c1a880cb063d008e52e8b3308322cba00cc003024a004c2a581a1000a00240168f6b1bd2084401b40158026152c0d08015004600fa00ac0390026152c00480150bb201b41df83bd01823dbc5894015800600b400c847d0026152c0d085d90dce01b441a83bd181608940158015008e16642e640398a9600ec01c4047800602641b39097196a44fc0798e8a802b000c002802d1af2005414e85f7043244fc00f8155020a0d9c03c403d8a961dda01dc0130eed00e6009854b03420024016803909d200ec01e856b162d00f6002854f007a00fe1ad8158807b00240168425069e2c5201dc0030026152c0d08005001200b40928211162e3dac2a7834d162900e6009854b0342001401680390046251401d803d0a9e00fc1a68b30807f13bc1a68b2c807b2cbc2778b328077000c0928013001200f458b803b153500f600181250026152c0d080050a9e0d340098009162a2a6401dc127051d008e2a580228073004c2a581a1000a002401681591b6a25147b5835b00060014092906909de0a3c0938a930aa62a6a01bc00520d236d420c8bf68027000c0098031041226c40fd803b005a00e42ba85ab227e01cc89c884b0006014c2d58575007a35e40ac85f71f4200da01ec00306b6049201cc003002600c4035803b00ce00b470f8289044a342445a805b18be00ac02c80b108fa1a92018c01b000e0a22009c003001200b401c8073162601ac0608a51023e00ec0f0806f00ce00c432f82b30d02004c15880ed2212272c0fe8b170756040c65e8a1914ea01d43338094806300b40358e1f006100ee01d802d0072007a01dc0030fce01ac037802d00f600ec70f865f0aea2efc13e8a588077000c0048b1303f6019c89f8289044a22d462f8db68073000c2ba802d1c3e01ac0338031051208940038c5f08ee22d435240318012304404f4013841e000a004c003005a09d4004865f0aea16ac15982b10272023c005801306c63e840578031007200ec01e81fd010636d401f403d800600b400485750b56197c13a82b30272002c00983630562023c0578031007200fc01d8fa1007a020a01fc94b09e6229201ecdb50772176201dce7d114d00e6001802d001215d432f827505660ac40478013015e00c40058bbf0b56081401e4031800600c4004865f00a6006c0928275056603f403c85f706b635e2018c0030012197c13a82b10566023c01691390432000c0048ffd0006002432f82750562074468b8147000600b400482750cbe0ac4159808f17520f52009c0030012006c092865f04ea0acc01680312272004c23e8ff106b63ff45dc8003002a0022018c0030012006c092835b00060024018865f04ea0ac40fe81f71af217d42db40318006002432f827505660ac404782190006002432f827505620acc11281d1020a345a009c0030012197c13a82b10566023c018400b8576000a004c00304ea002c3098001048e09240048013017a065c2cb819908fa11dc090809d0caa195c75e815b1c2e404c790810b00da1ae45e48c7c8027000c00582750c26092412380031ab60024000802d03e601a46b88477016e02e475e86550cae3eb46aa81650cda01bc0158bb91e42012c0ed8d9d01fe314a004c0030002184c00890410df20894004815a80173c54001827504ca098c1128007013207fc0b3802b002600e445a847708fa3eb41b38059020200ec0e6865b0c4e18c46578bf11b36147c023800b007e240a023c02d09e200f600f91428077000c0038d81004d00e60018225005609d4131816704ca026400380391b0216646658e910c8100e613a8c9d04c500b60018225005a09d401d8b950b3200e413282630132059c01585a10026073477f9100807300cc01680391e2900ee01680390066001c78a402d805a00e60e28002805b000c01982251ade00b47ca82891dc6001c62f847f03ba1a92016c02d0067000c32e8bcf08fe0002016c0031ade3e6403e847f1b16217a00fc83b09a62102003cd8b003600040038d110122349a003c01f000600e4226803d0076001c019802d0c7617d469180471ff60dca023c03b00363e7a016c0030076006c0164033800600f401d801b009a00b632e8f9e803f000c01c803d007600b4003801b0002007c0268387072a197475f8d091e120264858830f006600da01cc003007a00ec0168007003600043088ef9116a362c0ab8f9f0072011c31a801f009b0e5c1ca865a808f000c0038ef900d200ec00d8001044a00ac84b8ec0807b000c01d8007007a1134112802b079e2eb47fd8823212e241201ec003000e3be41e7403b800600b4003801b000222d46c5803d1df2011c02680510076017c1948177014a299201dc003008e001c01e8ef90c22362c000801b116a00b47ff8ff50c6a0a5c1db8e210aee00ec85888150191017e001803d0c2202b478040518006006c003802d000222d46c5803d1df2011c026805f00a2) (q (ReplayFast.packedGroup 5 0x1400180130df220bc010883b07ba005441384b90b7a202401385c705aa004477f844b21f21bfa009c003002620bc26390708033005415e40138006001400a8827030a12e4300865d0012078c42581090b7a2024009836307021bd43958b610fa619bc02080430bca1d2a009c0030cba078c3d3400980060054413865d088611d423f847b107620bc25c818514661bec38e86eb0de60a2c00488470b8e145c2de838101020d8c42585af0c1e164c6ef8d510692339c1034009800a000c0c284b910121704004884b0a3a01fc009838116c2034c2e983630fa60c1c6648490802b0f1c0018005001a20bc019800109921974046844d000e00c423a8f1516e200547be800f15f90036001800100d20034226401599ea000a009c5bb00fe1772008c0030b9e19740008049030611fc1ce400b800609440004009803a3fda002c00304aa00060018015000a002c00086130012004c75e81730022008476184770b2e20bc22e8b110e4e092c0598809108e212c0a08d3d019a1a4438f40118006001400c8ebd0056028c00580010c2600b42f782ab00222ee460c814b13f63b4402b84f1003e3abc4fa80be80330064002801500160024016801b1b621eac0ab8f9f108e25a42dd880921b21d1a00dc003002a001400086130036008c820852a804700547d2401b800600140008011008900560018005000201a4056812f0df2005200cc013000a00040168393096e12d4056800d0eb5005602281f2802700b44204005800600640028015002600b400d89b11bd23b8c1478289178604b409382252216317c3528db708ee007c425860f0b2e18ec32b807900ee17e42d6822c8037000c2d5884a8033006400180050012165c009860f04a618fc76185ab005a3e6452887bb0f06050454781571fda0d2c2bb4005800a00c4004801b1616000c0048d8b139600b44cc83cf06fa2c341ca80bb014a2c447fc8b14803700c40048d8b13960284055809316222c3401a8b14800b000c009801900d200240188023161600dc002860f003600540168c8b079e0e6401c803b0b26136428a87548077000c034860f1a7100e60048a1915ee057c562403780062f8c0cd81a31be5008e00c80310012362c4e58007003600b405080ab16222c3421583231c6a047200cc84b002b005401880130a9606840028009007a2c5c7b5854f043e2c54670859e802b000c009854b0342001400480150aea3b0c0118bc31a0a0062011c003002a11dc2ba86110026084c0118de9051e0a245ce812d044a2ec40158e228047000c2a5801500763b0c00981a1000a002400cc34d1ed50056001854b0026002401c8015024a) (ReplayFast.packedGroup 4 0x56001800112de18d45c94013800a00240088827001a0e4c2ff88091082050400587e70fa6170c1aa87f5001e085c14d86d51f8e190c4b3805502ad004600288090012210425a800b0fce17fc0a085c106aa1fd41ba80110b96088406f896c802300141ba8809001221040a087d304de003c10b829b0daa1a6c75789668013000c00a88270022211c00485e90bd6004c417801717ae212c2bf81e8802f00240038356802700241ab80070012190c00b8357000a00040198b4b04463ffc3b94009800a00544138011108e17042ff8809000200cc00e8009105e01a400c804910ae02b43b4813b0e8e09d483a8f148013000c00e8015006600444238009104e0fdc16e80130036112c5eb883b1096057477c401d8006001432e880921b209bc265905d0fa5004e00280030022211c00a8009006620bc41382dd00362f5c42584b91012004c24987f48027001400180130022211c00a8009006620bc41382dd00362f5c42585130fce401c45a911b06061844160883b016a0fe453585511489004e001800500661f9c00a8009002220bc423882705ba006c5eb884b0c16144c25c8013200e22d45728a67016a08a441d85f31df20f7c02e8192802700141448012803700140038031011a0bec009cf151671004600880030cba190c02781068023))) (q (q (ReplayFast.packedGroup 3 0x211a007c00510120024420814100221f4c14d86db0e22003c056882f0726117439c400f800a20240048841028200443e9829b0daa16fc1378217001e1da40ab84b712ca22ca008c003000a0044423800b0fce00244208809042a004c3b480170fea00540fa85bd019e03440318826802f060c0144015800a00244208769096e055c404814100161f9c3fa82891e2a25ac1aa40138006002428d82f7079d00460028809001221040a0800b0fce17fc0088827001a0e4c00980150b760d5401787f4802b00140098011104e0024420800d105e11741c9880902821da486c8157002a00142ff8141001616ec3a380a71e29) (ReplayFast.packedGroup 2 0x1da40078009108216f42df88270fa600340a3822f0e2a20ba008c00f09a2209c2de8005001e133c41780091082180425488090282002c3f383550fea004413782210fa50046002800310120024420800f0952002c3f384cf105e18040a083550fea001c02983df08ba190c26888270cae04f4458801f1d62)) (q (ReplayFast.packedGroup 1 0x600180010c5e0092002c005000600440068015000e00240ab8769101221040a0800b0fce11740b6883b014e11dc4b7400d801a16ec423400d8022) (ReplayFast.packedGroup 0 0x1e000441786010009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22861 : (runProg 6 (evenMask 217) (s22861,get4 s22861 0) p22861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h89 h90 h94 h104 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u56 := (R (R (R (R (R Z5191 u20 20) u63 63) u84 84) u120 120) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22861 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5120 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1169 71),Z6942,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2162 u10 10),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z5291 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1584,Z7408,Z1584,Z1584⟩,(R Z2290 u76 76),Z3375⟩,⟨⟨(R u74 Z685 74),(R (R Z5686 u63 63) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1762,Z7708,Z1762,Z1762⟩,(R u104 Z2489 104),Z3716⟩,⟨⟨(R u90 Z907 90),Z6750,(R u90 Z907 90),(R u90 Z907 90)⟩,(R Z1945 u40 40),Z2668,Z4969⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5142 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1248 57),(R Z6997 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2217,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5476,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,Z7461,Z1639,Z1639⟩,(R Z2344 u125 125),Z3458⟩,⟨⟨(R u7 Z725 7),(R (R Z5737 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,(R Z7750 u28 28),Z1805,Z1805⟩,(R u121 Z2548 121),Z3800⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6785,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1977,(R Z2716 u84 84),Z5014⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z247,Z247⟩,⟨Z1386,Z7211,Z1386,Z1386⟩,Z2241,(R Z3123 u122 122)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5544,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u65 Z1689 65),Z7518,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2380 126),Z3545⟩,⟨⟨(R u12 Z777 12),Z5796,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1834,Z7780,Z1834,Z1834⟩,(R Z2607 u122 122),Z3866⟩,⟨⟨Z1088,Z6825,Z1088,Z1088⟩,(R u104 Z2057 104),(R u62 Z2789 62),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5246 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1487,Z7262,Z1487,Z1487⟩,(R u12 Z2257 12),(R u126 Z3306 126)⟩,⟨⟨Z644,Z5623,Z644,Z644⟩,⟨Z1740,(R Z7595 u28 28),Z1740,Z1740⟩,Z2438,Z3642⟩,⟨⟨(R u1 Z817 1),Z6041,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1868,Z2647,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z1129,Z6859,Z1129,Z1129⟩,(R u57 Z2095 57),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z5096 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),Z6957,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u74 Z2169 74),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5306 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1601 u127 127),Z7440,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2294 u76 76),Z3385⟩,⟨⟨(R u74 Z696 74),Z5696,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1771,Z7728,Z1771,Z1771⟩,(R u104 Z2497 104),Z3754⟩,⟨⟨(R Z913 u84 84),(R Z6754 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u104 Z1952 104),(R u56 Z2677 56),Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5151 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,Z7018,Z1355,Z1355⟩,Z2223,Z3104⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z5498 u63 63) u127 127),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1650,Z7470,Z1650,Z1650⟩,Z2348,Z3489⟩,⟨⟨(R u71 Z740 71),Z5755,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1815 u67 67),(R Z7756 u28 28),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2576,Z3830⟩,⟨⟨(R u117 Z1053 117),Z6791,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1996 7),(R u117 Z2749 117),(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5185 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1390 u89 89),Z7234,(R Z1390 u89 89),(R Z1390 u89 89)⟩,Z2245,(R u62 Z3182 62)⟩,⟨⟨(R u12 Z555 12),(R (R Z5558 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1698 65),Z7535,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2388 126),Z3589⟩,⟨⟨Z794,Z5809,Z794,Z794⟩,⟨Z1847,Z7801,Z1847,Z1847⟩,(R Z2612 u122 122),Z3876⟩,⟨⟨Z1106,Z6837,Z1106,Z1106⟩,(R u104 Z2069 104),(R u126 (R u117 Z2806 117) 126),(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5259,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1504 62),Z7270,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u12 Z2261 12),Z3326⟩,⟨⟨(R Z650 u69 69),(R (R Z5637 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1746,(R Z7633 u28 28),Z1746,Z1746⟩,(R Z2452 u127 127),Z3651⟩,⟨⟨(R u65 Z847 65),(R Z6311 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1899,Z2655,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z6870,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2119 121),(R u57 Z2942 57),(R (R Z5103 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5131 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R Z6982 u28 28),Z1210,Z1210⟩,(R u74 Z2180 74),(R u121 Z3047 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5442 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1605 u127 127),(R Z7445 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2316,Z3437⟩,⟨⟨(R u7 Z710 7),Z5709,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u3 3),(R Z7737 u28 28),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2507,Z3762⟩,⟨⟨(R Z943 u3 3),Z6760,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1957,(R Z2690 u20 20),Z5003⟩⟩,⟨⟨⟨Z141,(R (R Z5157 u20 20) u84 84),Z141,Z141⟩,⟨Z1372,Z7185,Z1372,Z1372⟩,Z2228,Z3114⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5510,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1654 u94 94),Z7485,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u62 Z2358 62),Z3501⟩,⟨⟨(R u71 Z748 71),Z5761,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z7766 u28 28),Z1820,Z1820⟩,Z2586,Z3854⟩,⟨⟨(R u117 Z1064 117),Z6802,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u104 (R u71 Z2012 71) 104),(R (R u117 Z2767 117) u125 125),Z5036⟩⟩,⟨⟨⟨Z290,Z5222,Z290,Z290⟩,⟨(R u90 Z1424 90),(R Z7248 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u12 Z2249 12),(R u62 Z3193 62)⟩,⟨⟨Z609,(R (R Z5576 u63 63) u127 127),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z7568 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2394 126),Z3613⟩,⟨⟨Z804,(R (R Z5822 u63 63) u127 127),Z804,Z804⟩,⟨Z1854,Z7828,Z1854,Z1854⟩,Z2623,Z3881⟩,⟨⟨Z1115,(R Z6844 u28 28),Z1115,Z1115⟩,(R u104 Z2078 104),(R u126 Z2818 126),(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5268,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u62 Z1516 62),Z7289,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2271,Z3341⟩,⟨⟨Z655,(R (R Z5662 u63 63) u127 127),Z655,Z655⟩,⟨Z1752,(R Z7650 u28 28),Z1752,Z1752⟩,(R (R Z2475 u40 40) u64 64),Z3672⟩,⟨⟨(R Z859 u89 89),(R Z6495 u28 28),(R Z859 u89 89),(R Z859 u89 89)⟩,(R u117 Z1914 117),Z2660,Z4927⟩,⟨⟨(R u7 Z1146 7),Z6881,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),(R u57 Z2947 57),(R (R Z5109 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6992 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2196,(R u121 Z3060 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5463 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7451 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2334,Z3452⟩,⟨⟨(R u7 Z719 7),(R (R Z5724 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,(R Z7741 u28 28),Z1794,Z1794⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨Z961,Z6775,Z961,Z961⟩,(R u104 Z1963 104),Z2706,Z5007⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5163 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1376,Z7200,Z1376,Z1376⟩,Z2237,(R Z3118 u122 122)⟩,⟨⟨Z538,(R (R Z5531 u63 63) u127 127),Z538,Z538⟩,⟨Z1659,Z7503,Z1659,Z1659⟩,(R u62 Z2365 62),Z3519⟩,⟨⟨Z758,(R (R Z5778 u63 63) u127 127),Z758,Z758⟩,⟨Z1827,Z7772,Z1827,Z1827⟩,Z2598,Z3861⟩,⟨⟨Z1077,Z6811,Z1077,Z1077⟩,(R u71 Z2019 71),Z2772,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5234 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1447,(R Z7254 u28 28),Z1447,Z1447⟩,Z2253,(R u126 Z3207 126)⟩,⟨⟨Z631,(R (R Z5607 u63 63) u127 127),Z631,Z631⟩,⟨Z1724,(R Z7590 u28 28),Z1724,Z1724⟩,Z2429,Z3617⟩,⟨⟨(R Z809 u76 76),(R (R Z5842 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1858,Z7851,Z1858,Z1858⟩,Z2643,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z1124 u94 94),Z6849,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R u104 Z2082 104) u120 120),(R (R Z2876 u120 120) u127 127),(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5275,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1574,(R Z7360 u28 28),Z1574,Z1574⟩,Z2279,Z3355⟩,⟨⟨(R Z677 u10 10),(R (R Z5671 u63 63) u127 127),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1758,(R Z7693 u28 28),Z1758,Z1758⟩,(R u104 Z2485 104),Z3710⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6721 u28 28),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z1930,Z2664,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u71 Z1161 71),Z6906,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2157,(R u121 Z2961 121),(R (R Z5116 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5121 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),Z6944,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2163,Z3018⟩,⟨⟨(R u71 Z362 71),Z5296,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1585,(R Z7413 u28 28),Z1585,Z1585⟩,(R Z2291 u76 76),Z3376⟩,⟨⟨(R u74 Z689 74),Z5691,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1763,Z7710,Z1763,Z1763⟩,(R u104 Z2491 104),Z3735⟩,⟨⟨(R u90 Z908 90),Z6751,(R u90 Z908 90),(R u90 Z908 90)⟩,(R Z1948 u40 40),Z2669,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5143 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z6999 u28 28),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,Z2219,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5480 u63 63) u127 127),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1640,Z7464,Z1640,Z1640⟩,(R Z2345 u125 125),Z3469⟩,⟨⟨(R u71 Z733 71),(R (R Z5742 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1808,(R Z7751 u28 28),Z1808,Z1808⟩,(R u121 (R u117 Z2550 117) 121),Z3823⟩,⟨⟨Z1023,Z6786,Z1023,Z1023⟩,(R u7 Z1990 7),(R (R Z2717 u84 84) u120 120),Z5016⟩⟩,⟨⟨⟨Z267,(R (R Z5178 u20 20) u84 84),Z267,Z267⟩,⟨Z1387,(R Z7217 u28 28),Z1387,Z1387⟩,Z2242,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z545 u67 67),Z5546,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u65 Z1692 65),Z7520,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2382 126),Z3546⟩,⟨⟨Z782,Z5800,Z782,Z782⟩,⟨Z1838,Z7792,Z1838,Z1838⟩,(R Z2608 u122 122),Z3868⟩,⟨⟨Z1090,Z6831,Z1090,Z1090⟩,(R u104 Z2058 104),(R u62 Z2790 62),(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5248,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7263,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u12 Z2258 12),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z646 u69 69),(R (R Z5624 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1741,(R Z7596 u28 28),Z1741,Z1741⟩,(R Z2448 u127 127),Z3644⟩,⟨⟨(R u1 Z823 1),Z6043,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1871,Z2649,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6861,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2112 121),(R u57 Z2938 57),(R (R Z5097 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5127 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z6961 u28 28),Z1182,Z1182⟩,(R u74 Z2171 74),(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5312 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1602 u127 127),Z7441,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2295,Z3386⟩,⟨⟨(R Z702 u94 94),(R (R Z5697 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1773,(R Z7733 u28 28),Z1773,Z1773⟩,(R u104 Z2498 104),Z3756⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6755,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u104 Z1953 104),(R u56 Z2678 56),Z4986⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5152 u20 20) u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1358,Z7032,Z1358,Z1358⟩,Z2224,Z3105⟩,⟨⟨(R u74 Z484 74),(R (R Z5502 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1651,Z7472,Z1651,Z1651⟩,(R u62 Z2351 62),Z3491⟩,⟨⟨(R u71 Z742 71),Z5756,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u67 67),(R Z7763 u28 28),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2581,Z3831⟩,⟨⟨Z1054,Z6792,Z1054,Z1054⟩,(R u7 Z1997 7),(R u117 Z2755 117),Z5029⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),Z287,Z287⟩,⟨(R Z1391 u89 89),Z7241,(R Z1391 u89 89),(R Z1391 u89 89)⟩,(R u12 Z2246 12),(R u62 Z3183 62)⟩,⟨⟨(R u12 Z564 12),Z5560,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1700 65),Z7536,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2390 126),Z3591⟩,⟨⟨Z798,(R (R Z5810 u63 63) u127 127),Z798,Z798⟩,⟨(R u104 Z1849 104),Z7806,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2613,Z3877⟩,⟨⟨Z1108,(R Z6839 u28 28),Z1108,Z1108⟩,(R u104 Z2071 104),(R u126 (R u117 Z2807 117) 126),(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5261,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1509 62),Z7274,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u12 Z2262 12),Z3328⟩,⟨⟨(R Z651 u69 69),(R (R Z5642 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1749,Z7639,Z1749,Z1749⟩,(R Z2453 u127 127),Z3656⟩,⟨⟨(R u65 Z849 65),Z6313,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1900 117),Z2657,Z4923⟩,⟨⟨(R u7 Z1141 7),Z6872,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2121 121),(R u57 Z2943 57),(R (R Z5104 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5132 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1222,Z6983,Z1222,Z1222⟩,(R Z2183 u122 122),(R u121 Z3048 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5453 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1606,(R Z7446 u28 28),Z1606,Z1606⟩,Z2318,Z3439⟩,⟨⟨(R u7 Z713 7),Z5711,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1791 u3 3),(R Z7738 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u57 Z2509 57),Z3763⟩,⟨⟨Z954,Z6762,Z954,Z954⟩,Z1959,Z2694,Z5004⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5158 u20 20) u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1373,Z7191,Z1373,Z1373⟩,Z2230,Z3115⟩,⟨⟨Z493,Z5511,Z493,Z493⟩,⟨(R Z1655 u94 94),Z7486,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u62 Z2360 62),Z3505⟩,⟨⟨(R u71 Z749 71),(R (R Z5767 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z7767 u28 28),Z1821,Z1821⟩,Z2589,Z3858⟩,⟨⟨(R u117 Z1067 117),Z6804,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u104 (R u71 Z2013 71) 104),(R (R u117 Z2769 117) u125 125),Z5037⟩⟩,⟨⟨⟨Z292,Z5224,Z292,Z292⟩,⟨Z1427,(R Z7249 u28 28),Z1427,Z1427⟩,Z2250,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R Z620 u5 5),(R (R Z5580 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1706,(R Z7578 u28 28),Z1706,Z1706⟩,Z2402,Z3614⟩,⟨⟨(R Z805 u76 76),(R (R Z5827 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1855 104),Z7830,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2632,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1118,(R Z6845 u28 28),Z1118,Z1118⟩,(R (R u104 Z2079 104) u120 120),Z2825,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z334,Z5269,Z334,Z334⟩,⟨(R u62 Z1520 62),(R Z7322 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2273,Z3351⟩,⟨⟨Z656,Z5663,Z656,Z656⟩,⟨Z1754,Z7652,Z1754,Z1754⟩,(R Z2477 u64 64),Z3675⟩,⟨⟨Z864,Z6717,Z864,Z864⟩,(R Z1919 u69 69),Z2661,Z4929⟩,⟨⟨(R u7 Z1148 7),Z6883,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),(R u57 Z2948 57),(R (R Z5110 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5138 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1232 u120 120),(R Z6993 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2207,(R Z3069 u127 127)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5465,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7452 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2336,Z3454⟩,⟨⟨(R u7 Z720 7),Z5725,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,(R Z7744 u28 28),Z1796,Z1796⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6782,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u104 Z1965 104),(R Z2713 u120 120),Z5010⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1377,Z7201,Z1377,Z1377⟩,Z2238,(R Z3119 u122 122)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5534,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u1 Z1663 1),Z7508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2367 62),Z3521⟩,⟨⟨(R u12 Z770 12),Z5781,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1828,Z7773,Z1828,Z1828⟩,Z2599,Z3862⟩,⟨⟨Z1079,Z6814,Z1079,Z1079⟩,(R u71 Z2021 71),(R u62 (R u56 Z2783 56) 62),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5236,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1469,(R Z7255 u28 28),Z1469,Z1469⟩,Z2254,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z632,Z5608,Z632,Z632⟩,⟨Z1726,(R Z7591 u28 28),Z1726,Z1726⟩,Z2431,Z3618⟩,⟨⟨(R Z810 u76 76),(R (R Z5846 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u104 Z1861 104),Z2644,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z1126 u94 94),Z6852,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2083,(R u56 Z2885 56),(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5276 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1580,Z7367,Z1580,Z1580⟩,Z2280,Z3359⟩,⟨⟨(R Z678 u10 10),Z5673,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1759,(R Z7695 u28 28),Z1759,Z1759⟩,Z2486,Z3712⟩,⟨⟨(R u90 Z895 90),Z6727,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1931,Z2665,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z6913,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2159 u10 10),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z5117 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5122 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),Z6950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2164,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z5297 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1590,Z7421,Z1590,Z1590⟩,(R Z2292 u76 76),Z3382⟩,⟨⟨(R u74 Z691 74),(R (R Z5692 u63 63) u127 127),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1764,Z7714,Z1764,Z1764⟩,Z2493,Z3737⟩,⟨⟨Z909,Z6752,Z909,Z909⟩,(R Z1950 u40 40),(R u56 Z2671 56),Z4980⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5146 u20 20) u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z7001,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,Z2220,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u74 Z473 74),Z5489,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1642,Z7465,Z1642,Z1642⟩,(R Z2346 u125 125),Z3470⟩,⟨⟨(R u71 Z736 71),(R (R Z5746 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1813 u67 67),(R Z7752 u28 28),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u121 (R u117 Z2551 117) 121),Z3827⟩,⟨⟨(R Z1044 u5 5),Z6789,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1992 7),(R (R Z2718 u84 84) u120 120),Z5019⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5181 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1388 u89 89),Z7223,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2243,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u12 Z551 12),Z5549,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),(R Z7522 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2384 126),Z3547⟩,⟨⟨Z787,(R (R Z5801 u63 63) u127 127),Z787,Z787⟩,⟨(R Z1839 u40 40),Z7794,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2610 u122 122),Z3874⟩,⟨⟨Z1098,Z6832,Z1098,Z1098⟩,(R u104 Z2061 104),(R u62 Z2792 62),(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5257 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7265,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2259,Z3318⟩,⟨⟨(R Z647 u69 69),Z5632,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1743,Z7608,Z1743,Z1743⟩,(R Z2450 u127 127),Z3645⟩,⟨⟨(R u65 Z840 65),Z6305,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1893 u5 5),Z2651,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6865,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2115 121),(R u57 Z2939 57),(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5128 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1197 56),Z6978,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u74 Z2175 74),(R u57 Z3034 57)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5430 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1603 u127 127),Z7442,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2304,Z3388⟩,⟨⟨Z705,Z5700,Z705,Z705⟩,⟨(R Z1787 u3 3),(R Z7734 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u104 Z2500 104),Z3759⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6756,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u104 Z1954 104),Z2680,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5155 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1363 u28 28),Z7179,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2225,Z3106⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5508 u63 63) u127 127),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1652,Z7483,Z1652,Z1652⟩,(R u62 Z2354 62),Z3498⟩,⟨⟨(R u71 Z745 71),Z5759,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u67 67),(R Z7764 u28 28),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2582,Z3833⟩,⟨⟨(R u117 Z1056 117),Z6794,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u104 (R u71 Z2007 71) 104),(R u117 Z2761 117),Z5030⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),Z288,Z288⟩,⟨(R Z1393 u89 89),Z7244,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2247,(R u62 Z3191 62)⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z5565 u63 63) u127 127),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R u65 Z1701 65),Z7550,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2391 126),Z3593⟩,⟨⟨Z799,(R (R Z5816 u63 63) u127 127),Z799,Z799⟩,⟨(R u104 Z1850 104),Z7813,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2619,Z3878⟩,⟨⟨Z1109,(R Z6840 u28 28),Z1109,Z1109⟩,(R u104 Z2074 104),(R u126 Z2815 126),(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5262,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1510 62),Z7276,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2269,Z3335⟩,⟨⟨Z652,(R (R Z5646 u63 63) u127 127),Z652,Z652⟩,⟨Z1750,Z7641,Z1750,Z1750⟩,Z2454,Z3661⟩,⟨⟨(R u65 Z853 65),Z6333,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u117 Z1903 117),Z2658,Z4924⟩,⟨⟨(R u7 Z1143 7),Z6879,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2123 121),(R u57 Z2945 57),(R (R Z5105 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5133 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1229 u84 84),Z6988,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2189,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z398 1),Z5454,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,(R Z7449 u28 28),Z1614,Z1614⟩,Z2320,Z3443⟩,⟨⟨(R u7 Z714 7),Z5712,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,(R Z7739 u28 28),Z1792,Z1792⟩,(R u121 Z2535 121),Z3764⟩,⟨⟨Z956,Z6763,Z956,Z956⟩,(R u104 Z1961 104),Z2695,Z5005⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5159 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1374,(R Z7192 u28 28),Z1374,Z1374⟩,Z2232,Z3116⟩,⟨⟨(R u12 Z503 12),Z5519,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1656 u94 94),Z7487,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u62 Z2362 62),Z3506⟩,⟨⟨(R u71 Z751 71),Z5772,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z7768 u28 28),Z1822,Z1822⟩,Z2590,Z3859⟩,⟨⟨(R Z1070 u69 69),(R Z6808 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2016 71),(R (R u117 Z2770 117) u125 125),Z5040⟩⟩,⟨⟨⟨Z293,Z5225,Z293,Z293⟩,⟨(R u90 Z1433 90),(R Z7250 u28 28),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u12 Z2251 12),(R u126 Z3201 126)⟩,⟨⟨(R Z621 u5 5),(R (R Z5586 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1712,(R Z7588 u28 28),Z1712,Z1712⟩,Z2423,Z3615⟩,⟨⟨(R Z806 u76 76),(R (R Z5831 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1856 104),Z7838,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2640,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1121,(R Z6846 u28 28),Z1121,Z1121⟩,(R (R u104 Z2080 104) u120 120),(R u117 Z2863 117),(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5270,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R Z7353 u28 28),Z1553,Z1553⟩,Z2274,Z3352⟩,⟨⟨Z661,Z5665,Z661,Z661⟩,⟨Z1755,Z7683,Z1755,Z1755⟩,(R (R Z2480 u40 40) u64 64),Z3677⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6719,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1924,Z2662,Z4930⟩,⟨⟨(R u7 Z1149 7),Z6903,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2131,(R u121 Z2955 121),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5139 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6994 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2212,Z3071⟩,⟨⟨(R u65 Z424 65),(R (R Z5472 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,Z7457,Z1637,Z1637⟩,Z2339,Z3455⟩,⟨⟨(R u7 Z722 7),Z5726,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,(R Z7746 u28 28),Z1799,Z1799⟩,(R u121 (R u117 Z2544 117) 121),Z3780⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6783 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u104 Z1966 104),(R (R Z2714 u84 84) u120 120),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1384,Z7203,Z1384,Z1384⟩,Z2239,(R Z3120 u122 122)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5541 u63 63) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),Z7510,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2368 62),Z3524⟩,⟨⟨(R u12 Z771 12),(R (R Z5782 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1832,Z7774,Z1832,Z1832⟩,Z2602,Z3863⟩,⟨⟨Z1082,Z6816,Z1082,Z1082⟩,(R u71 Z2022 71),(R u62 (R u56 Z2786 56) 62),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5237,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1470,(R Z7256 u28 28),Z1470,Z1470⟩,(R u12 Z2255 12),(R u126 Z3302 126)⟩,⟨⟨Z635,Z5615,Z635,Z635⟩,⟨Z1729,(R Z7593 u28 28),Z1729,Z1729⟩,Z2432,Z3619⟩,⟨⟨Z811,(R (R Z5852 u63 63) u127 127),Z811,Z811⟩,(R u104 Z1862 104),Z2645,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R Z1127 u94 94),Z6854,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2086 57),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5283,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1581,Z7375,Z1581,Z1581⟩,Z2282,Z3372⟩,⟨⟨(R u74 Z679 74),Z5678,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1760,Z7701,Z1760,Z1760⟩,Z2487,Z3713⟩,⟨⟨Z897,Z6729,Z897,Z897⟩,Z1933,Z2666,Z4966⟩,⟨⟨(R u71 Z1165 71),Z6915,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2160 u10 10),(R u62 (R u57 Z2966 57) 62),(R (R Z5118 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5125 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),Z6955,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u74 Z2166 74),(R u57 Z3021 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5302 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1591,(R Z7434 u28 28),Z1591,Z1591⟩,(R Z2293 u76 76),Z3384⟩,⟨⟨Z693,Z5693,Z693,Z693⟩,⟨Z1765,Z7716,Z1765,Z1765⟩,(R u104 Z2495 104),Z3739⟩,⟨⟨(R u90 Z910 90),Z6753,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u104 Z1951 104),(R u56 Z2672 56),Z4981⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z7014,Z1341,Z1341⟩,Z2222,Z3103⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z5493 u63 63) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1649,Z7466,Z1649,Z1649⟩,(R Z2347 u125 125),Z3472⟩,⟨⟨(R u71 Z739 71),Z5754,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1814 u67 67),(R Z7753 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2560,Z3829⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z6790,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u7 Z1995 7),(R u117 Z2748 117),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1389 u89 89),Z7227,(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z2244,(R u62 Z3181 62)⟩,⟨⟨(R u12 Z553 12),(R (R Z5550 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1695 65),Z7531,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2386 126),Z3572⟩,⟨⟨Z788,(R (R Z5806 u63 63) u127 127),Z788,Z788⟩,⟨(R u104 Z1845 104),Z7799,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2611 u122 122),Z3875⟩,⟨⟨Z1103,Z6835,Z1103,Z1103⟩,(R u104 Z2067 104),(R u126 (R u117 Z2803 117) 126),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5258,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7268,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R u12 Z2260 12),Z3320⟩,⟨⟨(R Z649 u69 69),Z5633,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1744,Z7628,Z1744,Z1744⟩,(R Z2451 u127 127),Z3649⟩,⟨⟨(R u65 Z843 65),Z6307,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1894 u5 5) u53 53),Z2652,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),Z6867,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2117 121),(R u57 Z2940 57),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5129 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u20 20),Z6980,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u74 Z2177 74),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),Z5431,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1604 u127 127),(R Z7444 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2310,Z3390⟩,⟨⟨(R u7 Z707 7),(R (R Z5707 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u3 3),(R Z7735 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2503,Z3760⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6757,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z1955,(R u56 Z2683 56),Z5002⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1364 u28 28),Z7184,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2226,Z3107⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5509,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R Z1653 u94 94),Z7484,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u62 Z2356 62),Z3500⟩,⟨⟨(R u71 Z746 71),(R (R Z5760 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z7765 u28 28),Z1818,Z1818⟩,Z2584,Z3840⟩,⟨⟨(R u117 Z1058 117),Z6795,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u104 (R u71 Z2010 71) 104),(R (R u117 Z2766 117) u125 125),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z5221 u63 63) u127 127),Z289,Z289⟩,⟨(R u90 Z1421 90),Z7246,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2248,(R u62 Z3192 62)⟩,⟨⟨Z599,(R (R Z5571 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1703 65),Z7562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2393 126),Z3609⟩,⟨⟨Z800,Z5817,Z800,Z800⟩,⟨Z1852,Z7815,Z1852,Z1852⟩,Z2620,Z3879⟩,⟨⟨Z1114,(R Z6841 u28 28),Z1114,Z1114⟩,(R (R u104 Z2077 104) u120 120),(R u126 Z2816 126),(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5267 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1515 62),Z7288,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2270,Z3337⟩,⟨⟨Z654,(R (R Z5652 u63 63) u127 127),Z654,Z654⟩,⟨Z1751,(R Z7643 u28 28),Z1751,Z1751⟩,Z2461,Z3663⟩,⟨⟨(R u65 Z856 65),Z6335,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u117 Z1905 117),Z2659,Z4926⟩,⟨⟨(R u7 Z1145 7),Z6880,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2125 121),(R u57 Z2946 57),(R (R Z5106 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5136 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6990,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2194,(R u121 Z3059 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5456,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7450 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2332,Z3445⟩,⟨⟨(R u7 Z716 7),(R (R Z5716 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1793,(R Z7740 u28 28),Z1793,Z1793⟩,(R u121 (R u117 Z2538 117) 121),Z3775⟩,⟨⟨Z958,(R Z6769 u28 28),Z958,Z958⟩,(R u104 Z1962 104),Z2700,Z5006⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5160 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1375,Z7193,Z1375,Z1375⟩,Z2236,Z3117⟩,⟨⟨Z535,(R (R Z5520 u63 63) u127 127),Z535,Z535⟩,⟨(R Z1658 u94 94),(R Z7491 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u62 Z2364 62),Z3517⟩,⟨⟨Z754,(R (R Z5773 u63 63) u127 127),Z754,Z754⟩,⟨Z1826,Z7769,Z1826,Z1826⟩,Z2596,Z3860⟩,⟨⟨Z1076,Z6810,Z1076,Z1076⟩,(R u71 Z2018 71),(R (R u117 Z2771 117) u125 125),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5233,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7253 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u12 Z2252 12),(R u126 Z3202 126)⟩,⟨⟨Z628,(R (R Z5597 u63 63) u127 127),Z628,Z628⟩,⟨Z1723,(R Z7589 u28 28),Z1723,Z1723⟩,Z2428,Z3616⟩,⟨⟨(R Z807 u76 76),(R (R Z5837 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1857 104),Z7849,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2642,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R Z1123 u94 94),Z6848,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R u104 Z2081 104) u120 120),(R u117 Z2864 117),(R (R Z5090 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5271,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,(R Z7358 u28 28),Z1554,Z1554⟩,Z2276,Z3353⟩,⟨⟨(R Z675 u10 10),Z5670,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1757,(R Z7688 u28 28),Z1757,Z1757⟩,(R u104 Z2482 104),Z3708⟩,⟨⟨(R Z887 u20 20),Z6720,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1929,Z2663,Z4935⟩,⟨⟨(R u71 Z1158 71),Z6905,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2136,(R u121 Z2956 121),(R (R Z5115 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5140 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6995 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2213,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z428 65),Z5474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1638,Z7458,Z1638,Z1638⟩,(R Z2342 u125 125),Z3456⟩,⟨⟨(R u7 Z723 7),(R (R Z5731 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1802,(R Z7747 u28 28),Z1802,Z1802⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6784,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1975,(R (R Z2715 u84 84) u120 120),Z5013⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5176 u20 20) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1385,Z7204,Z1385,Z1385⟩,Z2240,(R Z3121 u122 122)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5543,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1672 1),Z7513,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2377 126),Z3528⟩,⟨⟨Z774,(R (R Z5788 u63 63) u127 127),Z774,Z774⟩,⟨Z1833,Z7778,Z1833,Z1833⟩,Z2605,Z3864⟩,⟨⟨Z1084,Z6818,Z1084,Z1084⟩,(R u71 Z2023 71),(R u62 (R u56 Z2787 56) 62),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5245,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1472,Z7261,Z1472,Z1472⟩,Z2256,(R u126 Z3303 126)⟩,⟨⟨Z641,(R (R Z5616 u63 63) u127 127),Z641,Z641⟩,⟨Z1739,(R Z7594 u28 28),Z1739,Z1739⟩,Z2434,Z3620⟩,⟨⟨(R u1 Z814 1),Z5855,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u104 Z1863 104),Z2646,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R Z1128 u94 94),Z6856,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2089 57),(R (R u56 Z2900 56) u64 64),(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5284 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1582,Z7407,Z1582,Z1582⟩,Z2285,Z3373⟩,⟨⟨(R u74 Z683 74),(R (R Z5679 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1761,Z7705,Z1761,Z1761⟩,(R u104 Z2488 104),Z3715⟩,⟨⟨(R u90 Z899 90),Z6748,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1942,(R u56 Z2667 56),Z4968⟩,⟨⟨(R u71 Z1167 71),(R Z6936 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2161 u10 10),(R u62 (R u57 Z2970 57) 62),(R (R Z5119 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22861 ok22861)
