import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s43971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 8781695107665167712298) (lf 155653)) (node (lf 97318121808009) (lf 8043645193033766928412) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328513094859710530) (lf 7527136373262611120182) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 8121032807) (lf 1103478675661520916) (lf 8121032807) (lf 8121032807))) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 112161460944936) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1130512369261789222) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10404369013426501156891) (lf 117659824472116) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 135802505322663) (lf 8265006130714777223212) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 119860995244116) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056411) (lf 6272568599774962565128) (lf 2056411) (lf 2056411))) (node (node (lf 3422904355) (lf 136354072559706) (lf 3422904355) (lf 3422904355)) (node (lf 4362592317) (lf 9150422829054728552500) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457250336) (lf 8855446079352376918102) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 7305604288900155785236) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 8191327250706466537534) (lf 1409359877)) (node (lf 11611234467) (lf 8486457122796149047324) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1130494776001740822) (lf 1925227) (lf 1925227))) (node (node (lf 3422773267) (lf 94568469331996) (lf 3422773267) (lf 3422773267)) (node (lf 16174817457) (lf 8855401018067335692328) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 9150639005135377612858) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 1130511270421233712) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 131953610063926) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705065) (lf 8043699245025388494892) (lf 8120705065) (lf 8120705065)) (node (lf 1558297154224209946) (lf 128657893703776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 8560054936911655288840) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063587) (lf 7822176177757792567324) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 128654940913716) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 9150666044325327929434) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 8781442895090918227990) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 8781695136252470034526) (lf 13221666949)) (node (lf 26941055082509) (lf 7822194198753371848744) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 9150548930943806783542) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 1130507970409906202) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 8043591158634331406380) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 7896161332227578953792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1728691) (lf 1130514570298343492) (lf 1728691) (lf 1728691))) (node (node (lf 990879889489084556) (lf 128655746220096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 9150548943038434689100) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529))) (node (node (lf 1324114369164148775) (lf 9150359765465805717532) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 15235375299) (lf 8855392017465150701620) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1130511267736879112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 7969849211738563002400) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143932933) (lf 3441009) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 100066832859176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 7822284280641524072506) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 1130517866417356832) (lf 16175194347) (lf 16175194347))) (node (node (lf 1252047979033116695) (lf 1409068) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 134152566751396) (lf 7084387488397454164012) (lf 134152566751396) (lf 134152566751396)) (node (lf 118211661586583) (lf 9150566950839874437184) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 1103503968992739416) (lf 16712130743) (lf 16712130743))) (node (node (lf 10625612834976808796176) (lf 136353133035596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4094009373) (lf 7527091336166825705524) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 8634058127770183745620) (lf 6376087583) (lf 6376087583)) (node (lf 3195157) (lf 7010456379322219577356) (lf 3195157) (lf 3195157))) (node (node (lf 2751782921) (lf 7822239228152575868956) (lf 2751782921) (lf 2751782921)) (node (lf 1468220762757849154) (lf 9150593965840568942644) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 131407277777063) (lf 1130500272888872972) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 8560054953404329705510) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 8560289146082511536176) (lf 548883)) (node (lf 792726454291169416) (lf 9150449837458353291292) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206375243971) (lf 8265006136212335362102) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121098345) (lf 1103490770289606676) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 62125695639569) (lf 123156577386536) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933395) (lf 9150548933142830039098) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 1130531060959739942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073885339) (lf 128654940913716) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986125593821334) (lf 9150449846254446313516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866687700) (lf 131955623329876) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413))) (node (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 7896071253637961613364) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 8855491115348650704982) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7969930296323065118788) (lf 2483134469)) (node (lf 129205167038635) (lf 8634058096983858167836) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 8633995060882726027318) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098570) (lf 1130512368188047382) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607913) (lf 9150566937645734903848) (lf 132504104607913) (lf 132504104607913)) (node (lf 1531272257522516036) (lf 119859653066816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007267) (lf 1130525564072607792) (lf 2007267) (lf 2007267))) (node (node (lf 10478020867438799962132) (lf 116560715481146) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638710399019) (lf 9150503889449974857772) (lf 34638710399019) (lf 34638710399019)) (node (lf 121510733373595) (lf 131956831289446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 8781442887394336833544) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 6641602571436743295004) (lf 99517145063557) (lf 99517145063557)) (node (lf 5570617411) (lf 7896125296833490157620) (lf 5570617411) (lf 5570617411)) (node (lf 15772442819) (lf 9150666050922397696102) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 8560262110191096102934) (lf 3178801) (lf 3178801)))) (node (node (node (lf 145136608681988) (lf 3391851) (lf 145136608681988) (lf 145136608681988)) (node (lf 11068316684945203691532) (lf 8633850937998068514856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707800064226900869260) (lf 8855419040162426601526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1130517866014703642) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 8855247897879028072492) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 8634031095177303195712) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 1130514570432561222) (lf 2007221) (lf 2007221))) (node (node (lf 2214846487) (lf 1736788) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998013082) (lf 8486511174787770613804) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 9150593979034708475980) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 6272559594774731063308) (lf 3326217) (lf 3326217))) (node (node (lf 15503532199) (lf 7527082315773431414812) (lf 15503532199) (lf 15503532199)) (node (lf 5704818693) (lf 8486466143189543338036) (lf 5704818693) (lf 5704818693)) (node (lf 61029808365639) (lf 1130522262853320712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244351) (lf 8191327234213792120864) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564849) (lf 7084387486198430908456) (lf 1564849) (lf 1564849)) (node (lf 62128917192781) (lf 8633941019886220738618) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 14362534034) (lf 119858310889516) (lf 14362534034) (lf 14362534034)) (node (lf 1499191) (lf 7896044227642150830124) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 9150620994035402981440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117028512710705334) (lf 1130534363923857512) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 123708011454621) (lf 128657088397396) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592315) (lf 8264961099116549947444) (lf 4362592315) (lf 4362592315)) (node (lf 123160269373654) (lf 9150593983432754987092) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227927) (lf 8191102043237306908684) (lf 3227927) (lf 3227927))) (node (node (lf 26940786647049) (lf 7527109337371195686940) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504854511682) (lf 8855491096656953032756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 127008828350631) (lf 1130517865075179532) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 8560081975002093977638) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7969876249829001691198) (lf 1335429)) (node (lf 1044931881915941000) (lf 123155772080156) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 119860459299010) (lf 112162400469046) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905372803303) (lf 1103500665894404116) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914660876304) (lf 136350717116456) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430150867) (lf 8855419042361449857082) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919390896) (lf 1130511270018580522) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 119859250954395) (lf 1490998) (lf 119859250954395) (lf 119859250954395)) (node (lf 3691421737) (lf 119858310889516) (lf 3691421737) (lf 3691421737)) (node (lf 136354476007636) (lf 131955757547606) (lf 136354476007636) (lf 136354476007636)) (node (lf 7986864223) (lf 8560027915313891016712) (lf 7986864223) (lf 7986864223))) (node (node (lf 15235113123) (lf 131957099724906) (lf 15235113123) (lf 15235113123)) (node (lf 11806208975238779502624) (lf 8855301945472603127860) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709622460577) (lf 8634085152666482901082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 8191102047635353419796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 8191327255104513048646) (lf 9463472261)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 8265096208204882935862) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245323) (lf 1130525562327777302) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 8855491090059883266088) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 136352327729216) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 1130512370872401982) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 136351925076026) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115739) (lf 8486457131592242069548) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 136355548954736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 7674728314962298044424) (lf 3318163) (lf 3318163))) (node (node (lf 774711505958748292) (lf 94568469331996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13356277955) (lf 8633995059783214399540) (lf 13356277955) (lf 13356277955)) (node (lf 6644342821) (lf 1130485978969063432) (lf 6644342821) (lf 6644342821)) (node (lf 3309873) (lf 8191102050933888303130) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11275411588) (lf 3539307) (lf 11275411588) (lf 11275411588)) (node (lf 95119232770189) (lf 7084360464600666636328) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 9150593966940080570422) (lf 5436465227) (lf 5436465227)) (node (lf 7584211051) (lf 1130493677161185312) (lf 7584211051) (lf 7584211051))) (node (node (lf 954862087519248530) (lf 126455112319016) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557187621) (lf 100067101294636) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1130531063107223622) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 1884262) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 8634112148975479734316) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 9150639015030982262860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 8486313007608072929308) (lf 1384489) (lf 1384489)) (node (lf 116561924366530) (lf 8265123228703135580212) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 1103463281961631756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 7231916400593078714404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112711552966797) (lf 3506547) (lf 112711552966797) (lf 112711552966797)) (node (lf 1958059) (lf 8486340035802906968104) (lf 1958059) (lf 1958059)) (node (lf 101553901350691461298487312) (lf 116560715481146) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 1130512369127571492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 8633913990591875072044) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 116561923440716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264484952) (lf 6272523563778688778248) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15033958561) (lf 123159664394326) (lf 15033958561) (lf 15033958561)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 14967062742) (lf 9150666041026793046100) (lf 14967062742) (lf 14967062742)) (node (lf 3244315) (lf 7969786150348663422988) (lf 3244315) (lf 3244315))) (node (node (lf 57727649128457) (lf 8264979100320919928860) (lf 57727649128457) (lf 57727649128457)) (node (lf 126458200121538) (lf 102266795671606) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266394310) (lf 1130485979774369812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 8560199068592405823526) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597603) (lf 3473755) (lf 8781560010671462629438) (lf 1597603)) (node (lf 1342104577746755618) (lf 8486421093999130017820) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 128657491845314) (lf 123157516910646) (lf 128657491845314) (lf 128657491845314)) (node (lf 136355549880550) (lf 1130534358286712852) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8634031081983163662376) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 8634112156672061128762) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 119858981978166) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623145) (lf 131952938975276) (lf 8120623145) (lf 8120623145)) (node (lf 52232909840411) (lf 128657491050586) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 7969741112153366380552) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3557105701) (lf 6641584557038233780252) (lf 3557105701) (lf 3557105701)) (node (lf 12953567392) (lf 117659824472116) (lf 12953567392) (lf 12953567392)) (node (lf 1013430876934635680) (lf 8855473103149164445786) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244331) (lf 8191102048734865047574) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 8781695128555888640080) (lf 10000375941)) (node (lf 33538124898341) (lf 6641602578033813061672) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849485) (lf 8265105215404137693238) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023324234498218) (lf 1130493676758532122) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 98967589650476) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 8265060184905422045248) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 1130525565012131902) (lf 2056403) (lf 2056403))) (node (node (lf 88521223348365) (lf 117660629778496) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455804051482) (lf 8043744281021662281772) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956382669815962) (lf 8043744298613848326220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 8560262102494514708488) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 8043735278220454035508) (lf 13624729795) (lf 13624729795)) (node (lf 195719646969892) (lf 1130494775062216712) (lf 195719646969892) (lf 195719646969892)) (node (lf 3522869) (lf 8781650062872800903194) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1376393) (lf 3309935) (lf 1376393) (lf 1376393)) (node (lf 130303739076749) (lf 8043591156435308150824) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 9150639002936354357302) (lf 5302214727) (lf 5302214727)) (node (lf 7449960551) (lf 1130507970812559392) (lf 7449960551) (lf 7449960551))) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 4094074901) (lf 8264961094718503436332) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 8265123235300205346880) (lf 135804250415303) (lf 135804250415303)) (node (lf 974903) (lf 1130531063375659082) (lf 974903) (lf 974903))) (node (node (lf 6375858207) (lf 117661435084876) (lf 6375858207) (lf 6375858207)) (node (lf 4362575917) (lf 9150638997438796218412) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 8855401042256591503444) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 8191020978444014092300) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 6863008536317934354460) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284410613892) (lf 9150566944242804670516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643271) (lf 1130491476795719692) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 8560226089090658467876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112161730035853) (lf 3424633) (lf 112161730035853) (lf 112161730035853)) (node (lf 1071961176731369638) (lf 7822284270745919422504) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131956429430988) (lf 126456320278586) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792259289136) (lf 1130496976098770982) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 50031738724379) (lf 105565196386356) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730988573316399126) (lf 7527136367765052981292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 126457528238156) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 7674476113383164837896) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (node (lf 12953575607) (lf 8043618184630142189620) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 8855419057754612645974) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 8560289126291302236172) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402149) (lf 9150422815860589019164) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 8633913996089433210934) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 1103472078591655956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 8781695105466144456742) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 7969849220534656024624) (lf 286725)) (node (lf 128104984289445) (lf 8486367050803601473564) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328519692063703115) (lf 7822284278442500816950) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7047274537) (lf 1130500273425743892) (lf 7047274537) (lf 7047274537))) (node (node (lf 148439304486928) (lf 3219847) (lf 148439304486928) (lf 148439304486928)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8265096210403906191418) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 1130514568285077542) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404369013426501148690) (lf 119858847760436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 855784546461073558) (lf 8486367059599694495788) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930391) (lf 123159530176596) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056379) (lf 6493929528659879837704) (lf 2056379) (lf 2056379))) (node (node (lf 6644129827) (lf 126458870415456) (lf 6644129827) (lf 6644129827)) (node (lf 35738356260913) (lf 105565196386356) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401054597152) (lf 9150593984532266614870) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293473) (lf 7969687075554907602964) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 8781623061066245931070) (lf 2483101701)) (node (lf 12550774955) (lf 8634031075386093895708) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 7896125297933001785398) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 1130496975025029142) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5570256915) (lf 98966515908636) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766697) (lf 8486484150990983086120) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043744303020015894674) (lf 9150666026733141884986) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1666396739890462770) (lf 1130512369932877872) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405158271735988264) (lf 8265060173910305767468) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1558295504352788506) (lf 131956428636256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 7453277314084833198088) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499043) (lf 8264898035527627112476) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033730115) (lf 131953475846196) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 9150639026026098540640) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 7969849206241004863510) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 8043555127638289121320) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 8265123229802647207990) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 1130511268944838682) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 8043735284817523802176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056518695862450) (lf 1130517868833275972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990878240020267148) (lf 131954281152576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015911211163) (lf 8486484153190006341676) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 8486484170782192386124) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 5903624713299868942348) (lf 3227913) (lf 3227913))) (node (node (lf 1324114369164140578) (lf 6862999529118679597084) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8338874188302428700867) (lf 9150539922645040398388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1130512367248523272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 8191210140623480274976) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8043600163634562908200) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 8043645209526441345082) (lf 7449862223) (lf 7449862223)) (node (lf 16175194343) (lf 1103500666699710496) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777044239291965458) (lf 112161729380396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 134152566751380) (lf 102266124582956) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976533143) (lf 8634085138372831739968) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 1130531064315183192) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756950164884652048) (lf 117661971955796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 7822239241346715402292) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 8855419056655101018196) (lf 6376054863) (lf 6376054863)) (node (lf 3227925) (lf 7010483400919983849484) (lf 3227925) (lf 3227925))) (node (node (lf 7046766631) (lf 8633895967397272535068) (lf 7046766631) (lf 7046766631)) (node (lf 1468229558850871362) (lf 8634112153373526245428) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 135805324288199) (lf 1130507969470382092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 7453277330577507614758) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 8781650074967428808752) (lf 548899)) (node (lf 1044931881915957412) (lf 116558702215196) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129207314784459) (lf 8633941017687197483062) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161833) (lf 1130514567077117972) (lf 7584161833) (lf 7584161833))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 126455112319016) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107619411) (lf 8265123232001670463546) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 1130534359494672422) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868947) (lf 131953475846196) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220062870) (lf 112161729380396) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454570708) (lf 136353669906516) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007277) (lf 6272631650169745866760) (lf 2007277) (lf 2007277))) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 8043645206227906461748) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961617) (lf 9150639020528540401750) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 7305649324896429572116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 8191327254005001420868) (lf 4630618117)) (node (lf 15772115115) (lf 9150566931048665137180) (lf 15772115115) (lf 15772115115)) (node (lf 1495239061920055308) (lf 9150503894947532996662) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098538) (lf 1130514567211335702) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863656) (lf 8855446054063609479208) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1531272257522515988) (lf 126456722931776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007251) (lf 1130531061630828592) (lf 2007251) (lf 2007251))) (node (node (lf 10478020867438799962124) (lf 117660227125306) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638710399003) (lf 7896161321232462676012) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 136354877866086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 7969849198544423469064) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 6644359235) (lf 8043699249423435006004) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 9150666053121420951658) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 8781650060673777647638) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188972292932182020) (lf 3441003) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11068316686594672459788) (lf 8855211866882985787432) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854109071898132620) (lf 9150566945342316298294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 1130525562596212762) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136283269) (lf 117659019165736) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 9150395803058917769260) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 8855392024062220468288) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1130517868967493702) (lf 2023543) (lf 2023543))) (node (node (lf 4228128799) (lf 1753174) (lf 4228128799) (lf 4228128799)) (node (lf 1126002723126591642) (lf 8634085127377715462188) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832803997) (lf 8634112166567665778764) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 7822230220953321111580) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868503918561476612) (lf 8634040095779488186420) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808365607) (lf 1130525561388253192) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 8560289137286418513952) (lf 3277119) (lf 3277119)))) (node (node (node (lf 95118293049477) (lf 3391859) (lf 95118293049477) (lf 95118293049477)) (node (lf 1958065) (lf 102265856147496) (lf 1958065) (lf 1958065)) (node (lf 62128917192721) (lf 8855301948771138011194) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 1130496975964553252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117659959222418) (lf 123156845821996) (lf 117659959222418) (lf 117659959222418)) (node (lf 3691405335) (lf 8043618180232095678508) (lf 3691405335) (lf 3691405335)) (node (lf 8191327264458147414166) (lf 8855491103254022799424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 5460866824533992112136) (lf 2039929) (lf 2039929))) (node (node (lf 12886220956) (lf 131955623329876) (lf 12886220956) (lf 12886220956)) (node (lf 4362592311) (lf 8633895980591412068404) (lf 4362592311) (lf 4362592311)) (node (lf 123160269373654) (lf 8634112170965712289876) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277079) (lf 8560036924712169029644) (lf 3277079) (lf 3277079))) (node (node (lf 2751766537) (lf 7822257242551085383708) (lf 2751766537) (lf 2751766537)) (node (lf 127008023044291) (lf 9150639001836842729524) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 1103500665357533196) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342667) (lf 8781442903887011250214) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 8781532989073698357310) (lf 1597573)) (node (lf 1400875) (lf 128653330300956) (lf 1400875) (lf 1400875)) (node (lf 128656552321218) (lf 116560447045686) (lf 128656552321218) (lf 128656552321218)) (node (lf 132506789404841) (lf 1103503964429336596) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333661712) (lf 8043699242826365239336) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698586323) (lf 9150566947541339553850) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367650955440) (lf 1130512369530224682) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 981886983818403986) (lf 112162400469046) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120623157) (lf 123156845821996) (lf 8120623157) (lf 8120623157)) (node (lf 1794139) (lf 136353804124246) (lf 1794139) (lf 1794139)) (node (lf 7986864191) (lf 6272640657369000624136) (lf 7986864191) (lf 7986864191))) (node (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 9150449850652492824628) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764496) (lf 8855446081551400173658) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326247) (lf 8781505944386189901844) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 8560262136579375169606) (lf 10000343173)) (node (lf 26941055131685) (lf 8634112140179386712092) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 8634031089679745056822) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900137643) (lf 1130531059885998102) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 6715425585324827770924) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 7822338327135587500096) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 1572928) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 8634031084182186917932) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 8486457149184428113996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 7674755336560062316552) (lf 3350935) (lf 3350935))) (node (node (lf 810740302977712260) (lf 7527046286976412385308) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13624713411) (lf 8855355988668131672116) (lf 13624713411) (lf 13624713411)) (node (lf 7046996005) (lf 1130488177992351752) (lf 7046996005) (lf 7046996005)) (node (lf 3326257) (lf 8191327230915257237530) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122436) (lf 3162479) (lf 1122436) (lf 1122436)) (node (lf 130303739125925) (lf 98967321215016) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 8634112154473037873206) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 1130494776672829472) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954862087049461892) (lf 128654135607336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187605) (lf 7527091331768779194412) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748119) (lf 8486466149786613104704) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 1917034) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 8855473077860397006892) (lf 4094124077) (lf 4094124077)) (node (lf 6510338139) (lf 9150666036628746534988) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 7453151215494289850380) (lf 3326221) (lf 3326221))) (node (node (lf 26940786663461) (lf 8633886960198017777692) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284410613892) (lf 8486484157588052852788) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 1130484879725854732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7969786163542802956324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 94568470126724) (lf 3252619) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564839) (lf 8633913988392851816488) (lf 1564839) (lf 1564839)) (node (lf 12396716473473078771728) (lf 117660227125306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662138960) (lf 1130514568150859812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 32437673631771) (lf 136350985551916) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307680295) (lf 8855274919476792344620) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 117661435084876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 6493884492663606050824) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 123158188531868) (lf 126458199326806) (lf 123158188531868) (lf 123158188531868)) (node (lf 11732417495893935570974) (lf 102266661453876) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 8781505939988143390732) (lf 3277083) (lf 3277083))) (node (node (lf 7046766601) (lf 8486340029205837201436) (lf 7046766601) (lf 7046766601)) (node (lf 15436792007) (lf 7527109351664846848054) (lf 15436792007) (lf 15436792007)) (node (lf 9076870068535266394278) (lf 1130488178797658132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8191327237512327004198) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 106663500726404) (lf 3490139) (lf 7969930293024530235454) (lf 106663500726404)) (node (lf 1342130966025822242) (lf 8633995046589074866204) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1679437) (lf 128655075131446) (lf 1679437) (lf 1679437)) (node (lf 131957033582760) (lf 1130488178931875862) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 8043744278822639026216) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 8855473085556978401338) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1130531061228175402) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362510377) (lf 136350985551916) (lf 4362510377) (lf 4362510377)) (node (lf 50033349713947) (lf 131956025983066) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014640652350) (lf 8560036922513145774088) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3557138469) (lf 6862945485923151052828) (lf 3557138469) (lf 3557138469)) (node (lf 106115624206496) (lf 119858847760436) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859683) (lf 9150621008329054142554) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 6494019608349008805910) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3408231) (lf 8560289168072744091736) (lf 11074117765)) (node (lf 24741897609229) (lf 6715389554328785485864) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 8486466144289054965814) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224435015574619766954) (lf 1130494776270176282) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801187861) (lf 94569274638376) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 7527082324569524437036) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406084) (lf 8633995066380284166208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682645) (lf 119859653066816) (lf 121506840682645) (lf 121506840682645)) (node (lf 11584834534455803985946) (lf 8265105209906579554348) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305051) (lf 8265105227498765598796) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 8560289124092278980616) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 8486276978811053899804) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161600707) (lf 8265096207105371308084) (lf 14161600707) (lf 14161600707)) (node (lf 195720049623076) (lf 1130496974085505032) (lf 195720049623076) (lf 195720049623076)) (node (lf 3408183) (lf 8781695098869074690074) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11275411588) (lf 3342703) (lf 11275411588) (lf 11275411588)) (node (lf 792728653582860428) (lf 8264952085320225423400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 9150666024534118629430) (lf 6375989323) (lf 6375989323)) (node (lf 7449960527) (lf 1103489671583268896) (lf 7449960527) (lf 7449960527))) (node (node (lf 1252030385236402194) (lf 100067101294636) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3557072917) (lf 8633895976193365557292) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 8486484164185122619456) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575))) (node (node (lf 1318945) (lf 119860458373196) (lf 1318945) (lf 1318945)) (node (lf 4362575901) (lf 9150666019036560490540) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 9150548947436481200212) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 8559955859918876213260) (lf 3260687) (lf 3260687))) (node (node (lf 3288670247) (lf 7084369465202851627036) (lf 3288670247) (lf 3288670247)) (node (lf 116561924366468) (lf 8486511179185817124916) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608643239) (lf 1130493675819008012) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 8560289139485441769508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 7896071247040891846696) (lf 1450033) (lf 1450033)) (node (lf 15034097868) (lf 128655343566906) (lf 15034097868) (lf 15034097868)) (node (lf 132507192107241) (lf 1130500274633703462) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738740763) (lf 1474612) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 7822284272944942678060) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 128656551526476) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 8559919828922833928200) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2886000675) (lf 123159932829786) (lf 2886000675) (lf 2886000675)) (node (lf 12819325111) (lf 8264979113515059462196) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 9150566962934502342742) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522845) (lf 8781695091172493295628) (lf 3522845) (lf 3522845))) (node (node (lf 97318121824393) (lf 105563585773596) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979639883) (lf 8855274924974350483510) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870067985174806694) (lf 1103473178103300116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 7969786166841337839658) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 8781505959779352690736) (lf 548869)) (node (lf 128104447385737) (lf 8633941003393546321948) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328519692063694914) (lf 7896071254737473241142) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642343) (lf 1103486372243030036) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 117659019165736) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 8634031091878768312378) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856721) (lf 1130517866820010022) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161190) (lf 8633941012189639344172) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930389) (lf 126458065109076) (lf 136904298930389) (lf 136904298930389)) (node (lf 3113020) (lf 7453160220494521352200) (lf 3113020) (lf 3113020))) (node (node (lf 11208532131) (lf 128657893703776) (lf 11208532131) (lf 11208532131)) (node (lf 35738356260897) (lf 7527136372163099492404) (lf 35738356260897) (lf 35738356260897)) (node (lf 123710025179345) (lf 8634112172065223917654) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 8191048004439824875540) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 8781650082664010203198) (lf 4630585349)) (node (lf 102815948431523) (lf 9150539909450900865052) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 8043699250522946633782) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 1130500273559961622) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 8634058103580927934504) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 112163071557696) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 1130514568956166192) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477261) (lf 105565599039546) (lf 33537319477261) (lf 33537319477261)) (node (lf 1405189058732671016) (lf 8486421102795223040044) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 12765570287405265141786) (lf 136354475212896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 7969786148149640167432) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 8633832917002489233436) (lf 99517413531813) (lf 99517413531813)) (node (lf 5570601027) (lf 136351522422836) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 8855491124144743727206) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 8191210135125922136086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508964) (lf 8264916056523206393896) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8707854109071898132676) (lf 8486484158687564480566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1130512368456482842) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626117) (lf 1376296) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 8486313016404165951532) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 8265096213702441074752) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 1130525565414785092) (lf 2040053) (lf 2040053))) (node (node (lf 990879889489035404) (lf 136352327729216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998078634) (lf 8634058105779951190060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 9150566957436944203852) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 100616656707747) (lf 7084360458003596869660) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613893) (lf 8043744285419708792884) (lf 1613893) (lf 1613893)) (node (lf 65427989127207) (lf 1130514566271811592) (lf 65427989127207) (lf 65427989127207)) (node (lf 3506491) (lf 8560145022098342395936) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9887652997286160605188) (lf 3482023) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1450155) (lf 8264961092519480180776) (lf 1450155) (lf 1450155)) (node (lf 1712209) (lf 8265006138411358617658) (lf 1712209) (lf 1712209)) (node (lf 16040943847) (lf 1130525562998865952) (lf 16040943847) (lf 16040943847))) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 7527109346167288709164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 9150593972437638709312) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 1130531064717836382) (lf 16577781943) (lf 16577781943))) (node (node (lf 87046201075363972919820304) (lf 119860995244116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 7896026217641687826484) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 9150566961834990714964) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 7969732107153134878732) (lf 3162391) (lf 3162391))) (node (node (lf 57727112241161) (lf 7084387479601361141788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468229559387742274) (lf 8855473082258443518004) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 128108608413863) (lf 1130512367516958732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 7969786164642314584102) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1161964990027153412) (lf 3359063) (lf 8781695110963702595632) (lf 1161964990027153412)) (node (lf 1044928033423917192) (lf 117658213859356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129207314768067) (lf 8855301946572114755638) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121032745) (lf 1103496267847827476) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132547092496) (lf 128654135607336) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5839151123) (lf 8486484160886587736122) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587536) (lf 1130500274902138922) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102265051635858) (lf 136351522422836) (lf 102265051635858) (lf 102265051635858)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 123159664394326) (lf 136354006221012) (lf 136354006221012)) (node (lf 1941725) (lf 6493992579054663139336) (lf 1941725) (lf 1941725))) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (node (lf 4362575921) (lf 8265006135112823734324) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961569) (lf 9150666042126304673878) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 7674584206371291693076) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 8560262135479863541828) (lf 2483200005)) (node (lf 129205167022243) (lf 8486511165991677591580) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 7896161326730020814902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 1130517865746268182) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9150593959243499175976) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 128655746220096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 10478020865789331144716) (lf 128655343566906) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064487963) (lf 8043735273822407524396) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245001371) (lf 131957099724906) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 8781505937789120135176) (lf 3285391) (lf 3285391))) (node (node (lf 6641602578041397330052) (lf 6862963500321660567580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5570650179) (lf 8265060178308352278580) (lf 5570650179) (lf 5570650179)) (node (lf 1053968771877191842) (lf 1130480481410842632) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244337) (lf 8781695096670051434518) (lf 3244337) (lf 3244337)))) (node (node (node (lf 145138219294724) (lf 3457387) (lf 145138219294724) (lf 145138219294724)) (node (lf 97318390292645) (lf 9150359772062875484200) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 8634085132875273601078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130531060154433562) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 119858042454056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 6863008545114027376684) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 9150539929242110165056) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 1103500669249847366) (lf 991351) (lf 991351))) (node (node (lf 6375612447) (lf 1785946) (lf 6375612447) (lf 6375612447)) (node (lf 9224227823600260169882) (lf 8855446056262632734764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 8855473095452583051340) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149))) (node (node (lf 15503646887) (lf 8043591149838238384156) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289283) (lf 8855401024664405458996) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 1130531058946473992) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309887) (lf 6494001601647080685604) (lf 3309887) (lf 3309887)))) (node (node (node (lf 112710479093893) (lf 3424627) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400999) (lf 7896044225443127574568) (lf 1400999) (lf 1400999)) (node (lf 12396644407632502292496) (lf 9150449853951027707962) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913457) (lf 1130500274499485732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14362787991) (lf 126455380754476) (lf 14362787991) (lf 14362787991)) (node (lf 4228309031) (lf 8264979109117012951084) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571222) (lf 9150639008433912496192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147481) (lf 5534653800828964536328) (lf 8121147481) (lf 8121147481))) (node (node (lf 15033704604) (lf 136353669906516) (lf 15033704604) (lf 15033704604)) (node (lf 4362592287) (lf 8855256909476329340980) (lf 4362592287) (lf 4362592287)) (node (lf 15034212570) (lf 9150621005030519259220) (lf 15034212570) (lf 15034212570)) (node (lf 3293463) (lf 7969759128750899150860) (lf 3293463) (lf 3293463))) (node (node (lf 3288670217) (lf 7896044218846057807900) (lf 3288670217) (lf 3288670217)) (node (lf 14362927298) (lf 9150666023434607001652) (lf 14362927298) (lf 14362927298)) (node (lf 131407143297191) (lf 1130525561656688652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 7969849215037097885734) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 7969885257028256448574) (lf 1335443)) (node (lf 58827831877675) (lf 131951865233436) (lf 58827831877675) (lf 58827831877675)) (node (lf 128657491853515) (lf 117659958689846) (lf 128657491853515) (lf 128657491853515)) (node (lf 136904835915945) (lf 1130525562193559572) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333628944) (lf 7896161319033439420456) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14295916739) (lf 8634085135074296856634) (lf 14295916739) (lf 14295916739)) (node (lf 1085497268139327664) (lf 1130514568553513002) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 119859250946194) (lf 116560447045686) (lf 119859250946194) (lf 119859250946194)) (node (lf 4362526761) (lf 126455380754476) (lf 4362526761) (lf 4362526761)) (node (lf 52232909905995) (lf 123159932829786) (lf 52232909905995) (lf 52232909905995)) (node (lf 7986733119) (lf 6494001586253917896712) (lf 7986733119) (lf 7986733119))) (node (node (lf 3557072931) (lf 136355548954736) (lf 3557072931) (lf 3557072931)) (node (lf 106115624206496) (lf 112162266251316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764448) (lf 9150593986731289870426) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 8781695095570539806740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 8781695123058330501190) (lf 11074084997)) (node (lf 33538393350187) (lf 8855473069064303984668) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871749) (lf 9150539923744552026166) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962059) (lf 1130534358420930582) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 6862999537914772619308) (lf 3557187603) (lf 3557187603)) (node (lf 121510599237781) (lf 7896125303430559924288) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023603) (lf 1130517868430622782) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 112163071557696) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 8855392013067104190508) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 8634031101774372962380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 8560199052099731406856) (lf 3416479) (lf 3416479))) (node (node (lf 810742502000967812) (lf 7822194192156302082076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 195720049868868) (lf 1130491476527284232) (lf 195720049868868) (lf 195720049868868)) (node (lf 3391797) (lf 8560262112390119358490) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11275411588) (lf 3244399) (lf 11275411588) (lf 11275411588)) (node (lf 97318390243469) (lf 7527082322370501181480) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8855473083357955145782) (lf 6376005711) (lf 6376005711)) (node (lf 7584211047) (lf 1130496975696117792) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230220957683957892) (lf 131952670539816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661834773) (lf 7822239236948668891180) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881991) (lf 8634040102376557953088) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 1130517869235929162) (lf 974951) (lf 974951))) (node (node (lf 4228112407) (lf 1966192) (lf 4228112407) (lf 4228112407)) (node (lf 4094124061) (lf 9150620983040286703660) (lf 4094124061) (lf 4094124061)) (node (lf 6510338135) (lf 8043744303011894837332) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 7674512144379207122956) (lf 3162383) (lf 3162383))) (node (node (lf 2751782949) (lf 8855247889082935050268) (lf 2751782949) (lf 2751782949)) (node (lf 112163408068740) (lf 8634058110177997701172) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 1130485979237498892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 8781505953182282924068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112160656171140) (lf 3375481) (lf 112160656171140) (lf 112160656171140)) (node (lf 1958055) (lf 8855274917277769089064) (lf 1958055) (lf 1958055)) (node (lf 12396716473473078755344) (lf 119859250413626) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1657386792662138928) (lf 1130525563267301412) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 32437539397651) (lf 100067638165556) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 9150422824656682041388) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 119860458373196) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 7231754255613330292744) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (node (lf 106115691405495) (lf 7527109350565335220276) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 8486484176279750525014) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 8191327223218675843084) (lf 3293467) (lf 3293467))) (node (node (lf 97318121824421) (lf 8633913981795782049820) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200121538) (lf 8043618185729653817398) (lf 126458200121538) (lf 126458200121538)) (node (lf 8781695141208057757862) (lf 1103469879568367636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 8560262118987189125158) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1089541) (lf 3244383) (lf 8191291221909447508030) (lf 1089541)) (node (lf 1342130966965354539) (lf 8855355975473992138780) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388921925) (lf 131953610063926) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093864) (lf 1130491477466808342) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 12953460905) (lf 8486466136592473571368) (lf 12953460905) (lf 12953460905)) (node (lf 14430134419) (lf 9150620990736868098106) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705077) (lf 7822338316140471222316) (lf 8120705077) (lf 8120705077)) (node (lf 1558297154224275530) (lf 136354072559706) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014640521278) (lf 8781397851398063046664) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3557072901) (lf 92369446043676) (lf 3557072901) (lf 3557072901)) (node (lf 12953452704) (lf 123157382692916) (lf 12953452704) (lf 12953452704)) (node (lf 843875) (lf 8855491117547673960538) (lf 843875) (lf 843875)) (node (lf 3309867) (lf 7453277321781414592534) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 8781650096957661364312) (lf 13221601413)) (node (lf 33538124898317) (lf 6862963506918730334248) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 8634040096878999814198) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444022773874507946) (lf 1130496975293464602) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10182836931262867980292) (lf 98967321215016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 8855355995265201438784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 123158187999296) (lf 121506840682637) (lf 121506840682637)) (node (lf 11584825526706189451290) (lf 8634040091381441675308) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853205) (lf 8486466156383682871372) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 8781695088973470040072) (lf 3383707) (lf 3383707))) (node (node (lf 1324087979945549858) (lf 8633850931400998748188) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15235342531) (lf 8486457135990288580660) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130500272620437512) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 7969786161343779700768) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 8855247895680004816936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 105565599039546) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666995278) (lf 1130512368859136032) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1252047977422446610) (lf 102266124582956) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11363464594523139899412) (lf 8855256905078282829868) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 8634058116775067467840) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528793629) (lf 128656551526476) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094074925) (lf 7084369478396991160372) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 8265123246295321624660) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663433) (lf 100066027552796) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 8634085131775761973300) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 1130494775330652172) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 6494019617145101828134) (lf 3227975) (lf 3227975)))) (node (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8043645199630836695080) (lf 35737416605737) (lf 35737416605737)) (node (lf 16107839692) (lf 131953878499386) (lf 16107839692) (lf 16107839692)) (node (lf 132507192107185) (lf 1130507971215212582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404224882845128286226) (lf 112162266251316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 100617327796375) (lf 7896071249239915102252) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 131955086458956) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905574121688) (lf 5534689829625983565832) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3422871587) (lf 128657491050586) (lf 3422871587) (lf 3422871587)) (node (lf 105565935583414) (lf 8633913994989921583156) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457315920) (lf 8486511197877514797142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178785) (lf 5682272796012252938260) (lf 3178785) (lf 3178785))) (node (node (lf 128104984289447) (lf 7527136358968959959068) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829979607107) (lf 9150422830154240180278) (lf 58829979607107) (lf 58829979607107)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 8781505956480817807402) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286739) (lf 3424597) (lf 8560262124484747264048) (lf 286739)) (node (lf 128104984289417) (lf 8855301932278463594524) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410282221763) (lf 8043645207327418089526) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500754985) (lf 1130507970007253012) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 119858042454056) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933443) (lf 9150539925943575281722) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856689) (lf 1130525563401519142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161174) (lf 8855301941074556616748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454570708) (lf 128657088397396) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056429) (lf 8781325793804024987656) (lf 2056429) (lf 2056429))) (node (node (lf 11476967587) (lf 131956428636256) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 7822284277342989189172) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179297) (lf 9150621006130030886998) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227941) (lf 7010483405318030360596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 8781695118660283990078) (lf 1409392645)) (node (lf 129204227498147) (lf 8634040082585348653084) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104460) (lf 8265060179407863906358) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 58830516477995) (lf 1130507970141470742) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8855419032465845207080) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 116561118134336) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 1130517867491098672) (lf 2056437) (lf 2056437))) (node (node (lf 33537050976269) (lf 1523770) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 8633995055385167888428) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 128658296356966) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 8560081958509419560968) (lf 3219847) (lf 3219847))) (node (node (lf 95119098552453) (lf 8855193845887406506012) (lf 95119098552453) (lf 95119098552453)) (node (lf 5033746499) (lf 7822338320538517733428) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 9150639029324633423974) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 8191327228716233981974) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188972292932182020) (lf 3359083) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11068316686594672508940) (lf 8486276985408123666472) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8117504253868195217548) (lf 8634058111277509328950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1130514567479771162) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670533) (lf 112161460944936) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 8633886968994110799916) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 8486457142587358347328) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 1130534361507938372) (lf 2007253) (lf 2007253))) (node (node (lf 2214846491) (lf 1671244) (lf 2214846491) (lf 2214846491)) (node (lf 1126004372998078618) (lf 9150566939844758159404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304989) (lf 8634085144969901506636) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))) (node (node (lf 12282306727) (lf 98966515908636) (lf 12282306727) (lf 12282306727)) (node (lf 5704884293) (lf 8265105214304626065460) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 1130517864806744072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 8781505950983259668512) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9887797112474236461060) (lf 3506545) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450151) (lf 8633895973994342301736) (lf 1450151) (lf 1450151)) (node (lf 62128917192783) (lf 8486367067296275890234) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268774) (lf 1130534359092019232) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12215050386) (lf 117659287601196) (lf 12215050386) (lf 12215050386)) (node (lf 134152566636692) (lf 7822257251347178405932) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804116066455) (lf 8634112159970596012096) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1130534363252768862) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625756967207516225552) (lf 126458065109076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244511) (lf 8043600170231632674868) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195735) (lf 8634085149367948017748) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 8560027917512914272268) (lf 3211543) (lf 3211543))) (node (node (lf 3288670245) (lf 102265050841116) (lf 3288670245) (lf 3288670245)) (node (lf 1468229559387799623) (lf 9150620987438333214772) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 131407143526599) (lf 1130514566540247052) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 8191147093527231856678) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 7674728344649111994430) (lf 1204357)) (node (lf 1044931881915957384) (lf 119857237147676) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053962173263995074) (lf 9150449851752004452406) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13282196226605860044840) (lf 1130517865612050452) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333661736) (lf 131952670539816) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6107586579) (lf 8634058113476532584506) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587504) (lf 1130507971483648042) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 119857237680274) (lf 105565330604086) (lf 119857237680274) (lf 119857237680274)) (node (lf 4362526773) (lf 117659287601196) (lf 4362526773) (lf 4362526773)) (node (lf 136354476007638) (lf 128657222615126) (lf 136354476007638) (lf 136354476007638)) (node (lf 137455329968348) (lf 7231862342004387381256) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013887651) (lf 136354877866086) (lf 12013887651) (lf 12013887651)) (node (lf 4362477601) (lf 8633941016587685855284) (lf 4362477601) (lf 4362477601)) (node (lf 123709890896033) (lf 8486511200076538052698) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 8191093040436098662420) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 8781695121958818873412) (lf 4630814725)) (node (lf 1053944578930204834) (lf 8634085118581622439964) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510062301387) (lf 8043735279319965663286) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630361895557480490) (lf 1103500666028621846) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8855473075661373751336) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 131954281152576) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056439) (lf 1130511271360757822) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799912972) (lf 131953878499386) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 33539064422427) (lf 8265096202707324796972) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 136355146301546) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443))) (node (node (lf 810742502202319010) (lf 7084324429206577840156) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6644392003) (lf 8486421107193269551156) (lf 6644392003) (lf 6644392003)) (node (lf 7047241797) (lf 1130484879457419272) (lf 7047241797) (lf 7047241797)) (node (lf 3260721) (lf 7010483408616565243930) (lf 3260721) (lf 3260721)))) (node (node (node (lf 145138219352073) (lf 3506539) (lf 145138219352073) (lf 145138219352073)) (node (lf 97318390292621) (lf 6862999535715749363752) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 8855446061760190873654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 1130534358689366042) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954848892909928580) (lf 123156577386536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8043744292016778559552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 1130525565549002822) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 1835104) (lf 2080595991) (lf 2080595991)) (node (lf 4362575931) (lf 9150593961442522431532) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 9150621000632472748108) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981128999074) (lf 8264952078723155656732) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747289221) (lf 9150548929844295155764) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 1130534357481406472) (lf 65428391780391) (lf 65428391780391)) (node (lf 3350935) (lf 7969759141945038684196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552835717) (lf 3473779) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564843) (lf 8043618178033072422952) (lf 1564843) (lf 1564843)) (node (lf 12396716465226540220432) (lf 112162668904506) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856716849) (lf 1130507971080994852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117659959222418) (lf 128654404042796) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309015) (lf 8486340038001930223660) (lf 4228309015) (lf 4228309015)) (node (lf 9076770979996205891734) (lf 9150666030031676768320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121032793) (lf 6051162634893771505672) (lf 8121032793) (lf 8121032793))) (node (node (lf 123158188531868) (lf 119861129461846) (lf 123158188531868) (lf 123158188531868)) (node (lf 4228341815) (lf 9150404814656219037748) (lf 4228341815) (lf 4228341815)) (node (lf 15034212566) (lf 9150639019429028773972) (lf 15034212566) (lf 15034212566)) (node (lf 3195163) (lf 7674638245168773726220) (lf 3195163) (lf 3195163))) (node (node (lf 7046832169) (lf 8043618171436002656284) (lf 7046832169) (lf 7046832169)) (node (lf 15436669122) (lf 7084387493895012302902) (lf 15436669122) (lf 15436669122)) (node (lf 135805189808295) (lf 1130534357749841932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 8191210143922015158310) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 8781541996272953114686) (lf 1597587)) (node (lf 58827831861283) (lf 136349911810076) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053962173263995074) (lf 119858981978166) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136905372803241) (lf 1103512760522489876) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 8043735271623384268840) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 9150593969139103825978) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 1130517867088445482) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (node (lf 8120705079) (lf 128654404042796) (lf 8120705079) (lf 8120705079)) (node (lf 52232909905947) (lf 126458467762266) (lf 52232909905947) (lf 52232909905947)) (node (lf 7449862207) (lf 7453232278088559411208) (lf 7449862207) (lf 7449862207))) (node (node (lf 3020234789) (lf 6346436651858344083484) (lf 3020234789) (lf 3020234789)) (node (lf 12953567408) (lf 116560312827956) (lf 12953567408) (lf 12953567408)) (node (lf 1013431976714698912) (lf 8634112174264247173210) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 7969741119849947774998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 8191327260602071187536) (lf 13221568645)) (node (lf 26941055131661) (lf 9150638988642703196188) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 8043744286519220420662) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234498250) (lf 1130491477735243802) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 7084360466799689891884) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 8043699256020504772672) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 1130522266477199422) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230805) (lf 116561118134336) (lf 121506572230805) (lf 121506572230805)) (node (lf 11584834534455804051498) (lf 9150539918246993887276) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224362949183415074970) (lf 9150539935839179931724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 8191327221019652587528) (lf 3449251) (lf 3449251))) (node (node (lf 810742502202318980) (lf 8043555121041219354652) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15235326147) (lf 7896161325630509187124) (lf 15235326147) (lf 15235326147)) (node (lf 195720049868836) (lf 1130493675550572552) (lf 195720049868836) (lf 195720049868836)) (node (lf 3424565) (lf 8560289133987883630618) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11275411588) (lf 3285391) (lf 11275411588) (lf 11275411588)) (node (lf 130304007577765) (lf 7822230227550390878248) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 8855491097756464660534) (lf 7449747535) (lf 7449747535)) (node (lf 7584211023) (lf 1130500274231050272) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087519248516) (lf 136350717116456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074917) (lf 8043600165833586163756) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881943) (lf 9150548936441364922432) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 1130525565817438282) (lf 974935) (lf 974935))) (node (node (lf 6375596055) (lf 2031736) (lf 6375596055) (lf 6375596055)) (node (lf 4362575925) (lf 8855491092258906521644) (lf 4362575925) (lf 4362575925)) (node (lf 53332690001951) (lf 8265105231896812109908) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 7969660049559096819724) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 9150395794262824747036) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561454579844) (lf 8855419039062914973748) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777123) (lf 1130488178260787212) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293509) (lf 8191264186018032074788) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112161729912964) (lf 3408249) (lf 112161729912964) (lf 112161729912964)) (node (lf 1958079) (lf 105564391079976) (lf 1958079) (lf 1958079)) (node (lf 132506252353741) (lf 123157785346106) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 1130534359360454692) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 50029725442067) (lf 102266661453876) (lf 50029725442067) (lf 50029725442067)) (node (lf 65425170161703) (lf 105564659515436) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 123158993305676) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437736) (lf 7453115184498247565320) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (node (lf 12953575611) (lf 7822257255745224917044) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 8634058128869695373398) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 8560262104693537964044) (lf 3375389) (lf 3375389))) (node (node (lf 92919941079177) (lf 8855274910680699322396) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 8486340043499488362550) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 1130491477332590612) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539277) (lf 8781650069469870669862) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 872488965) (lf 3277151) (lf 8781587032269226901566) (lf 872488965)) (node (lf 1342130966965346338) (lf 9150503880653881835548) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388921869) (lf 136351656640566) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549880488) (lf 1130493676490096662) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 8634040089182418419752) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 8855491099955487916090) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1130507971886301232) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 128655075131446) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120606761) (lf 7896125292435443646508) (lf 8120606761) (lf 8120606761)) (node (lf 1558297154224275482) (lf 126458870415456) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 210014103650366) (lf 6494019600652427411464) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88253503491431971867082756) (lf 7527028272577902870556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 126455917625396) (lf 1597507) (lf 1597507)) (node (lf 876643) (lf 9150639022727563657306) (lf 876643) (lf 876643)) (node (lf 3326251) (lf 8191147084731138834454) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 8781695132953935151192) (lf 11074183301)) (node (lf 33538393350181) (lf 94569274638376) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177963) (lf 1130500273828397082) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516339626131) (lf 100066832859176) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 7896017206044386557996) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 9150503900445091135552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859763) (lf 1130512371275055172) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084564) (lf 126456722931776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11584834533905444192282) (lf 9150548925446248644652) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853197) (lf 8634040108973627719756) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 5534689831825006821388) (lf 3178761) (lf 3178761))) (node (node (lf 1324114368224616482) (lf 8855211860285916020764) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14161633475) (lf 8634031088580233429044) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482279) (lf 1130507969201946632) (lf 57731273482279) (lf 57731273482279)) (node (lf 3277113) (lf 7674701306558673305632) (lf 3277113) (lf 3277113)))) (node (node (node (lf 24740152582149) (lf 3408241) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062946280693907596) (lf 7084369471799921393704) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 7527136375461634375738) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 1130514567882424352) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1252047979033059346) (lf 105564659515436) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 8855419045659984740416) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 1130534362313244752) (lf 16712130775) (lf 16712130775))) (node (node (lf 53330676293661) (lf 131955086458956) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094074909) (lf 100067638165556) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 8486484175180238897236) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 8191029985643268849676) (lf 3326223) (lf 3326223))) (node (node (lf 57727649128487) (lf 7527091322972686172188) (lf 57727649128487) (lf 57727649128487)) (node (lf 56630687883331) (lf 8855446060660679245876) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 1130496974353940492) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 8191120071929467584550) (lf 3260743) (lf 3260743)))) (node (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 8265006128515753967656) (lf 26941055115281) (lf 26941055115281)) (node (lf 16107962577) (lf 136351925076026) (lf 16107962577) (lf 16107962577)) (node (lf 132507192074449) (lf 1130511269750145062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404368998033204142098) (lf 116560312827956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642742935) (lf 8043645201829859950636) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 136353133035596) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 5682272789415183171592) (lf 2056427) (lf 2056427))) (node (node (lf 6644097059) (lf 131956025983066) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 8855274923874838855732) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 8634085150467459645526) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 7010456383720266088468) (lf 3244321) (lf 3244321))) (node (node (lf 128104447402121) (lf 7822284264148849655836) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175256455500821782594) (lf 105565330604086) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7584161895) (lf 1130496974890811412) (lf 7584161895) (lf 7584161895)) (node (lf 3293521) (lf 8560262121186212380714) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p43971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37bc6e7803b20f21a3c4bf5111836e09bc74e87010dfe09a47568415046e025c888512985e209cc74551078126450a87dce6721f6441a88ed11d0eb9441e1378e9d226e44f417f8e8b02f60ba47339107225245148a3c2691d5945160ed838f037a05843c488810ef9450e0b09141810644fe87f877ca253399c043808d225144f689b86bb0d5e444a89dc03100a943ee08b913921f6393a89cc7030e02044289bc70306fa44d6134839ca2671c8c39f8046a2630294073512f83ba024c88381610efe1ca43a1804ea25b06f4895c76b10ae1e3a88fc0db008e43a63b288810e7d06de0db827304d23a2c0ed8eac836f1c040db88e895d3225443447af8126440a0dbd0e906fe06dc3808ae90f5e3b9a574d0e906fe2ba40db911ea25337bc893cdcf224b00c4029511fa1ee1c0437f8269220a3ab472791030a3243f4044911f1db5448e2198414a1d32ba40db87030e021bfc1b1837d05d20bfc134826f1d1644147568e9d02f606f472787890f161e3439187270e521ea43cb87590436167c8748ee721ee14640418edb012e022488fc41522233b7c2198deea1d33a2c38086b70d5e153c2b884e31da617ec874838f2222399c041906d012e3b7a874cb0321fa0a3c36a85c721752ba60db87011c6a2ba4773912304de15c474e84c5223e026404f90e8a2472ba477381b70e020dfc3d7c2691d5a1ebc87e8e67224341b476f4ae99c6a06dc381870121ee157457485191c9e045413780991d3a447c1bf87010e0604440db82691d5a1ebc8818e67011204cc6f7511f8e060df4174827301c63a2c3b6817b223b06f488dc7310f2144561a7870495d315742a787030e021bfc35c86af1db642ac13784f31d3a2ba459e859f0c52211c39e8885222a393c88cc115222f005c20c5115865e1c12889c2730611444687b83fb0e3e443e314910d912e21264448848a2171e4404187310eb94416381870122091cb68368ee6836f1cb48858e4f029e38d40e8910f036e039c17f8e8b03aa078473b8dcf007e01420dbc1d10d761a9c88682e3035f06bc00881b6a21b1c0c38086bb0d4e4432887c1d1029e38d438187010d761a9c0078015014a06c4886ce7705ca066456080fb1569442e8838e6700fa1c0c3808111022a04c408b8133001e005404c8e191bde009c032874f0e521d8c39681d1036239dc0cc80bca20f1c0c38081470292441a884c17b03791cb6381870104e609a413791091d163ab474e8ee702f615c42b684c522160df417481bd0f161e3c393872d0f2e1dac10c910d1c9e045404c80ad01be38d2886c70101f623a2885c07d0e020dfc885828d1c9e1ea40a387231cce1e540b4821901f603cc4db510b8e061c04088811502d202b473381491c694426381870102ae054c883ce351c9e44160568114a2070a34880c0830f5243fe4408754a1fb1c0437f8097051a1ea439187550106114422990f48f5f1c0c3808093051a1ea43d787230e5a1d543c0808321ee3b9c2b6857302ca045c87d81111c9d43ee08b8119023638646f790f9807201ca87bc7010dfe117c22d90f59da642ac76d50f38d5e1a9c37b50f19136218e33a87398e72218a877c6cd0e36414682886f0a1db154c2be50eb806e0152874ce4f21cf1c0c3808114a1cb1aec35783088df31b1c28086f88e771cec43f50e38d8e1c3a870c15b0afd436e15490daa1bf1b3438e50dd8de21cd443b47b591121ed286ac6c921a9436e0ad839ca1b31cf486bc8850e09435615e82e2a1a71b8486450d18afe221e41287358e6a221c38246f58d8a1bd2867d0930035425636284910a024252866c6d90e39425606484bc8f6f1c1484a87b6a197119434650c98d8a1be2436c86d0d45201e43d8806a18f1b1430886dd0ded43164018813912a204a861c813112a21d237ac6110de943060b48598a17f147c351881710f621b2406c89510191cde43d87b6891f005400b85ac874b1adc3549066805f1c14442888b0e7a1cdc4098839106214742da85b70d320e9401785d502ee12142478721879600343ea88810e4142f6320853f0816111285dc7190ce642e6449889510b942de2be882790f221ec41343d3801e005c1e950b58312061c1a550b3868e09bc1a544df89c6137c05b50b18a8605b2857c54502d942b61dc8410a1570ee420c50a98d920b82853c291214b1e24851c8810f510d2e381834aa1430fbc37183ec8fbf1f7c84fc8570ed542761f785d98bb2178c361509b857e0b8284cc5bb212f1c14418909590f6222a849c18903161b0a275c6e307de13aa848c6ff0831423e36f856aa11b1a341358694a117151422550898dba1bea238c45108e116062a98580a10f144c8369070a10b029406750838a8a113a840c6490e1d1bf636286fca0ff162423f507d8c3e186c36e86f8a0f7080402a5079840a015283bc3e108da41d63ec907391021fe2278c4f10d6613aa2c7c58f0e1d41c66e285191b9541ae1d9906aa0df0ec41f7506d8b1215b2835c42d082141a632486b90d56419e2a6870ea0cb0fe4831c51d20c31c14409905f912a221282ec877105f2224417505b8e0a1e94432888ca0b31ae435590578c9241562a2870ea0a70fe4291505190ea413e44a8892a09b02d4087504b86b60d845834a07940e0d644df5049892a125c00d50478aa2122c28e504589f63062821c2830489) (q (ReplayFast.packedGroup 6 0x85414887a90e461d543c48083234a03ec71d51c18e023a1476591a508c21e4439887e107ce46de2628570a34b05ec0df4ea184e606dc75091a5236e44948e051c9874e0f8a8e3cea3238b17441d383e8a38339ec1378e8d02f6441471f81d10e021bfc6de808d0122395c753906d04123aa401d91c10e4e1e2c0df85d11d4642ac75286252387146468c51c1a35e1e5c3f291231d4a189428c821b080608c48dec41b00ed448e38086ff224546de8d2807d1d4209cc73d81d11c4a09bc746817b236e36f40468e5722be0bc471f81bd013e45e68bc878ea36f449475051a78e061aec3578309073a0df28d2cea104e639ec0db826f1d1a46948d391bca34b05ec8d781d10e021bfc8828e3f234a06fc2de85d11d4642ac8db8ea5010618943ab87270fca46e47548519080a0e7c1f751b98e0246d28d2d1051c7e46bc380878d0f221ca439887590fc2020c8dc81531cae3aa483691a51d4d46fe2e883e2a37b38948d781d101061d64394878d05e244248d8c26f1d19469e8dc916f21cb457c72b4ea1836e46bc1398e7b03a21c0c3808de104de3a34872837d1d4246c404191b91cae469c712916f02ae44e475491bb82d215b28d3c17b0e0244148db8e3f1d46054c2e88ea9037e41b48d38ea6a373051c0a48e3f220a38928dbc701220a38fc0a98ea9236b138c2b851b182f6074438086ff0eaa1d5c3ac87230e4e1ca439f87970f1a06fc2e185d11d563a8c8558ea50c4a086c11d8e6d040a36f400f80469d4341dc1378e8d1bc209cc73d81b7011602147538dbd23623a848d9c03500a53a866f08e6d04763a8475185d111d93a866f087090e0e1c0437f90ab20de3a94750844d0c4a108459351b18e121c1c38086ff0d6e1abc2f985fb0c2642ac23e91ab889a46a601b8052a1cb09cc0db91a91d4e39ec1378e8d02f6074417481bd0f1a1ca43ac8de1235e1aec35790e50106021c72b91ab061146be38086ff08ba11848d6cea521563a8a8d5cde10e0241b47548463010602146de8379220a1c240b591a10285439638090e5220a38fc0a981471d5241b472b51a99cf609bc746817b03a20ba40de878d0e521d646f0808b08ae020c87291051c7e054c75491a78f221cc43f091a588ae1c042b884c509c63a8c2e883e696a71bfc5a9865916ad468e00f808522c546860198052a33f08dc0449102a33b42ac767519b883e257a8ccc70108ae118c74b906d1d31465e04c809f21ce38f28cace452156391a8c9c08f03da020c3aa87590e461ca439f87692323011c00080daa0f300d483c42938526020a8c7c03500a94636032828d23171d348c4c8830f552b7638186ff17f62b7410a8c56a30f45fc041517ba2f6020a8c2c8730ed1460e049838f220546061c78e5ca2ff1da48bec8730eb145ee3ad9179a13e036a149c75d05261ec639887b0a2ef45dc72581571c3545de0a781531c6145d60269173800a0f8a8b8c097011e371a8b7ce3f029e38928b6ce3d029e388a87cc13921f145ae16d832301b645943de51698e4e459e3f28400a2cb22043b25163808e458604190ffa1fe1cfa8adc4cd01c5455e32d80828ee7215c3b951558dfe2a328a4c6ff149219645235147811a011a87ed0a5051906de8a390fd036e1c1c13d826f04b944be27480e8a2431c0c04191030eb20dfc394837d0f1a0ba40de50fd84e6455c6e78e8b21fa399c8a49136a1fb44840db82551d5a455c6e782511d3a3a2c0bd9155225e08c487e472d8e021cb287ec08f022e44e4727870102d6456c1bf87230f2a0864079872da1fa440c76f90f70e59455689081b704aa3ab48aa81db1d15455689081b704aa3ab40f691551b9d45760a780daa25f45741749121036e095475691571b9e44bc73382511d3a08c41398e8b03ba44243c4872322b5457e0999138a2b707b4047873f0f520a341bf816b0272456a8aed121036e095475691571b9e023c1288e9d04621c0c1be837f04e63a2c0f6817b051a1ea43d687230e521e243a181bd05e238d407380a522b738648acc021008d455e890803b00a545568909151807607dc02a512f84e63a2c89791511b9d44be89081b704e63a2c12a8ead0e0645241be837f225d452689081b704aa3ab40ee82511d3a05ec04982312291454e1c7828ca2a344840db82511d3a05ec12a8ead0126056c01d823100a2074489b9149871e0ba414690a5037944a64408788a24306dc888c26920ed43ee441876ea0ef1c1c137825e836f09bc74e90fb04d23ab40db82371bde08cc73b803b00e604cc7278117036e09bc74e90fb04d23ab411b8def046639dc01d80730272386403b8701013a444483b8e35029e44a406d87670ed21c9c394876f0eb203fc041843721ee3b6c7738451224141de88881b704de3a7487d82691d5a08dc6f782331cee00ec03b841b0e02452421b8edb0a323b9c8368edf20ee13148a884e31da5454622883a707c21f64391873f0ff211bc1408671009e3ba483c8dcea0ef1c042b8443788361c0437f90ab086e10cc7698ec71dbe114c1d0914d1dce15b42b88573098a41da8a7c8810fb14536229815301061d543ac87230e521fe43ee846d0aa20f828a5c8830ead4526380894ca28b1dbc393913d8eae020a888d0fb04d23ab40db826f1d3a1c048888edb012e3b7c8368ee70a321c1c3808ead046608dc142808f1cee) (ReplayFast.packedGroup 6 0x1bfc28c8c8f0caa0cbc6ce868f0c2e367c8eb8b45043609740d2879717aa1c9c189878b0379475e11991cda12e16da445c88b0e094706882815d036e3a840e882730e061c0437f8e791c7a174474990ab2372470474a8e9908ba054c28c80830eaa1d5c3ac87230e4e1ca43d487e50f1a47340de91d385d20df41bf86550529473637f87010ba23a4c8558e9508ba002c32c8404851700ec039415da20a06dc75081d104e61c0437f815d215646e4145826f1cf23a6471e8e9508c646f68e091b91d321c0c0a991bd0106440c3ac837f0e520df43c682e90381470604780891b7644946ef51bda3723a6428c8153220a08c451a8083011e02246dd8ddf23c647a251ac2310eae1d6439387290ede1f943c681bf000e002c07f83ff022e106c03180791bbd0a2e0ae91b9220a06dc75081d104e628d4890862522fa38ec1458e86a2fb05ec8d2821b0f16459e4418796851706dc13981d11d42057451a91210c4a117410987070e021bfc35b86af02a614646cb8b450be61854309825d034a367c6ce8bd505160c74881428b8e021bfc1458cdd06260de46235121a3721bfc38090ab220a391c7418ed702a605ec231912116a7023c0448dc5224a379a51ad1b90dfe1c04855910503a208c41198237146a19a43378283050a2d4c7238e831dae054c8d28463221544568be878c96a7074422e862516a61c0437f91d7222a1ca43c691a51d0a38ec7348519007611fc66e8073225f05a41ce51158e021bfc3ac808302a6156c0a685611c72364471b8cdd007605a40394b539bda39d47438edd007601dc8d2841b087e1e2c76287270746459a51ad1b9220a074451a845d0c4a197442a87290f1a2d4c8d28e8696a7074438387010dfe4454347861316a6365a88ac7010dfe36745a9d1a50a3238ea51ac237046608c48dc86ff0e0242ac6f38e831ce63b5c8d2803b08c61e2c3c687270e521dbc3ac88550cba085437f87012156441472380732372045c76b846302a6020c07e8093013a397c87c8e0a82bb09cc38186b70d5e17ec8e9815d146a085463c4a358dfe349a10bc2330462074438086ff0cde47941418285042a339c6cb82170cae448c51a808301f61584725906d073928d63ab87590e4e1ca43f2878d234a3a047418e69074e100401d91bc842f3a147658e49234a11848ed878c82bb05748e982730d5e1adc2fd9105036e3a840e88707042e38ec0bd91a50f121e2c39187270f521e5c10d86251c8e448c3488e49012e19bc8e642178e0e474c10b815d04e61abc35b85fb036e3a840e88b530d2244548978a350cde3a140bd91a50f161c9c3cb8651043528d638086ff146a01c420a512f8e061c0476a91dd1d06025c337817b2242366407d8c9a96a7474c10b815d04e61abc35b85fb220a06dc75081d106c6448c8ee8b53222a3a0c0bd91a50f161c9c3cb821b0ca228d48f18b48a22b1bfc3128d2696a71c1c109825d03a21c0c38086ff0cd21a3c30b82051692189464c8d971b4e197428c885321be1c8c44987a90e7a0a3c442911496933a0c6e291a5011e429a10bc15d23a609cc35786b70bf6441475081d1036e1c1c38187010dfe2d0c5778b5116a6085c312865b0d22448c7418e4701f603e489089bb0126023c8f190871cbd05768e982730d5e1adc2fd9105036e3a840e887090e0e1c0c38086ff20ee44bc0a091c123ce08dc0448b4315de2d445a989bb042e1a4407c91df1c7638dc5a4815d2241479e6ee8dd71bb2469404981472215477e38187010dfe2d0c5778b5116a626ec312847701f2105472351c18e021bfc22b846308c247746f28ecb1d9e105411b856d08ee2d4a897cea1036e1c0489791c108ae118c2308ecb20da3b3a897d1050e021ae43578097011e02246f48dad20da478c029816d001e164489751c1a0ee474c13986af0d6e17ec8828ea103a206dc8ef91c096a71bfc5a8865116a5477e882870120da475c11b8b14a3af37746eb8ded23ae46928e9c273036e3a840e891e704de39e47498dbb08c2023c8e991df1bbd47be041806723db1d54440874aa3a7479c8e951eb807a01da8f3c26f04e61abc35b85fb220a06dc75081d10e0e39e471e8e9308c2478c8f38a350d1e081412e8e6b02ee06fc3c487230f5247a46ef808904820a428f4c03100e5479e0e887070e021bfc3368e9b040a09747358177037e1e34394875923ca479c3288a32a3cf03cc07c8083050a2d0a8f2c7030dfe194464c4a358e061c046cc8c9b01f228d28f1c05323c31c2401880330285477e00f9173009606fc39f800b0e461f641f151dd88ba118476451db8e5203ec8ea51d98fc6020c399875ea2e71e243c887230e621cfc3f09172a3a709cc13786af0d6e17ec88281b71d42074473c8e931b76118404791d322463a541d383e30fb21f8439187310e7e1e440258003037d475e3c681530e5247563ac8082a3a71c1c34891710e061c0471e8e931d2e36ec230866f1b32326c07d91d181061d543ac87230e521cfc3ee9173a2e6012a8e7c08307c61d648e5c8730fb9470635786b70bf61c1c34891c1239646943c4878d0e461ca43d48759239a19bc7658e491dba11840a98082a39b1c0c37f8da51936085414851cb8e061bfc7428e3b1d0e115c33781531b4a326c04182150eba1ec414851c18e061c0437f91c108ae19bc6d28d991936))) (q (ReplayFast.packedGroup 6 0x3a863128e8296a71c0437f845d08c21c9e74190ab1d01085e041917f01c5057613981b703a23a840ae9171042e3a0c37f870121563a042308e2123b61c0c35d86af0612469c1be837f04de448473c919f1bba020c89187551d0a1c8c33787a90529085e10b815d036e3a840e882730e061c0437f86bb0d6e1abc18491a706fa09bc39390ab083217ec0098017073e439c5a98e291c4611842e891a50e631e4439887e107c5466604b808296a70dfc0e882f116a645b48cc919300a636ea5a9c70322121e2439187a922ee025c04492030ba22fdc3288215051d1c9e139815d0e061abc35d830906fa0dfc10b9171036e3a840e88e2b0e4e0bc40bd81bd0f121c8c3d48b5322ef194414a4ed18e0e1adc357868f0be647fc76c4e33912a1f026d2c5c30ba23b4210bc15d04e61c0c35d86af042e0c241be421782ba085c6d2826f1c45369610b917102ba09cc0db87010dfe1adc3578727215617ec6d2826f1cf1369637f870121561aec357830904de4814749472784de3a5210bd17102ba09cc37f86bb0d5e0c2410b8e2b1d060bc448f421784e605748d386af04260dfc8b881b71d42074438086ff0d6e42ac20c85fb002e439c71982171c421c9c7409121040a11848d18db8842f1abc35b86ff0e0242ac2fd86bb0612074438382170d221194891906d22ee369490392031d9e118c8cf52078dfe48162e8920185e2314a6d2ce291baa11848cf421783a21bfc9008e290ba236948be8217046e3752900c6af0d760c2417891c09c671abc35d83090e0e1a3c8e0920105e238ca901c7010dfe42ac20a8de508663b2a900c7010dfe3a0c74490ab0cda3a042e08da4a3bf024c0478db4a38705dc0df51bb8f2e465e8c482909c671c1c37f86b70d5e1a3c2f98e330cda170c6d25171a37606dc22e815d1d42074413987030e021aec3578309234e0df41bf826f22e2388c3129197233e37548af8e1b23be08c41198e1f007601cc0b4856d238638c28efc62503a2477c8be51d78e021bfc4be5197836e057413991a704de45c471186250e061abc35d830906fa3a8438086ff232e44e48af816920ee37542b682371c6215845a2519780fa06dc0ae8273234e09bc8b88e230c4a46ec22e8ea103a21c1c3808e1b22ee41b434891971c5945c6139815d234e09bc38186af0d760c241be91bb1d4206dc38387010dfe45c40a7815705e2475c8b691770c4a41b43488e490cde315a8ebc7010dfe44e40b4856d1d32189448f51978cde475a8b8c27302ba469c13787030d5e1aec184837d06fe056c8dd81b708ba0fdc75081d10e021bfc17891932402465c6dd8625233e44246238dad0f1a457c3948db30eb2421c8b88082a32f09bc38186af0d760c241be837f08ba074438386ff040a097489291a1232e18948cf8adb1bb708cc6ed5197a32e39ac8b58dfea4031c1c35b86af0d1e17cc8e086251d3647fe33685c318a9470637f8c570caa314a8ddc1b708ba057475081d104e61c1c38186ff0d761adc35786a71c4209bc73c86250612469c1be837f0e4e44848d18db9040a1a3c2f98e890dee19b46d286011b55468e04780832206468c3aa82311bba1c8c87c873f22b237f2890c701029e055c71d8e87237644e2393ce790e0e1bfc12e8e69046623ba0aec26f02b9172674185d11d9105760ae9105036e09cc8e085c90b9a1c9c74186592241462e8c58068a3fb220c3a651f5a2020a42890c2731d42476c0db86ff0e0242ac74085c11d12195489051db812e022474291231bb944860db82730dfe1c048558e8108c23a840e8870722420a443d4872323fe2d146ce907722461a42890c6ff0e0e08dc6ee91230d2234b2393c1b704e644140ae85c90b9a470475081d10e061c0437f85c30e4e42ac8dc91211db23b5c119846302a639cc1028dc5011e020c3aa87590e461ca43d4878d23a7474c8844727836e17440bd8ea103a21c0c76491db23ea086c3ca87970e461c9c3d4878b22120ba41be837f051e0a3433780891d96448c6f251f58cb206da8edc1b70ba2170c7688ea103a21c1c11982371ce2379410291230d223b2c8b884570cde19648ebc17b0e061c0437f8d9d193e47f407d872301061ea43ac82950e520dfc3c6837d05d244222e6c7010dfe38ec72385d1215639122e4d1c1220a05742de8ea103a209cc0db845d0c4a172471d85c30ba2393472285cd046208cc11b8e391bae081401d8db3011e41bc1f780771c860e7c20d802508021cce3f5804b0e661d222e6c17b23b517260db91c102ba3a84139836323ae18948e18e8723723a042e685c90b823a24312845d03a21c1c38186ff23ea47ec11a832f23fe2bc4391825d034a19543d48b7d06ae0a3a8fac7070e021bfc8fa8193046609745a251c38e021bfc8e151ff8eaa1e5410d821d02f203ec7348083040a023c6dc51d7836e47040ae8ea106c6173c8eb91df046a47ea82fc6a30e0a417c43451fd8eaa1e5404180fb043d47ee8fb871ca3f3437c8fbc70520be224a39ec82d0e7a224c38e51f58e0e1c0437f86551b3a1a3c30b8d9f0b6e437c8f9d04f105947c676591b91db9479e6f291b91bd9421e8438db4a3bf05ec31291db83a21c0c10d87950f2e1c8c39387a90f164424174837d06fe19541474ae98b6e1a8c574882ca3af05740db85c30b9647040bd86251d42074438387030e02) (q (ReplayFast.packedGroup 6 0x20843ba51eda3da020a92fc08308e641cc3aa4a41948202f292ece8d06663a7a126c6ff0e060934117525ba33e058292cc08500ca012492bd1710e9d49561998218a4a7122c2a8851ea26f44dc04152518e0e098c13282608f8722243e1524f811a05240b080db230a1dfa926c6bb0d5e0c123a9c8010f9e1d4a925c0650f3a1d464108750a49317941f9524784aa0a2a922c2691c7d490e8f08054a4831bfc4a9523f82b60e6291ec79d001a1cbe410872ea47738c438b8e34a1ff020c87f8048a473003c0188145022545068a08164a26f215c3ad4add86c60e6215cc2b915ba1bfc1b7891e857344dc91c8e1b22620ae291cd21505731c0c37f86a70d760ae41718b7c85731bfc3818bf906220ae289bc6ff0e062fe41778adc8e771cec4054add8dfe247c91d82b90d4e1c0435d8703226e390456e9238a26f074489b826904e648f490f8e3ea47b09a435386bb242a439c8af82e3002a003c83b81aca4771a9c35d82e124730ae437f83111211465e44b8815911220528c6d1850f3121e643d8878a2ab1d740414b519c82441471348059112201215cd15502230ae45a890d92472441491d8e27231a39640a48e9f0e121c0438181150222005c0538145247e3a7c74780930e021bfc20c8eb3247a09d473e917d02f616f410d86670f2e19a48cb523d9d3e48f475e523fa20a389c0a487010dfe10fc0388271082a3af4759923d88ba460a8c6d23b231a44147138e9f0e021bfc38181150222457c00b80a7022e378c7038089004e01943a688830eae1eac91e827108320a4475e8eb30cde117475a808320da055c75c523d8d4e1aec35787070dfe097c582830705c62b6c1878ac6a31b3a7c380870306fe0e6c08a811122be029c08b8de31c0e0224013918ca477441491e923b0d761abc183523d8d761abc183922f86fe1bfc381922ea473436437f87031c8248e491e837f245f48cc917523da1b2390491c8b5124770e5c91850a38f2a428c14652318dfe1c0c9185239a1b21aec35781c7060948de3378c9ea46b1bfc3818af106d22c12918d23318d12d4615c90d9052e2d42913c1cb06092d469138e4124621aec35786ff06d20dbc5828adb05522d5c18281fd039639342ff8b50a4670dbc37f83691815489e88286ff244e0a8c47752278d761abc18392310dfe48cc1528adb160a0da49138e26a4671aec357830724621a9c37f9233181633ac1b78e2705e239f40fe86f71d7618246765233a4620da435d86af060e389c91386ff123d489e35386bb0d5e1bfc178830f062e39f40fa81fd05c2489a918c6ff0e060a5c578522f86d62fe215cc2b90f8148b610f87990f2e21cc441878d0f5644248d2836b0b7a221614a86690ccd1f0637f870312590ae615c87c1112a22141a98704a4571b5c2aa871ca4533acc22e8ebc887f1bfc381843ea44f1bdc5f5476184ca0e5a21fc22f002a439a15dc175045d0ae61a982bb06c61d8419e82b9056e0ac421f91050d4e1c0435d86af0dfe1c0c1838b6b15bb0b8c0538114887f08c438086ff0e0638f411780110032061c0c6826504e2106471c8e3b1c7e393c7238241037a11746eb879100ee208420d875d0fd210041d18e43087e392404b837101051d861b1876106de0da456e5223804a012a56ed22304621a9c35d86af0dfe2b741cb8c0b060a072c0fc8ce70dee39343008cec95bb1a9c35d86af0dfe07d410183050dee39346058c590552182456e522384621a9c35d86af0dfe38e4119823b1c7e375c1709223060a072c0fe86f71c9a066c5f1860117d5488e37f8c0b16d60e6416d90f91be51d861b78363220a1aec35786ff060e247a15dc35306720cec15d82b705621d828a4d0f907391d863b091491b6644946eb823b046e38e41008e3e8ec3436472092231cb2457c6f180850ec1488e0468761a436011c39f87411102220c3c48761221239f49118de3047608dc73781f51d3d488e380870323b6381c05e81170221476e380870323b5486e3808703003e00846f18e0723b7029c09a8112a2931a9c35d86ff242a0b8c48450d984ee09a40ae5087856e0dbc19c4a4ba1b21f02449c8951126437a520c76111061d0251dc26f04f61a9c38086bb0d6e1abc38386ff0e06486c13b81b704e6488c51e8a43149245248ed86510cb617cc2fd8a4d149642ac36686910b3e29048439225242a44141848a3b06260b8c51c508781f647d40478093210d489671e86251c8d29063808a430e0628f438486a70d761ae483c805505c200cc01b8a3909820d441588a41090a417a911c2732436076c0f381ed1cd2463c6dc522183b63a0a90fc1db1c7541c68388db2a43b076c743456181f61584725521b84f609dc0ae515b82ae456a90cc03300ad1c9e22f845b0e4d485e0f48e68a42b029c8735213a42648546e981191bad4856091811b1be5484e6fb8e37023a3762908ce5f029238aa907ce55028e052471e91051c45452e041914b0f2d468e44087949bb7468c6ed8ddea41b187c2f951d38b0a13ba394c7010dfe3a548558e928e47020c3ac87290f1a1d5439187a90e06474c8d2520b8e021bfc20a92030836007c033520982f617440e15207a21207042e88e92a40b21cc3c651ff811e02246d651db8dfe1adc3579149149217cc30886511495468e12082371cd5467e3bf917190e61d0a890c1dd22b1) (ReplayFast.packedGroup 6 0x3af60db8ebc8b8b3a4474792cd23921c0437f8269082a106420d839f229a1712748d1c90a2e43dc0a987010e0e1bfc20a841908360064009839f076649c41368267259a3a44746914d004a023c974808300ba1d5412f88810e961cfc034804b1bb607440d85271a39249c413292a925ff023c04892f79d82448c75352a98a2e1bfc38091c908320ecc87b815301061d54440873f0e2e4a4e7458ead1d8e077491152718a2e49c28f7c01f00d1472628c851721ee054c76d91c91d2a4a4c759827304d248b48f752938a32145c95e51c98a2e14648e4417f81061d64439878d075e07040bf82f720bd48b604792fea3df3a0c75291cf83ba1c8a8e4cedb04de1c5c7594ee585da3a0a28bc7010dfe47bc28b8ee5215609c420c8ecf1d320ecc762802523923b748918ded010a09ac13a8ea91d0e08dc0bd81dd0432012c8b88798a3930244229826b04ea09dc7548e871d7207740a891629dcb145c8f786ff1dae4724135827504ee09c47548e871d723a64047817b03ba05447728ecf239e0fec91651cf81060ebc3aa85bd110241bc39f92231d893b9637f8459075e16f42e386670cfe3b928e4c5171dae146c8f786ff1dba0244228826b04ea09dc1388ea91d0e3ae474c81dd02f605441d780830b7a1d5c3ac8667110621cc33487970f1a47d410f9109046a189c94945bf88a2472228bc7010dfe054c28c826b04ea09dc97b8517259e3acc74f8e7d0832023c954839f1db23aec2de867f0ccd145e97b846504e209d413585170a32054c8f787010dfe16fc8558415224610641cf85c51d82473c23b9300a39f1bfc33385bd1db23a0475181dd26053b6622f91ce9d83023c0428de08b8b14640a992e91d1a1ca473c8085003e117c0ee91628b7f09c413a826b1d2a3a94741808f02f6077498186630cfe3b649548ec920de3b04012804b0e7e22043c48795234a06f410c85c50b7e0bcc11a905ea553023c22f85c725514c0e0bd86ff0cce16f42af83aea5ef09dc28c87010dfe4bdc9678eb31d6a105420c841b073e453297bc27504d6145c28c815323de1c0437f92f7260642ac20a841908360e7c1d993070b7a199c334930b1d0a3a9c7658ec303ba023c22f802522c54c2e0a9809108aa4c26041875511021fe4237530782a64c1c7428ea71d960774047845f23a14c1e0a9809108aa45347408ea3260b05ec0ee83aea6071bfc76a8ea51d06024422a817b03ba020c1d787550eae1d642de8881110621cc33387a90f2e1e343348291043e06f411a85a125254c06381855318ed4bfe1348ea4a5fb379c12f92a1846e4a8297dc3e125f3131407452f78a3209c497b8728a3df47bc97c82771d714be619982711d3147be97c91ef04ee4b3a8f7d2f90a3203e407d87010dfe117c97d846504ee4a8c8f78eb2a5f7146497c87090e021c1c37f92fb082a106420d839f0766113c02e8277229a4a8a97dc2771d65447688e8082a5f30ccc97c827125994be6199851901f203ec38086ff08be4bdc23282711d2a4ba48f7c415010a007c20d91eea5ef146438086ff25ea105420c841b073e45341388e96a29b02448a652f584e23a52979d17100954bc626280dc925b0ccc37f87030c4a24b2977cee7099a38d2976cded22463b72975cdef22463b7a96dd2db1db54a8e75c8eb51bc6146495152e99d32377c74b851922463a52973ce351d7a027c1998102a5cb3b4c72e91dd08ae046c90152e39c4e38ac970d2af257d49f638b927ca5bf4b2474752dd8ebe020a96dc7171dad4b66773851921e94b5e76987171d9d4b5671a845d1c554b4e26283eca5a31ca422e8e9ca1eb1c0437f90f4a59f1c0437f8eb11d7242ac28c8eb2a59b1ca428c8e98a597133406e523ba596040c04f923aa597499419992baa5934aec74e52c788361052962c03d00e54b0e0bc823b04314b061d98418a44b49049128e4ea57f189420252bd8e2e3b6a95dc7171d314ae626292b7813e03724f3c11b13cd4ad610f821d0e26146c003818303024ace07e92b186c2417a957c3330012002c08183fd043d4ab617780daa5571c5c75452a983e24742953d0ab1dad47768ee8ed308b23b6a952c75501054a8e8918eb2a5430e2c1998ae0a53f046c11b89b0a53b020c8fa875511021ea493c8e8f046639ba94dc175075d4a6671e929782f60eba8cac7010dfe116c22f9194a52b3aac2ef8ea2a33b1c0437f845b08be3acc1d6d0ab1d610cd68ce8ed6865f18946478405065e0cd438883aca5270bdc948c2f320bd442e3128c8e875f442c0df43ad875a0ebc82f52738e021bfc22e846124e54a3e444886b90d61a8a946c08f223d1d4603287510f2149d61b59274a5171c043818c0706de318a944c1d70046011a943c33306e54a160239283a2e21eb28b0d161009d4a061d883eca4ff02340ee911ea4fb189476b51db803e00846ee91db1bf949ee01280488e4f1c0437f8726a4f30e2c14a527785de3aca88fd19110421e440de80070006447a8c8c7470eda46428bcd179221143de23190f6a22b44540e052758e021c0c1b48bf4a4e7397c8558e5ca4e31c5c74e526f90ae1f2a89fc083227e059a936ce9f05ea38923aec75d04321e76410879ca4cb4994727424d830e0932935c7dd07c149a626d85faa4cf135c074526586663a72931c15124c51f8e3e787e2a4c70dcc07e87cd24c3)))) (q (q (ReplayFast.packedGroup 6 0x1fe4199854f0dfe1c0c1c1817b043e0fe410e83a904d61714333866908e23b1c23b8c6e9d8f47c471645c58b7a0ebc0ee81e525290ea676991b91c6908760a885c4830705f40a880830eb221cc3ee875711061e5c3b783330a2e153c3808ec7030215c426283e10f2e1dbc004800b075203f410c836120c5060619981510a36189410f821d000e060c0c0871325653b1e8c58ec704ea3b6a8c5d18b02fa0544041875910e61e347638e831d4a077492bc2ed2211493e2b98472a3173b1c1358eda9d8f05f40a880830eb221cc3ee875711061e5c3b78517255e4ad20bec1510a2e1c0437f870302fa0fdc85584150832106c00c83b3249e4bb41368271045e09941188ec721ea3a047518ebf08ae0774012920323164c0a763c46108a63b1c9759293004a495c03452ed8e020fdc1b180f10e121ca423084531d3a3a5c891906d1bbe05041358e550736046c746838b13f5493e3808571098a1bfc20c83b3073e42ac927826d04e2099404187550eb22204439873f0fba4a4c1f093071d01493e38086ff08320e7c1fb872923b24ad20bec1510a2e1c0473f924f02fa11848ee845708ba4b448dc8ed504da4b548368b5305ea397c93f82651d4905f60a885170e02020c3ac88730fba1da40be826d1d2a4bb495cce93237205fc711417da49e0544041875910e61da428b870125ee099497f838302fa3b248dc92f51c5505f628b815101061d6443987690706146c0be43838e023a048dc8e2102ff4ae42b8417d81061d6443987690eaa22043d483630e021aec35786ff0e0615c4262930723720c3498581dd261e08bc118828d05220e0c917864f075e05f40bf530f8eb221cc3c6801902ea06fc986c5bd07dd4c2e93680e11c494c1e3ac88730f1a1d5444087a90dfe1c0c75181dd260608c4117801502ea06f417482f501ce38a2981c701051a0a441c5866f1cba41b476552ff82a2020c3ac88730f1a1f741ee92ff1d06172475281dd037e070400582e905ea0fa47159301898a03b297fc0830eb221cc3ee92eca5ef0544041875910e61f743808e951cf24bdc74991b925ea388a97bc701074e17448dbd1b707d1493e28b8e7f06c61c0435d86af0dfe1c0c74e8edb04da3a2c97b91dd08a20fec8dc8edf061a38d4836922f013e0bd47338bf901f2493a97bce9d04da3a2c0a8870101061d6443987dd25da3b4c8dc8e3525eb15c404f82f5098a085a976c3a7256b1c048db83e0a553099474e4e7f84ea05441358e7f23de46e41388e791d1a388c951c1dd25230bd488f51efa3de49c622c92f49cff0544041875910e61f7473f91ef243b1c042b884c502a246e41388e790b8a388a8f7c2711d2539fe3808571098a4bd4496c3a707c1171604f856185ea085a28bc7010d6e1abc37f87030a2e1714773856121563b3c8f792711d8a3ae449680fb04d23aa4139815d243a3a1c2fd85d114e124b67738e7f08c205ec13485d1125a0eba762d27102a20ccc7625271810a02449764ec59dce1bfc38090ab1d9e118404187550eb22204439874b0fba1e3493892911d523b148e88edd22463b646f651d18e0e1bfc38184650cde1a4432c8c9e9d8b020c3ac88730fba1d5c441879723a20f8c0e881e900160e8473a82191d8a0614021823103614a4637f870121563b9c767846101061d6443987dd0f1a099c938cee71d9e1184743817b0ba2070c1f382e905ea13140768e30a3df145c2e28ee70dfe1c042b090ab1d9e118474c826d1d0e1744938826f1d7205448f752718b8a3a6404782651d5147be1368e870dfe1c048558ecf04ca4744496c1dd1d51158628b85c51dce3b5c2b0808f1d5209a475c8265125a3a628e4ce871dce1adc35786ff0e063b3c8dfc5fb0b97174464c45618a2e17147738ed708ba172c75c826f1d3218942b08e7f84e63a1a2b0c5170b8a3b9c1378e9901e21bfc38182691d5205740ee87230ac229ca2e5c5170b8a3b9c22e815101061d5c441876f0f2e172c1368e990c4a0ccc95a45cb8a2e1714773845d02a2020c3ab88830f2e3a1c2e58e990c4a0ccc0bd821e8b97171474385171dce11740a8851b04ca3aa40ee85cb0cd219bc76e847d083639fa748c62320bd39fe22e80830eae220c3f286510caa100400583ae8b9f0dbc32a81c08b97020c3ac88730f1a1d5444087a90dfe1c0c14a91f5070608c41178175075e06f42e785cb2521171628b91c90b8a39fc8df8e91010a024413992a29d23171428b91c91cfe46fc87b81530e021bfc04187550eb22204439874b0ff21f748f782731d3e4b3c7488ed9254547be1338e7ea37f054c13392ff04ce1c5c87b80830eb221cc3ee875511021fe43a586ff0e0242ac7698ead1d221c0437f92eb1db308dc96391ee9cff472428b92a91cfe023c0428091254609a497b4e7f8a2e47242e292a91d7a1c0437f841907660e7c85590f702a6020c3aa8759110221cc39f87dd237e09a49388ed90ba239ec73f8025259b07b402551bf8a2e3af496791bf1cf94aa638086ff08320e7c85590f702a64aa4041808501221c5c97552a98e2e1d6443987dd21ee3b4c2ae83e0a4e33af47588e81239e3a8a748c7010dfe15742a983e108da0e7c20d84168b8b3a442e2826d04e63a3a2e2c5171d223af487b81530b8a09bc13292cf1cfa3a7c2e8808f03ba47428a6c6ff0ca219548f280f91465) (q (ReplayFast.packedGroup 6 0xbc75e82770a2e00bc38085710ada103c0248573098a1bfc73e8eb108e242ac8dc8271028e3acc7138e8f14e20fec04f817b01ba1d943b5888110ae1df43cd816301f2087a207c02f081e09d475e845704e629c2207c46500921c0428b856d0ae615c4262802f0e0e1c0c2078ebd08ae29c4134869102ba279c8dc8aaf0cde42440a780fb1c42077453a50918cde115c92f4ebf8ff211ca557c0f11cf645bc712809f05e2085a4f3c4650e0e1a4435b86af0dfe3a0475185fb03ba19bc4f34a718092145c3808571098a00bc3caceb12372389c04f814f0ebf020c8bf80dc881f00bc13580490e021bfc13b8eb1081e42ac2288eb2881f012428b802f1cfa3ac474f81dd2372389c0a791608093145c3808571098a00bc207875f04ea3af4139846108e2051c04187550eb22204439873f0fba012400283e08ebf103c55783dd005e145c38086b70d5e1c0c3af8ebd0bf6118455887dd10e61d64041814701f610dc238815d0f2a41b472985d103ba29c23cac6af07ba1adc2fd87071d0a1a442e880f688e31c04238475f955e103c3af84590a2e1c0401780f10e121c1c13b82711d6a3a7c7598e8f224641b46f1825f02824a7c72c475f881e2abc28b87010ae213143af80830eaa1d6444088730e7e1f741f0839f000a0e9c831804b1d4a0774741475f805e145c380814704ee11c675a906d1cb1103e55787010a2e15b42b98571098a00bc229840f04ea3af41398e9f0cde11cc3fe880110e61f3c3ee875f07ce020c07d91d0881f114c55787010a2e15b42b98571098a00bc83a8ebd08e203ec0418795081d11c635783dd0d6e17ec2388ebea0eb114c13b82711d1e39f474f817b03ba41d41f0839f074e418c75950758dfe1f643f0888110421fe43c88473037e19a42de8666955f099c5574c9b8b7a326a557c02f0a2e09ac75e8461155e2ac43ee88730eb2020c0a3907504d2396283ac70120da09a475a4ab188c20f743808571098a2ac41cf83a720c617241f350638e024242558c46125692abe017826b1d7a2abc2e882691cf92abe28b87010ae213142b68573005e0f741358ebd155e103c23086af0d6e17ec5588ebe9d87099473c4ebf88c2479464dc3e720ea11ca207c46107ba1c0437f87550eb2220443987f90fba11b41f083e708360e7c20785c8955f00bc1ee826b1d7a118435786b70bf61c0428b856d0ae615c426283a707c21f643ee888110e61fe43ac8473155e2ac607d8082955f19a432a80f693cf2abc32c8ab08f2b1d6443987dd0eaa22043fc8701074e16fc1f085d1098a39ec2b5866f249d11c62e891d11cf503de38191e5193500be28b87010d761abc37f870306c600bc046808f010a024421b8181066603dc133920308e241b472f8e5d1ca646e4135830d1c3a399c3a1c2f50c4a2fe2238c3630a9e1aec35786ff0e063b548f88ec71d0a0c3417a826b17f2189476f40f78a2e00bc0468085012211c4047843703020ccc35b86af0e060f74133826b01ee4bac2fd91231d0a174463c44718e0237a48368dd881ef0f7438086b70d5e1bfc381826b0bf603dc8368e5f1cce394c31285ca81ef3b5476f862501ed10de3808e5720da3a9a0c0c70102fe41b41328e5482ff099474b417d8ede1e5c0c040f787ba1adc35786ff0e0646fc742402f8a2e1c0437f817d066605fc1fb90ab01ee10dc017826708ea09d4238865b21e911d622b827521e900be38086ff0a2e10641d990ab1d7e15b42b9841508360fdc109854f01e21c2438387031d02279c326826b1d4600bc9018ecb00ba08dc836825f1cba050408d89ac805f07740bd802500961cfc3a1888110e61e243ca87fd037e087c10c84750b4208d42ff802e93cf1bfc380841521560fdc07887090d6e1abc38190f50bf6115c9018ecb00ba41b423b92e5028245344fb443781ee145c0bf817d06661184229843704ea1f0638086ff08320ecc2b684150666084c1b187070e0609ac3e0912320da11dc12f839b13ce31f4571828318b9279e38480f102821c0c6f089e71cad1f067428ea71d860774012804b0e7e22043c49256886f1c0437f8517082a03c43848703086e4bac76f906d1cce05044f340f78e02145c0bf856d0ae615c426286ff08320ecc1cf8415083642ac0be815101061d543ac888110e61d2c3fc87dd0ed20f8475f802501ee0e0c1338ea308da480c11b806881ef05fc38086ff0a2e10641d990ab0ada105420d839f0ae213140be815101061d5444087f90eb221cc3ee83e11d7e00943ab88830e4a1d2c2b9817b001a03dc236920a82ff05f419981510a2e1c040bf85710ada13142b981830f823b248dc8e2b013e03743b2876b1102215c3be879b20c609d476d84571daa41b472f81670716099c75250639c563a0c0bd82f5043e447c32d81dd1db609ac75247c182fa05fc19983fb0f8111c61b187010dfe1c0c7658ea320da39741cd838b18d1060e380856d0ae605441ee845908a6477476a906d1cbe09ac13a8ea51d0607741c5804f233e059a0bfc17d02a2145c38080830eae1d6444188730ede1e5c3b4818308e2060476491b902fe38aa238c18302a2020c3ac88730ed2145c3808571098a0ea413a838308e2087476491b91c550ea63808571098a4adc1d444718e02145c2b685730ae213140be815101061d6443987690eae220c3cb87551102) (ReplayFast.packedGroup 6 0x21cc3b4886ba55620ee380857109c6131498540a184ee09d428b8701014205440a78aaf1d62028e8da8e268143145c23280a1009200bc38086ff01463ac473e90ab04e207747598e8f010605ec3ab85c51106199c3b787e50cd247d411882370466378c737803b00ee01cc20d81170806085408040a38146189e199920a8147119428b91bf01431934024802f0e021c1c37f87031d3e3a8c0a890ab04e23a9413a8e8d24ba39ec0bd8c8f0b8a020c3138667191a1d5c34a86d5110617f42e9876f1076040c44480a3014221aa28bc465009200bc38086b70d5e1c1c37f83dd20ea1a4428b8273036e17ec92f910b1cf6174464dc6511b2d145e23280490e0e41d4348802f0e02145c1369115249e05445578ebd0ae215b4337925f098a15cc64d524fa0ea145c136802f009211943838691222a1c0437f80830eaa1d5c44088830ff21f949278ebd1d1e19bc6f2846f258e3aca927d0750a2e09b4041875711061e5c3b7875511021fe439f802f009211943838691222a493c1999160a49f1c0474e866f08e61c5c2b9856d1d31145e23280490e0e41d434883dd005e1adc35785fb0a2e020c0a88ebd24be3a7a28bc3dd0d5e1adc2fd84650e0e1a4438087550eb22204439873f0fba1e3428b84c50ae248ec927925f8cde442a927c4c51d164bbc0ee804b000606f417480eca4773a7c9558eaca0eb09dc02482750e02467c0a88aaf0ae215b4262857320e9467e8cf80830eaa220439f91d124160ccc73e81dd009d482e01791e58e021c0c63a51d18092020c3ac88730fba1d5c441876f042600bc92e81030132002404f83e125f238928cfd19f237f09c48d3c0830eb221cc3c6875711061dbc3aa88810f521cfc01786ff1cf23a3c0ee9181009616f400080030cce040c0de866906ca0a528cfc04904e23a328b7ceb30c4a36728b0c02f0e021c0c0818c910002001c02582810431445638086ff0e0649747568c8f0ca23242885c7010dfe367432c8d98954f19bc0f68aa68093099c0244ecf8e2e3b1638086ff0e063b3c74c8ee721560ccc8858ed69d7f00bc7738e991d8a3b5c6f2c3a7257d2abe0a881531d710eb6440873f009d012613480488753000c0de432fa22a020a024c02f0e021bfc1d4804904d648a43ca83ac809301241d4802f0e020cbc75c8471028e09ac2b88795098a020c7588759237221cc7138769256d0cbe1d4802f0e021bfc381815304d63af4041875711061f943ca8eb121563acc132832f1d1d1e5675e8e7d0e021adc35786ff0e060f742e885fb1b2e323432882651b323a3c14d821516850ea6024802f0e021aec35786ff02a21e54557856d04d615cc6f28e71215646e418692d524ea0ea45a982f50cb6311a1d4c7011dbe0ea483687651cce22048b74e718e0200bc078870923ba3b2c891906d02824b945074de58e0200bc078870308c209949328c74955f1c0437f826b21ee3b9c230845d254e4b5a3cac151155e09ac041875910e61f743b4879515620e0c557804902a200bc13580830eb221cc3ee87690f2a2ac43aa88810efa1cfc380856d0ae615c4262854f0d761abc10e8ec720da37948dc830d1c3a49d40b34de59cba058c9448117023639c49238de48f2b1c042b884c50a2e0ea2391c17b191e040408182190c4e1c5405180a1256101268b087231cfa012401787010ae215b413584c50ae63af43ca87010d6e1abc37f83dd0a2e17442fd87d91b2e22043288ebea3171f6c8bfc8830fc91c8e391916188a6115c228826b21e91c8e0a88049005e1c0437f8571098a09ac04187570eb2220c439876f0f2e1f943ee87690a2e1c8c1d48383215646e410e92e304ca4bda391c7010ae21314135815101061d6443987dd0a2e1d5c44187e50f2e1dbc3aa88810ff21cfc2b685730dfe3a04769846d08361c8c20a8ec88e4700bc39192bf04ca3a4a024c465005e1c0437f804921222abc75c8e7d1d62054c8558eb304d63af404187550eae2204441873f0ede1f948b0917ea1231c0437f845508a20cd2557c26b21220544041875711061dbc3aa88810e7e0544017914d0666040c0008aaea29b4aa438b914ca303020c3aa88810e7e012c00183aea2ff4afc20751618dfe1c048558eb3005e1c24383839f000a00241d1804b01fe3abc0eb81171cde010c923844b07a945361328e98a1233a1c38b8e8a9d8700f403a4aaf83c2012a391c151000a4abc0258e9303ae09347384049805e1c0435b86af0dfe0f74229826b0bf6012475c8e7d1d7a054c2e880831b2e1d543ac8651110221cc3fc87dd08e6155428b404984d6114c01780f10e021aec35786ff02a2020c3ab8759110621cc3b787dd0a2e13143918419002e0994024923a8e471d6443987dd0eae220c3f283dd08a600bc39183e3155e17242e892bf1d852abe01787010e064aa4538c33318e91c8e1d392da8a2f0f741f083e7073e0e9c83185c91db5103e1328e8e80930c14077402f8a2e00bc024808d011e02442388269086d01262078273081e012401787010dfe3ac48558275245229c2207c40f00921c0428b854f155e42448a6872320da45848dc91a6a2df1df40b351618c9a05747408ea303ba46041ce88c28e471c0437f8e851d4e3b2c76381dd2156053c76a845d0e4609bc74b514d84d24246557864d009200bc38086ff1d6229c48559228955f))) (q (ReplayFast.packedGroup 6 0x11602287010d6e1abc37f870314de2a9432c82150c4a19445518b49215617ea080c049001203fc139815d036e11d401780f10e021adc35786ff04de39e40ee8aa50cb2194455185fb07ba1ca48de916d010628d48fa40ff84ee002623a80a1005e1c0437f883b051609b4041875711061dbc3cb87e50706145c55881011d7a3ac48558eb30c4a4afc20180090016106c07f821b022e08c411b80791bc5040641d87010dfe1c0c1998c8f02060404003809d013e045c10c8231046e08cc90189e725c61c5c3128ec523723b22558c5170706028441d847501061d5c44187e50eaa22043a5802f0e021bfc5588eb51d7a379475991231db2378a558c5170706028441d8475051609b4041875910e61f743ab88830fca1e5c3b7802f0e021bfc3818333191e040c0808009000e027408b8219046208dc11989e70e2e19648db8ebe93cf38646f78e77007e01ca28bc383014220ec23a8049051609b4041875511021ea40178e9d1d1e1c0437f8397070e07b48bb8cdc870709d4145c0a1107611d401787010dfe0a2c04187550eae1d64440888310e61ea43b787970fca1e3428b838313ce3ac473e8ebd2156077475991a5257e16f41d18aa7a0de3aba4f3c02f014220ec38086ff0e060ccc6478103000e086411b920313ce3a8474549e7814220ec0178333020602640ee9109234a0ba473480e725cd0e0e28b80a11076020c3aa88810e7e11d401787010dfe0e0c75a8eb11cfa3a3c85581dd1d66279c041875711061f9437f87030b7a0ebc0ba800b045e0ffc118841b23ea19a423e43838a2e028441d828b01061d644398769154e3a2c1c191be954f145c050883b0516020c3aa88810f5211d401781dd15622a9c64d8e698e021bfc38186590caa323c1b48294993711d40ee80830eaa220439f91b521e92ac628b828b005e3a7439483f725ee3b3a553c0830eaa22043d486ff0e060cbc1d782e902ea49d411782310519145e050883b0516020c3ac88730f1a1d5c44187970ede1d54440873f08ea0f7428b8aa7066639f475e81dd0ba24692553c6af0d6e17ec024802f0e021bfc3818c8f020604046468007013a045c32c82191c324a4c1188237008229c60398dee8a2f1abc14586b707ba17ec050883b08ea00bc38086ff0e06145c73e8e8f1d7a07742e88d97075e05d43288723845e08c48fa451781420a2c41d80830eb221cc3ee85171d162ac48df4517805e028414586af0d6e0f742fd883b01061d64439878d0eaa22043d484750dfe1c0c0ee8a710a2e19a48fa8295046249d411782e902ea06f228bc6af0d6e0f742fd802f0e021bfc28b85d11936442a28bc02f0092028439180830eae220c3f2875511021cfc380929320d63b6c1d3851694e30f7438087031d3a481c2e8836f19191c8e35786b707ba17ec38087070dfe3a143488edf0ba2326c6cc428b814220ec23a8049233e1c8c041875511021cfc1458eb11cfa07740bd85c513cf41bc9118eae8517020c3ab88830f2e1dbc23a8049005e0ccc0818101000e045c10c8231046e08cc145888581061d64439878d0eaa22043d486ff03ba44242e2836b110921ae1388e8e907705440a38471155d0a2e6ee828b1cd11c8e23a82711d1e05448d3451787fe106c23e44758142012401787010dfe3a9c23a85171d5a09cc0ae8e7b0e46028c1378e8d0c4a0784552472384e639ec75687010d6e1abc38386ff0e060f742e885fb1b2e32348d882130c4a08547528b432246097a28bc27708eb01240178e9f02a2145c75680830eae1d6444188730ede1e5c3f2876908ea3a8c051872304da4b8474647239d3e3ab40a8886b1cf511d60248e9f02a2145c041875910e61f74391826d08e91c8e7568ab12475145e13a80491d3e054401787010dfe1c0c73d80830eae1d6444188730ede1e5c3b485171d46028c138883b1d1a49743918ea88a2f012474f815104e211d68e88e8c814300bc38086bb0d5e1bfc38180a108a6115c228909121ea11d413b89e7215646e47598e830a2e39fa4f3c45708a6114487a9091005e1c043818eb11d9209c453892ec8a2f0c34715833305ea2fd2051c7010dfe46b2050c465009200bc380870701421a4405181b702ba2a9c28b80490142028c13981b702ba279c8d886ff0e0242ac752802f1923189468c40a388ca012438380a10d22145c01787010e0641d4051826d22de0544041875910e61da488a866f0e2e324476283332571445605080a304da00bc28b846500921c1c348907522de0544041875711061e5c3b7875511021cfc0789160814741d423280490e0e02843488517005e1c0488a920b02a2053c0518aaea417028483a846500921c1c3488517005e1bfc381920b1d7a39f48b7866f24be07742de91f5075e0aee11882baa4170284041875910e61da43aa88810f5241d423280490e0e1a4428b802f0e021c0c905866f0e2e32441b4829503ba0e0c743520b8142020c3aa88810e7e145c83a90f51d1607748dac04b01061d5c44187e50ede00bc00e80050002000c00f83ff01fe46d46f7841b022e08c403d516f8e021bfc75e8eb11d1e19bc855916ea2c33a749329160a37f1c5c74351b581061d64439878d005e077488181bd05d249d288ac6b70d5e3b4c2fd925ea0eb1194024870701421a4428b802f1d3e3a8c756911502a209b40418e7b0eb2) (q (ReplayFast.packedGroup 6 0x52c0178e3720da1a441b880f68b8b17440048e3f03ba023c0c1c2ed065d03fe8b981be814309d40c1817f0e021c0c44291052272045408b80a704e202840aa814b1c4a37c47118e1d0042457c6ea823724b102860bf8183110a441420787010e060454053809901fe15c426285c51c423a0c06e87650ed6220442b873f0eb6028404145c58e0205fc0c18885220a103c3818115002e171439381dd07de3242393c3ef1d45171638080ff0ae213140bf8183110a44142078703022a029c13880990b7a1c9c0ee8b49234a05ec3c885c510421d1c3b680a11c560bd407140a18d761abc186817f24821c0422883fb01421ca4836839a8e4f05fc9368e25252a079488f40ff82fe060c442840f0e021c0c08a801701fe39ec74091db1d0e0fbc39385df01063a243aa81f1226503fe0bf8183110a441420787010e0604541388099002e03fc0ee8b4919220fbc57492911c5532469488e2895d305ec2de85c5234a116c3c88e3110420bd48c840ff82fe3a8c9368e2501fe085c57484c507e92d4e9518e2896934a447114ae99d1a03fc0bd85c4910b00243808e3f1c8a38ec04781dd110a15c42718e1b02aa4a42442c00904e238f40bd8e3f011e00bc72591951109060e13a8183049b441435d86af04992ac674192a31c552a9e00487010d5e1ae40aa814b005e38742b8856d0fab161c277440f811a023c8728ec0875b1c043818115014e3a346ff91211cf1060e0048e4704ea0e9c22c817f001238fc0478e3b03ba060c3808571098a0f841d687d88307002471d81dd04e238f40bd8459011e1bfc0178083075e1d543ac85bd110221cc33387a90f1a19a414a836b037902860508e851c1e4484753417f8012490438086ff0e0609ac0bf8e411d7a045400b81830c4a0bde20c8eb28307103c0bfc26700121c0437f870302fe060c85581d78832391400b8114830705fc13592410e021c0c0c19105022a005c04c826503ae15c426285170faa18947418ec91c5605ec17a82f701bd1f568828e951c46055417945179c6a3a747458ed302aa0bd40bd8a3505ef1dac42b878f261a070a0ebc265001200bc0eb833505e71c04381811501324414920845d0c4a39e471182f501b61dac42b875b010602340428e5522be377a0ebc009005e1c043818115013244147738a3521ee1dac42b875b0a2e020a0c1c26514dd05fe13580090e021bfc0bf8571098a060c1fb84150832106c00b839f0766439c7218e4f1c761734012846107d21f643ed87e11102220c41087d50e4a1e441e58265001249042cf8e3d02f64694904800d03ca075c17b82f309122ba20c1c70102fe15c4262826b0d761abc0c19105049b0c34381891106de249a0c1c3dd23ba00247278e3b1c8e29bc2e883a7049a0fa471c87e102ee075c4108791037d05fe13580090e021bfc0c18419002e439c0bf418384d60f7492091dd03060994964927d0e021c0c08a8099220a00240178e3525de3a2c17a82170a2f0234042851694df002491243358e2e0cd251ace350c4e3a2a4f3ce0b004243fa41dc1551c6a38ac3e0c6251c45189e17a80da8a2f399c8af8dee85173a742e88e78830700240bfce4f0e2e392a050c009011a02140488e611bd2457c724404987c201168a7873e805f05540ac8e31220a392a004c7010dfe00bc004808f012201140248ec11d4e448c9168277036e09bc6488e8c809309a4022c17f0142011475e802f0012023c04280910092378c8918eb30c4a475a0c0ce7d1d7a1c0435b86af0dfe17ec75885d11b2d05fe31380a18012023c0488045011a028421b923a8143103c004808d01220604022914c80931c0435b86af0dfe1c0c7538eb51dbe05fc1998c8f0c4a196476a8c8d2156099c2fd404584d60024047802f1d3e1f0413a924c801300bc02480090142060c0db827302ba04042308b5304de4b440ee8044830709dc05040ff9d4a116c75440a18012012401787010dfe1c0c07f818321ee040414580a10666323c32d8ee720da0e6c733838b18c50286004818321ee028438086ff24523af475c90ab08c239c20c1c2750a2e03fc00480810e02060c41d919d1cfa3ae475881dd0ae2138c2628e27013e03743b2876b1102215c39f878f008e469401285bd154d20ee01780490fcb49343e0c3970e51060e3f2851701fe0024050802f01e21c24380845908be060c75c8eb308e241b489181411bc6046c50741838012117c22c80a1009200bc199883b0f82060a41dc2130e021c1c3818ed72246097c6f6823715d51f9607f8009014200bc38086bb0d5e1bfc3818eb504ea0ccc74287e51d9642ac76a845b1d8e47c417a830d17e91f9600482750142116422f8ed50f823b7228bc27500923a7c0508ea701fe002401787010d761abc28b8ea30146116c754906d23720e6c1868729a4ea4a2a28bc0090142012422c845f1d4a1f0475440ff80120284024802f0e021aec35786ff01fe43dc080828b0706118422e92d104da0cd48368e71073649cc85591b9061a3acc23ac38b25150cd638086ff06690e0e38086bb0d5e3af474e8ee704da41b41cd8e6707160c14945428b801243dc05087010dfe3b7c76e846108ba39c48558ed4820346bc75640ff801209c474780ff0e520fdc22d8e7f1d3103fe22f927125da3a62004c049005e11d400480ff036e09cc0ae810103da) (ReplayFast.packedGroup 6 0x28a4126c11b1bc505f68dc83dd244a093419a833323721c0437f870308ba1894647851902fa399444187570106021c0508dec849b0ccc8dc83dd0e021c0c73392d923c602844f7811b1bdd03de0d680f703af05d435d86af060a039c007829d00a103de35786b70bf606b437f870301ee3acc73e8eb11d7a1e542e88625075903de35786b70bf60ccc0eb8e831d923b6c2e880f7053e01620ebc3330d5e1adc2fd87090e021bfc381824d0ada15c426b859903ae0bdc3128c991b4a3a042e08e8885ef1abc35b85fb0e063a2c7698ee90b8e31e2126c333049a189438b91c8849b1abc35b85fb0e123b4c7738519049a075c2cb82f71dbd103e1768e8a875b326407c91e314650bde380870306661c5c64585791ccd0bce31291c8849b1c0438183330e2e323474585c71dd1075e103868b0c3506b600487010d6e1abc37f87031b7236fc6e28dcf066618946479071237217ec2e58dc282eb478c0b5405b80121c046dd8e951cf209ac74e845d02ea016c04192df237241b42b88e931d2e13141d3828b01160fa46ef87e100620154410907b03a21e448e18e6a80b7016c74a41759d2a09ac74e845d001236ec72a805b0106021c6ef80a18062478c02a829723d1016e74e845d0e021d6443987dd25be46e42b88e93098a0e9c14583e8805f00dc103805a801300bc13987010dfe1c0c0d69119005e0024050826f1c79028605080091c7e38ec0ee86ff0e0206b48558e4507ee05d4040807d005e0bcc0db85cd22e646920d6c02f04de1c0438181d7022a003c00a9105014200bc92082f3036e05742e2824d22be41dc51d8ddb035a0b3c17b8625046e379a17bc7010e06045404c9139022e4854050817500fa37fc1d68021148109360ba9241241e18949084175805e09341398174849b0bdc0174175849a1c0437f87032232093405086ff0e0242ac01780091c76391471f81dd02ea06dc23085d104de4a62126c02f04e600bc12682f785ee09a420742f7811e00bc0049244849b0934017924105e6196c0db42f384ee00ba126d241014200bc0eb826f04ee17140db80830eaa220439f83ad0c4a473c74141d7805e09bc13b8a6e814309a4017c0090e021bfc381802f1c82045400b82f7005e4904050817f9cfa028e1368e8f0c4a09d475e40a1801200bc5a88e410e021c0c08a80a71c0e44e408b817f081e486c74f91210e82220c3a680a102ae052475c8e5908e2457c6f1841f00cd02860bf802f1d3e00245a88e410e021c0c08a80a71c0e103c890873f11021d943aa80990106037422d84c50ae23ae2017c17f00121c0437f80a12156028c13a81d700fa02040a5802f0ae215b48318415154e13141cf841b220a38fc7228e4f1c6e16241f08e490fb241cc1c141d78dfe1c0485580090e06075c37f87010e06093488c82f2870719bc23742f380121c0471f8e1b1c9e023c23080830eb221cc3ee9063073e0f8426284cd0ae2392a126c009220a38fc727808f08c2020c3ac88730fba418c00b839f25f5028e37f8701014242ac0bf8009014601f4040802f0ae2418c55384c5073e0ecc8828e431c7e391471d802503ba012402540a382fe1bfc38080a121560fdc004824d01463914740808f220a2d4a126c17f01421bfc3808703223205d41fb80091c9e38fc71d85cd08c2023c0ee918082eb1bfc38090ab001209c483180170766439c7218e3f1c8a38ec71e8025011e0774025873f11021d543c48083234a114c2de85c71c92199c33f8e4c81434904050817504da29bc882883b014205d41368a6f0e021c0c08a8099002e05fc20791052482093417990f51d9238ac8ab875910e61da41c142f3814205d41368a6f0e021c0c08a80a70132005c0bf840f220a49042e2824d05e6020c22d845d07f611447738edf20da0e6c733838b12750bce920826d0f821d64439876905e618947498383a5a60372179c75910e61da43aa88810e7e38647698021008e03740f884c51dd217941f84175849a02840bf80090e121c043838175220a0bcc0aa814b005e389471a8e2b1c3a41b48af86911c5a112c6ea866f23350bce0bf80a1049a05d4207910505e62ac405142f3814205fc1268175220a1aec357830d24820bcc10985170202116c22e83fb08a20e0c76f4517887e08c43808703022a026489c8117081e441404187550eb22204439874b0e7e1da451a85170c4e476c0328ddd008e094490b462781061d64439878d0eaa22043d4874b046249040ee82912206193c93a83af03820fe4001817705ea01a470f82511ba9145e71286271cf50bce3808703022a026400b910505e6145a0bac0091c9e29bc71f8e471c8a38ec22e817502aa00bc8dc8e1a82eb0774047800924821bfc38180830eaa1d6444088730e7e1e343938e1b05ea0cbc0de864f02ea1c8a393c1dd011e002439380a5224237ca393c0092512011c71c801d004a061c00d83b11c850936050817f248209341368a6f220a103c41d8a6f0e021c0c08a80a707ba477439389e70e021c0c08a8099220a49043e080830eb221cc3b492f10ae11c9e53787010e06045404c910507ba4774920872701061d6443987690f82221431292ef01b922169658e988f831f0471a47279c563b5c266875e8b8b3a9474686251d5909360bf80a1049a0f7435786b70bf6477400487010e0e393c71d85d10b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2489347138a9e05443848701028215b42b88573098a1c4c7298e6724e637640448083043a1d6470e887323721f748e28e5c8e2705441c580930e4e377408d87128e4f0544389811b1bde117410e80831baa1d648f38873074e17443ee83e88e271c0437f871282fb016c1988727224a05f23a5c5171dcd1c9e1cd870902821c9c28b8e648e4f1c0437f870307161c9c28b8ded0e83046c50089e501422812393c7011dce37bc28c811b140104060048dbd1cf6395c0808ead0a2e3aa489281510e02378404380830eb221cc3ee8571098a087471291b9238d0cc613883308b9300c430980548663016c35d86af0e060cc47528e9506660c141cb8ee5070e2fba238c00900a6371219ace951d4a1c1c38192fc8663016c3808331066a41b423887270b924494380906d00b6002483887e48b930ccc02d81510e021c1c37f870304be172411b808915d62bc428c83fb1d0e020c0bd875c8e4f1c0483685cc88e31c048368470866b016c0a880090e021bfc381839b066a36e473c8e7b1ca60ccc1c5809318d2318c1fd851901063a1c3aa856d110215cc3be81650232046c6fe8ddd0072014a19ac05b07360cc419a872706661d04395c3870e551d0e1c58c5c8e83016c198833507361c9c1998e5707121cae3818c5c8e4f1c042b6857307361c0c7468e550716024c3f28c5d02a21aec35780f902ca1e0442b875b01060fec8f792330e4746e4186471382ca2814500878107f644da1d6c75b01050cd602d839b02a21bfc3818335075a0ccc2e687e50a3239941c5809318d20fec041875b10ae1f2c38945cd8a2e3aa21d6c05d08ca4ba43f243358e121c1c381825f02820cd419983ad0b9a146473292a11bd91736380870318c62bac1c582371bb10eb638087031cae3784754811b0a3227ba19ac7011d1a377c72a8e9902360e2c28c8a008663016c19883351cf20ccc8928e7b1cf23a1438487070e06097c2258ddd083e08dc572433580b60cc419a83ad224a1732389c2ed250d189e22891988b9b1c042b884c50a9e1c2438386ff0e06097c2258627066617347538de9046e2bc457583f915c917360a884510e26378404b8083043a1d646ea88730b9a479a389c3330e06107c5728237047646cc73646278e0215c426281511d1a377c74b808908a2020c90e87591d2621cc2e6c3a724d50eb60a883ad08e20ccc0bd85171dba1144754809701061d5c441876f0f2e086411891e921f2045c70a85cb813a03f2238c5171d310eb638487010e0e1c0c12f844b075a0ccc2e484711d4e3b7411b851915d517266f685178a321f92238c7010e06107c5728c81046e146475443ad8e021aec35787031bbe3a6474b8519083e32041b7830518490cd602d8331224a016c1cd87090e021aec3578707089605041d6856d0ae2166426b830d06690eb6383825f0e121c04381859708e20ccc1d6851913de32046458c6315d6018c0af8dd888e31c242cb8e8d1bbe395474c8e97083e0e2c2bc8cb8866305440048db91b8e36ec6de809708a20ccc0bd80830eae1d6c44188570ede1e5c3e58219046208dc1198dad1b6e00ec19890f91b5e01cc04e811701f90cc6199815100121c243808db506620e2c2b68571250e166417a84d71b610cd638487070e06112c0a0847106660bdc28b82f51d0a394c19a8ddc8a2f1c0c70e8e2d066a3752238ce971caa39e46ef8e23083e046c17a89de875b1c0c6f68e651dba0cd608d841f13d10cc6384859700121c0438190711b96371c6da857919150bde38086ff0e062fe45fa83f917e5016e132805a85e719648e0418186620cac389905e82fb00246e780f78e2e372a02fd1ed00d1016e35b86af0dfe1c0c02d826b244a05440a78aaf1d6639f47478ebd1c4e46e431285fb1d6206042e880fb1931016e35d86af00b60c34135922501ee05f402f8eb31cfa3af4713862505e2027c0048dbf07ba1c0437f870317f2311c07c92cf13c615c48f084c501c61dac42b878f22120a2e0e8805480bf1aec357830d0e021bfc381833300be3a0c7158edb02f6027c17a8bf90e2e196476b81c30ae21e4426288210eda038a02fc6bb0d5e0c3402f81d785da0a2a02fc3330e021bfc3818bf517f20fec28c87c10c4a0ff404f8e8b1dce05ec2b884c5043a038c3b5876910ae21cc395879b0ee2003410c80fd003a017c118811714e105f607b826b0d761abc02d830d0d6e1bfc2fd817d1d6639f47588ebd1c4e1744312920082fb1abc13586b70bf603dc91286bb00b60c34381833302fa3a0c7158edb0b920bd45fb417d81ee09ac91283330d761abc02d830d02fa075c38086af0e061ae42b6857109de161c0298033006247841cc921313b20dac4f2428b85de38820ebc0090dfe1c0c6dc8db10e86373a0bec33323ca14641798ee681ef09ac91286bb0d5e016c18680090e0236ec7478e951cf2388c74e809f05ea117407b92bb0ae2131410e80e30ed6215c3c7817d20da39540438ddf0062015483d81d11cd606b60bb81bc82fb00246dd87090d6e1abc3838e970116377c018817d088a41bc02a82070be505f6018807700ea0a5c92140f79d3a1c0435b86af0dfe1c0c74985fb05162fdc6228c5301430cc4195851b0e263a4202dc05b04d648940d681d700b609ac91280f723720f740d687010dfe05f47598e59259e3af431291e30142) (q (ReplayFast.packedGroup 6 0xfec1fe83350e021c0c08a8099014e103c7298e511bee0bd40bb802d037a00343978790881f1c043818115014e44e408b8155220a103c049838b2285103e73d8e031cda49b40bb912d01b50cd68828e1d1c4a387c0a580930716440c1188233087e388a17bd1390262045c8af910500121c046de8db123fe36b46d78155004e0bdc032874d11061d5c31380831b8e116c8368dca85ef00241188237087e36ea04dd105001236f48ef8db11b6a05541c592151b5e026c00491051b621c0489c811702c21dfc3c0887310ae1da43ad80dd0106131422d85711b95036e04d80da8577099c02d91050d761abc18680f105721c04381811504ca0aec170c00f00a505d60ba8728857700246e28dbb0c4a09ac6e740f781ee1ca2126c055043b00cc38487010e0648e20b1c38922d503de1fc80f705de058a0bac3f902c70bdc6004101806a41ea07bce211c3a0e241768c0080b7016c13680f704ea489207bc05b04da03dc7598e8f0202058c13a8ebd0c4a05d20fdcac1168e0c7457f416381ee016c0808e9f04da3a3c75987070dfe09d475e862502c639bc12e823303ce29220b1c009231e36fa080c00903f636fa07bc10102b6016c13686a70e021abc3838163049a0ccc15d80f703fe07dc37b839704ba0b8410e906d0d2a09d439586ff0e063aac2e28ead086e19ac64f42e18e063a942078e72843b1aec35382e106660cd410e87031cea103e1c3823315c10cd6754821d8a32087215dc10101ee0aec921816a8577058c1cb40f782c6040402d826d04ea00246de8dc50e021c1c6e780f720da1a44238424d80b609b40b1815100121c1c6dd8e8d1d2a09340e881f7072e09741c391250e02377c6ed8089246a2bfc1fd9102849b002402d826d1b7644ec02d826d02c63a340808387072e3a5438487010e0e377c1268e9d0e2e3a6483686911d2e112c337841f197907ee0fd8058843b1c043818c6319260c745bc410180b609b400487070dfe058c0808dbf1d663a7c74782751d7a18940ba8055006600d401891e104ba376c90989bc82eb3af41368e8f1d3e00246df87070dfe07fc0fb868f1d7639bc12e866d04662d5a080c1630736016c136800902ea37140808e5e82eb016c0b1839b02ea093410e82ba866306140d842bb82a20e6c1368e8d1d3a395422e809307160aec018805503a207fc0fb8e9b0cda4a7215dce550e121c0437f870302821d046ef424d84ea016a10ec33300a61c2438087070dfe1c0c019803123c200dc909844d13de27d41fc89e882eb09b400487031b7636f46da83330e85058e133805a8143452c10f405b82c6028402d8009043a36ca0b1c0a11c76391c02d8e411c7e490437f8703073638dc0a5838b012609340ba92251c9e1174041875511021ea40b1910324f208c4327929b045d05d67208e3b24821aec357817508b20fec722872308e905d6049814b057619a40b181748577024c0a580830eb6215c3e5875511021ea41c5927905260aec1388e3c8577077c72680091b6649043818215046e0dcc6358dd703761724633424d80b6028471f8e37012639041c5814b073638ec35d86af0dfe1c0c725919501061d543ac888110e61ea43c68305243e0bb493c8bef065e19a42e785bd0cce393a0bac6ff0cce09c42de929882c700246d981d303be38e483c8e4c8143016c0508163072e00240ba8dbe82c7028473e805b1d3e3acc72c81470126058c75e922901061d54440877d0f520e3c0ed82950cd219bc75a847f02fb15cc0b341658db2417a0b1ce9f1cb2024c0a3839b1cfa0e3c0ed824d1d72059404184591d62058c0bd886a82c705f4334816282cb024c3aa88810f520a540b2886a849b1c0437f870308b614648818c6319ba085443541638126051c0048dbf0e0215b42b891b90ae61314713809f01ba1d94440877d0f52058c1488117023608c48f48de282fb051c38086ff0cce16f42b891b9037e13147138791013e20843b680dc82cb1d64439878d0eaa22043be8093028e00246df870102fa15b42b99125049a05920bec6ff0cd20a1c33385bd2349028602d8009014205f46e2821d872e05d20bec33100b61c1c38080a1066a41b434886bb0d5e0e5c15d817d060a0e1c10e870318d60dbc606421d8ca248c20bec3970e0e1c0483686910d761abc3818e7b060a0bb40be922f06d2087217bc36905ed0aee0a886ff0e063ab47458edf08a2025c04187570eb2220c439876f0f2e1e3428d840f070e076c39682bb0379146e0048dcf02a23a74932817b043208c411b8def23d243e408b85cb1c310bce1798c548a2f146c82f447180121bfc3818dbb1b8e0ccc3129236866b0cc496d83350662016c35d86af0e96173428b8e87060a0e1c176817c81ef002407b433580b60e5a10ec65117f506060e9910282fb1ca428d8703030248c2050c05b07360cc40a88009014237147528edb1cbe0e2c95e8ed7224a3a9472f80930e121c0437f8de70282046c502856d0cb615cc8a04101866a00c423840a180b60e6c198810102fa1c4c10e83871cce394c35d86af0e0602848dc830d1c3a1ca491882f50a360606311818117dd02867338e530e021adc35786ff0e0617ec72e85d119b6319c0508ce6843b002410e91251b710876393912502a2024c22e80830eb221cc3ee80090e0215c4262821d1b6246e48e28dc28e4f) (ReplayFast.packedGroup 6 0x8cc0bc883e8bd705ec19982f51051103e2d5840e8bcf179c2f586c294e315248714a6f8a961c3a52fc3bd07761b0a050c333014129062a28444946b07848844a078e7e0132500c8170a39279e8c6821e905320a410f4895857a42a23dbc7b705b922460f0804e911f190431d46898d121c3a446c58902dd22262a4870e81fb0ccc0a880fc910b033c06b80a92151220e1d083e091031e043c9487b81d2005c1f6487390660f5a438c2e101cd023600f811b01191d8e5258336817b170c336865c80cb019405e87630e9d21be31f863a90832104884486d85620cda435c6690c3521a627183ec90cb1a14387485b80320f5242cc6c50e1d215e2e1866d214e06fa429c0bf0342006a426c3b107e9211e88d8747009d211626285bd07e9210e84981b4905320a43cc48418f1e1d6c191483fa376086a41ec7f908d920ee00a80af05c606d221fc23302f210fa41cc06525e61d3a419c3b7076a1b0a12cc03b04b2110c03b4047808e43a43a64831833e1e1c3cc482ba3ee1c62414d20522110cd601c8334861703a4373830486070c0c35a830a90431cc40e0424d82b20932275c4eb09d9207e2a690ae9037152c85848118e0642ca405c14924fd200622983e28feb412c50347f386b2410a3f7c87b10d91fae43d883c8fcb21ec40847dd90f620c23ecc8890fdd1e8e44487a28fa721cc420478790e61e1a3b1c8730ec51f3e44092a48f9b220442947c78fa61f1a3dcc7d30f711e9e3e987a68ef71f4c3bd47cb905620a23e0c82b10351efe415880a8f4b20ac3fa477990561de23cdc86510991e5e432883e8f2b21943f9479190ca20ca21bc895086d1e3644a88468f13225441c47818f9e216a3b7c7cf10891dae3e788008ed3208442c47659042210a3aec857103d1d6e42b87be8eb3215c3c0400d91060032382c8910e091d5e44787048eab223438246a390e21a8a392c86f0d4510de43486a2801b1c94006408d811a10da3a8c33302a20dca3a6c09f22b91d2e2a590948df31b7c37c47438d8a4222172c6c905c918e637f8638868f1c0c1a344bd8d8e12f2299c7010a6518ee37f863a8a6b1c0429a45378e0214da298c7010a61130e36384c2897f1b1c25f44bb8d8e12ea260c6c7098118f637f863c8c6f1bfc31b42e38d920b8a173c6c905cd1bde36286f68df71b1437d434d8e060d321a4c70306910d1638183448a731c0429c474187ee017a37ac6dd0de91cbe364909a8e5b0ee41f640098012373a395c0091b951ca60048dc88e4f00246e3472380123712389c0091b851a9e0048dc08c4f00246de4623801236ea2e7c0091b7117360048db68b9700246da45c9801236ba2e2c0091b59146e0048db288eb00246df44718012373219ac139066910fe851821a886f496c023440f8b52006a1fec6410e1d0dc643287a4866b01d4039905702d90bde324825c81470bb405142f3a3121e5a15dc09f029e0bc40ed91788573005c1f7424d8aba157c10b421d8b0e05b20ebc58702e505fe0ee928c82eb15b42b784990a6d058e41087cc8147054494380a32211044693087908137076c04d40f7829e036e178911e81471e3443987c88137078479140838aaa2ce202fc2690059016e3e787ea805b002435d86af0e0e1c0c02d80f1220a0aec1cb8307057200b46e28eb31d4a38ac93b838717de017c1368e95042a044412f915104b9017e35d86af00b6441418382bb072e1c0c0168e2b24ee3a94759838717de05540048dc501e20ae43808e83244209340418e5f22be44e408a8de7026202640448e0b00be45ac74a8e73040a09c47688eda810700b415d8ea524423a0c1cb86bb0d5e016c88283071c5649dc75983870e062fbc0aa80f10572024c02f8e95087e08c48c1865b04e23b6a02fd109042a43f2016c05b01e21aec3579105060e0ae402f80a300b600b48af805f1bc644e40988e07004e03c45a882bb1d3e00246df81170d761abc88283070d6e1c1c73e82f103b6020c04d8e8f087e494413882051d7a1a3c2f98ebb0cda0bca04dc089221208dc3a8408380be016c00480db1b7d017e016805b227204c48af80f10d761abc882830705720aec1cb870705ee1ca41fd83f9010609b412f805f013603dc0fb8ddb05de04463818acf06d22b3207bc05b057600b417b80db8e021c0c08a8055801e015204dc05b220a0aec07886bb0d5e0c1c15c808304da09d42e2405f8e0e09b412f87031c4a37c46ea8e23070e009c044823715c20dc402f408380b603c435d86af220a0c1c15c82bb072e00b417b915f0e121c1c0eb91ab02e900b602d80f10d761abc882830705720aec1cb811103a200b472c8e9f02fe0e3c0788b5102920ae4380870305e2301c5f783fb230608c410a843f1d1d00b608881d100b60aec04d80f10d761abc882830705720e5c39483fb005a09b40fb833521ce055407886bb0d5e441418382b9072e026405380db010639446fb838705de45aa041c15505de020a06dc1551cae39b470182ef02c500b602d86bb0d5e441418382bb072e044404d80f70059020e38180930716440c0418bef0eb208544398dff0ed2036a07bd10501e20ae407b821d0e121a9c38086bb0e0644e408a8015014e051417180710369093617881db14bd044602d82bb0136093402d409b8012026c6df402d8736441435d86af061a074407881110e52))) (q (ReplayFast.packedGroup 6 0x45ce157905ea2df17440df516d8a9a05128b5c5490981458624284a8a27305dc89c4887910e160a8afc5850a2615a28aec52d021d162e2c5870ea297452c10c5157804e05248ab808723d9455e091808700cd45462a58deca29b144428791438a921244260480b85ea202a2e9c6550ba54506323870ea273074c1d74f338e821c8a77ccf3308423be289bc43710e944ce36490668bf345fc3c545f58bf21ac42fa512d8a9237b2893cf4302923cfa891c6cd0e3144863248071089d0ffe1d383fea23f066c2dd40038016000c5fa51198a7e378a88ac15b21a1442e36f86f6a20b120c25450ff8c8a11ea87ec6e10ded43de2a0870ea1eb081c02c4bf382962fca874c5410289439623690e3a5e61ff2859c3b3082142c60a58389228542be1c381ef0529429e039906700ed146628c8102813f053c04f80e29d9f04cc039479f89360a261e086c2850b0554071427f8c4a05ec13f83af037e45f43c982850f02197213fc27f04361e7c8b38781227a0a2432e427f850209fc767865ca1031b2484050a38c6a426e1e08412a12b1d543cd8628a1231e6c40c50898e061c3a83dc6cf0de141d624890738dce1b0a838c59f0b69418e2a38596a0af12642988e2d09e5413624985890b2214cc5578e1a9cbf154c72f869d0d3218a488687189cbf154c72f8f86a09716dc34e84aaa0871b3437844a58d3a12942dc4faf86c23eba7f7c70d028204fc01c80769fd7102c2264fe98f4a20d27d7c0631f4b1d543ca842a9f2f1b9c2744e298b3e38a43144f878aa614727bfc59f105a1e343144f6f8c9201c412f4f63872e09ec33a48618fba21827b0d0971c993d7e0d2825a9e4f18947f54f23856e0dbc7574f1b817212aa783c3c7213102360a3808c9e0b1b7437b4ee99f4a0bc47f74ee79ebe0bc47b44ee58a06387a72cc36f1cb13b7e1e385b49dbb0f1c76dc6a31db31efc2544ed785521a5276ac64d0e353b4e05c81429da3150c27f8dec9d9f1da48aa412d8e0a1dec0964ecb8b3e16da764c48509553b1e2cf821507f218ba762c54f0a3d3b062eb86c29d7f1d5439c86729d77218c3aa4eb98eaa1e442da4eb5832e3932759d1f70e353abe1a981909d4b1d5439c867682333a9408c8f87023a3d8a752cea51f5d3ab62a9851e9d57126429b473b8e7612aa754c7ef1131373e6e7888a9d4f38842544ea59efe048c7b041198232046c7a64ea383ea0cc2750c6590e6a225c7484191842a1d8a0c7c18f03221b0a74fd04709f6154440a88250afd3a7622c83a707d2462c2024e9b8b0e15ba74cc45d23893a5e20984190a7e38e274ac45b0f9d3a4e1a1810c9d231b5438d4e8f8a8a3a3621a870e9d171a2c23e4e89802e39c482480ce9d0f3a1c79381e11fd13a1e0f781db03da3c6a742c6091a51224e44988749baf12646eb4c8d8a8e13fc2488c8c9d07167c2dc4e818cea39fe39c887c9cfb465c28f4e7b8c7a19042084e79807e034a73bd0ab215a190431c4e759e0e18947824e738086006a738c5a50dca1b0a179c28d05e60862737c1790466086a736c4610b820f8a735c66f052903be05680ee9cd313541f94e678292461c0704e658c5639861b182130689397e3e0889d10321e6c32886291cbb1a5c38c4e59842a19447fe4e5786ea0b141a2455f8abe196c38c4e558a9a01c40a24e5386c648fa728c9eb06b63182727c2ef1f2d39362ce85b69c97120c27b84aa9c93167432a85b70baa1e244164e438906390a723c57f1c8b1f2c44e4e4389ee48ac25588071131390630686f09c7f1ad41714e3d8a861c3a71dc543097538e624c853281af029c08640d181ae003c0684e378ca21c6a71ac493097538c631f870e9c5b0ee41f74e2b8d664322714c5b51c4f1f744254e25832642a21edc04107a90f461e8801307b5388e3aa87390cf1214642887a70fe538863df87569c3f1b7c8644e1d8aa615fa70dc53d092612f270cc19305cd3856402882f0b6a1a7425445258aba1492707c49309810cee1b4833a9c171c043874e07857e0b926dfc0711b7d380e15f82e29bff1b9c1834dfd85521a3a6fbc491097d37ce82d82489be31d546f7c79b0c5d37b624884bc9bd30af41724de78f1a1e826f1c6c90e1d3786114834a8c5b19443164ddf82d20e626eec5411bad376e3c687ec9bb320942be4dd7821214ca290c5530a41375640b8dcf900e12aa645c6c919153736154839c9b971dec3824dc9834a22526e3c3c50b69371606384c09b871e3486b4dc189fa12ac25480b9078a36fe0a2844f02b611942c14dbd892614c26ddc6a50e1d36e6355870e9b6f03241724db5817604b23bbc2a707390cf619e8e330eed36ce86b82b11c660cf26d8c229068936be15f83449b5b0a9c3484da585620cf265ec0c905cd32e643c884a99370a8c1cb4c9988d2109a649c15f025532462cf862e991b032425e4c8b8c861c3a640c4850a4531e622e87ce98c714fc29b4c558baa1e5c3924bfb882a10641d9908297f347f43ed4bf7812202140478f6e97eb0f8c022c04500952fce1c5837297df009404781f100952d5e2d1863696a70e2c5a8d15502c60dca5a4c547028900c6018807495d702b40864ae98c921132295c52b209919ae33585c10cb92b3605982bf02192ac624c853b0ace14c2557c0a702620432553c1af03620b04171483f811600ac21180689053) (q (ReplayFast.packedGroup 6 0x84c1fb8193030e006c0d3920f19c60d3c5c88ca114a1338e5bf8a4f194318b42cf860b1d990cee5c78b7d069e292c19d4c95863e234a110c22104ca006c01f8262904f01c4203821307ee48e464a8107104e48ec00d826f04ca098c0d383971942338c6df8351241d36fe90a8c6099c72ddc5c3834f1b7532865df8cc906362a6264ac53f20d1209e203923900e214fc380821307ee03c4083923b003609bc1328263007e069c021912108ee0e5c38786c5104e325492048278d8a209c5d04c95a41e0d441ab8a69063e31b2413d12108ca39540ad882719c60d446d291f11ca236fa413cc95194229cc72886cd1c82209c2c15241a41e2e0c1a78a4f06422e0291fce270c5d48ee0c3829b04c548e629f810920d341a42994e0b8ca218248284db99b7214ca096c12d1c1548de3df887f208546be8d78d2ca46b0fb42fd523381b2133a911c4f521911d8e4fa82b10ec5382e29f85330d56382a90bc65121dd385e27b8d0e93b70c4c4ed4e018176373a605c31d181537ae676830f18b136ce44d922a997348ac5e5424f8f36226c38d412d825a093c11192171c021c0429f83f7042603c4575826d04de09c438786ad0d4a0c343628cb906a20d7c9114cb9a41e37ac65c80bb190b36cc6424cb99c26381438b8e16849f03c410983f7044648c465c824e9b871954748424f849e486c6e18250997311dc1328cb8a46309bc3b04ce39b460c74671522f8b3e0d6c6f8412d825a088c078821307ee08944f8920f1b6632524f8c35106be27c2916cda306263132914c31d1add47c67198822a2af0d441af89f4a0af1cd443b90429dc327541aa8b7e9d9b389c2db4e63942e182450a4e5189fa34ba717c35f06ae2812708c2871c4537d643b86f09bd736cc4fa4dbba41e2efa128c9d306b62e3a0b7c15f025104b611192171bea04b4137847f01e248741098e5104a22e5a096c223242e37d4096853f080e1c0420d8dbb08fe485c700826f15d614bc380921d02de216491687010e1e415c1f685071c2237ac7668ee11c5e398c22f9156a0af1c0438786a904da13cc82b91f10d161a0c2f951f184c6061c0d991f1245148b627a84eb1bf548a6138868ea43b0a9c1cb5217801e0432706c3131229380605380d49bf713f427b8d129bf313dc4a54df5825a14fc227840707ad320e4b684fb12c509466d98928849f1d5486b879b1c66324419d8b8e830302ec454412d8a7e101c128824f086601bc09680f10e02084c1fb82310e1e088c112818113d636cc641418181e2084c19e921d030202ec6d989f0830309bc138826d01ae05bc70b8dfb1bf2384c7068e051c0237d42318159012e0e2c0c0433d84de0e5a112cb7b139e485c5ee412d849e017409682250679488618e89fe867b084c1fb833d244927ae1a8835f13d50cf613780f104260fdc1cb921d067a32e438292211b661dec6498c60867b48746428a2319920ac419e8c92a44b272c5bb8bbf242f167c1aa8df0844b042c112418d921a23e418b88f4825b093c02e80f104260fdc0c69217021609bc1cb921d0259488e4fc831313b148866d990d713ee1e34316521f86a236ca096c12d1b66483c4fa521d86a20d7c1ab89e4a42f0894086521586ae483e86b878d192104b61af80bb0259302e1898c0a997309c43484225844a006a0c6c24f0e02084c1fb818d021602b4059826f04e209b465c4dc3938a2dc45c883551b8532e638786910d8a1a94186839719710636127827103190cee19d8b7c9d2713f427b8bce831b3a4c3878691242a1a9435686c51d26084c1fb839b003606341128aeb061a32e690b8cb92436483c39a8877062e410c3048b6ca4370d6c1a789c299732e4c65c86091721485e27e920fa422483a90ac39702dd484e5be835513a548464eb83551701483e5f68beb1b87370c3164cb997262e3c821859f197218ba905c4fd1219439604890e4a14f1c0c85348538352214a050c151014103de0f080f69077029441d4e498bfe39222e9c6d50ba50cd6383833481b7078406d4e6b812e39aa8a9c09322a519ae230866a90af077c42b51798c8645e272fc6511cbd14660a985189fd714fc7f5504d8a86413283ac6c720e93a163008e84a40f05549564525891614926f2c4591bc9480e00f92588a6b150429a51dd8a7a4772890c54d224148062ff8e4ca3ff0dac8664dd78a82375a8fec04307a947d68f68076a3e3184c1f751ef814e03328f6c013082547a62e880028a6b042429a51e78212479629986c10695478e234857ca3c3066c12451df82d2418a8eec109232d091e82d8246a3b70b1418251d784f60e728e8c5052191473e36b8718a393185478251c78bfa1bda75ac6031d6947160c281cea3830bc48df4e7b9cf618e207fc2bf068d000e00180fea37f05dc0ea81bca37b05ec0e151bb869e23e2728ce51069e0d544ff51b9878e3a0a8dbc35f06c22b2a8dac0bb11f546c62a184bc92bf257c1e3896aa35f19543288d26a35b24cc8d5c31d11f52a061e38a80a34f35b41e38d4ea33f17fc3048d2a9073007c41c519d90c219d28cdc9b3078e26d28ccc1870361465e2498532a32b1b0c419918d8b4e006a828c6cd20a21c628c4c5df07dd20e60428838a30f14b42b651838c8216a42048636a2fb45f40cb8199135145f64cb819b133145062a39140a2f308a412e517786ae) (ReplayFast.packedGroup 6 0x1a541548a388f8b01bc8fa821307ee4bcc3e28a0524a233b49728b92a4a34b9c1ab920f146e35442a0810902860f1c29980b90eae120492852e7a5ce2faa502c7c500de4b848f691f504260fdc97a92fd25ca4ba450252e5a41e0d7457c92e5135d4bf64e292f78a821c960848724a5eb1f1403791f504260c741fb92e713a64ba62a0810925d14b9e9078359157626a4972c3c7192215040848143109614cc05c8807090212b23e2c06f25e6084c1fb92e70f8a32fc6768b931612167c1e38c910336389c2dc47c580de4b9c97991b704260fdc97287c525e14bce381826504e21a4423d853b10b14bc65ac92ef1aa11f161ad87c4a5cf01bc10992e707ee4bb41af8763160a32ec977c19b1be7018c6f9476386be1d8a976cab7171e4bae1b0920ea5cf01bc18e92e6a5d314cc1df8412a5cf0d6c1fb821325cb483c96f52e38bfa415a970c01708254b7e5638bb1253b0f1c83dc0630eae1e942144ebd97864a7466649e39d7a278a14dc60120f501be03792a104460a6a53fc31f14fd0a6e14d841304be004c03a52db84ba097c01d807499c71d5c3df8ce2a5b311942fe868ca5af16d482e9042a5ab1efc25752d3a3724b467f48428a59f15548fc44e98dca144427452cb8c02415a964c65921294b1e1e085aca57f32fc95ec30f185530061898c00a5772e1418b8b60a57303c471c49fd863a27f2513c4a1021614ca436c4f509f221b451349df8626277a436c49910d90cf6153833ca5571f6440292aa975f431c5d74d479aa213f46a352b7863a32ea70bc61123e135fe05d92b71c2e35fa95bc483249d4ad627c8d0ea567388425752b18906373a882c3c7220936fe4e483c71b7d4abe24192ad878e3a9a955c4af024e10a2954c4fd20ad4a9e38182c51ce14a962aa90d0a5470ee420952a18a824a7e08485330d56422294ec30f18692ab618d8aac904f0c3c6254439825a209c21c829b04bd4a6e32690949c5f0dac7174827825a209c1a586ad2111209e03788268867154c8fd41898b3e4732037c12d080e14fc8f2810b053601bc12e825f031210cc1a2929984ee1a42037c29b003601bc12f50958b3e4252932c6dd0bf5489637185faa4370d544e352138d8e42228f7c55d0a3946ee3048ba2a22f1b5c717c55d23f522d60af88b484a338bc1284e9f82b63a7a73cc6091a5d2abe00983b3155d089611291bb16e537162a483cf1b892abe8f784c094a32abc2ca422586ae0d4462e412d825a08942a680710446445c08a81431cf229426ecc8151bb148469308da2a2af0c7418f8a7ca0b30cac5c64ebd863a0c4c6014e558626301a6e0c4830fdd323e151826296fb126c00d4b71895e12a416d84a493eb03c464049ef8afe12ac0ad80b91ca927b63c6885c93d71b641b5871a93c72e1c18b8b6293b30c5c5b3472581a6050a0d3c1a717c11c560e585f4865b03c40a1432b890a15348348817102a201c4128dc0844b04b4855821307ee088c38a89e3044a27ac1af835113de167c242835106be18bc425884f0f821474834855d13e227b482c8c8f13f21b343f79265055e13d47cb89d8844b2dc477089f513c609c410983f7244a12142cf862f109e1e6c3e08c8116fa270c195832d0e4a194472f86cd1d7a08949088da58a8a21625bec35516e52dc64fa921b13c609c410983f7244a167c317884f0f8232045b880f916fa27125b8cb7116fb41a46d68477044927d65bc83551399278e8ab92128e2b1f1438a486d8dc613a23e2c2130ec70fdc9074715825a088c5be827104da42ac10983f710da1f14511848513ea0ac43b1836f21ae278c409851d0aba1c54513905f0dce166c2ce85fb14651f1610983f70f89323e2818c858dbe13a23e2cc7b01f236943e287c119023212436c12d04462df41098c8f1452358405d82b11116435c39b8e3305ba21b40cc836306d22a9464d8cdca52b0c4c623529383aa1752946c7bf10692df6111812d04260fdc91290d71026483c5be8bd513a603e4640528b890a13f48349265102d4a2618e8940a50f13f44c2527f8c0a41ea691c4fd1a4549f635e86b109d149e62fe9042a4ef195430290eea4eb02b4087527386d62daa606c3131819047e242884b109e201c3e0811ea4e30c5c5b4526d862e2db2935c6090ce9499640382d9095549869268d9ea4bf41a424284fd1ba9047e640811f0955069e0d39068a4bb1e7c20c525b86c6496607883469b97372c09752518f7e12b2927ce21095949368309068a48b0ab41a35243a12241a2920c849247f217c339523b8daa195438c5239a0d23462918c4f521a5487e2a990d0a3e31b742f84d298ca2196469450c58dee1bf436f8508a187194432c8be4a0d312147c34e51890a3e1c27e90c32085384624e86c29bdf121464090c5095136fe2cf923f0b6935f62ae8d7c994302941844c9f8cb24142539c04307ad209e20c8017021d0cee1908a5a844311dc5fd41a78b3e37bc40c412d880e14fc0968071104e48e4918822101e2041c19d807114e6294410983f70326061c00d81a7243e327a539c26500e2084c13181870036069c021921f224211945394c9fa41e0d5c6358ca114d129ce64f8c6914e60d5c3058e1099c713f4257433b880e14fc038833b0441294613282628443050c29984a104410cee91888272472101c078810700e2084c19d826504c6)))) (q (q (ReplayFast.packedGroup 6 0xc5c55b4087810e1edc03785291356272c4da83f714460d743aa879b1b76288444587dd2546167c0cd90950b6e19346108ed7144930862fe860d134237f491049ab8a52341c294808700de26aa519c64d0d2128663ee91c70b6d271601d807a93570fdc4d589c506be0fdc3aa879b1b7628643ab87a50e0a1e9c0cd9095031219342fe8a3300c61e1e213824b08ca1e1a519d2a31a663b5c69b4a19a5460fdc59b8b31212a1b74308864d213617c24e2cabd174e2f0c1b08063212a1d5c32686590f4a2ef42138611219526ae5cb835f0e0a1d5c3d387a5138a286472b89ab143f0c4c6104a1986be1d5c3d287050f4e277c4d5c063084e11940cd90950312092c32689aa93bf0c7465949c5863a2bec72b831315a926ae2fe878784f61a4a294c0870f6e4a8c0378787138a14a4436ca1b137a0d740cd83c710da28dc3ab888b0f7e1f742dc869d0b3a12a451984f50de921b63ab888b21321efc3ee86010b7228cc34e886d095114a603780870f6e1e1c4e283f713be2714951852906ba26aa4fec2af02c926ae1fb8ad30eaa1e6c95183f7143e42546dd84130c9a28641e08e168a531c0c1fb89b31382466c704835710b226bc2948e57190a0d2c1a489ab112e1afc1b186d90e36193432c8e171375277e3db8db506ba27f472b8ad313bd27f61ae8ad313f936d63db831d135e395c3554c858b3e20bc42491b920e218a48be85fd0c9a37f24e2c9a913a627241fb8e1307ee274c4e289d70e06321442c85fd0a520d2c6a7c6b50ded27164e483c70b3e2b4c1ac89c5190a17f43068999055237f434a864d08ca18a46ed8424990b27241e3859f1b7e16d411e92d095a70f1c3ab888b241e1e943ee8429047646e23dbc54123cd1e1e03780870f0e2e8495183f715a602ec1af92a307ee2c9c94e87031aa21edc36282c50dc2104c144c3bf05112c9e5938b59078e1d5c3df84af095a13d42408483190a2cf2569c0bb06be1fdc94e87b71cae4ada3fbc0bb06be2c9c1e3875706261efc56d84af095a13d427c84811f2e2cf23c3c787010e01bc56947f181760d7c21487f10fee201c3bd84ad1b6a1204078853295a702ec1af83f715a63e147098d4ea3eb185c37b4d4f8eaa1e6c3ab87bf0e0a1ee495183f71b76066c84a818905ba19342fe86a1055e12ac27a84130dfa0f046a78c2b0dca17c2887d1c703113e161af83f71c261d543cd92a307ee2ca484a8dbb0c9a2c9476bd09b1c2d2b4e1af87050f7202ec3ab87bf07ee2b4c76ac19b03120b743508e5b8dde12aa569c35f0626396c72b8e1315a5396e1af8e13063a2be2709c3c71c1136ee2d086590c511e1e04392a300de0fdc3c38dbb0a520d241a583630d7e0b142cf8b95078e38241b091b715661b64709864d0cb2385c5624e098b3e1d5c44590950f4a1f74326842525b216d26ddc78700de1c0c50283f70eae1e9442c8bb515960f1c0318428940b21648db47c58c221bda3c3c08700de0c9c1fb8a050a7614a41a483630f8a167c5ca83c70f0e0d8456186cd1b7613f421292ab25ae119444b8db98bfa35fe76a868c8f0f1e1c90747c5864e35fc3e24a05810e01bc19383f7140a36e484486ad068a167c1b18b95078e1e1c1b086cd1b7610a4212812508ca3824709d10f0e353826326869107260f4472d4dbb8d9a1fc43f687dd209e16d438d85fd0c1a19346fe8a389b730fdc50283271aff2e543c3883186c20d6c55b4787878e167c3ab888b0f4a1f7421491b90b6a018c030817925861834418419f8f0e067a502ca050f8b48bc9764725a5c247b48fa87248a4f1b148444127821236e2043c06f25c247b48fa8087024e2e5c29392f71445149e10983f7254226d41ae920e824f021c03782130f8a0d7c09385268f8b0fdc0378213010e0482293cb3325de34d2090cabd06c236ea043c06f04260fdc3e28087254204842938a3713a626f450d835d03360f1c3ab875521321efc3c885fd16e2351e27a86fc8a4f4a842938c91241e212c427835d0fba1e944d9919b237241c4212917d0bfa119476b4ce38fba46e2293c9c913520f1c648884b109e1f743d291b90852090c90741218f8a4a84043806f04da084c95183f70242274c4de8a1b06ba066c1e387050eae42643d387a50bfa0914212827b08ca1a52090c21307ee048429385290a823814907835d0d570c4c4d54527a1121aac35286a90a6604249078c9106ba212c8cd87dd20e217f430085f71375048610981210a8236fc2fe860113a209c42fa4121a1121aac35286a90a6604246df85fd0c0217dc4e840878f8a01bc97091ed04261c0c08b80d5010e048409380bb06be4a8c38192f110b214ec29385291c0a1edc1e387570f7e12bc27a8c851afd1ede5938c2903361d8e15787b6824f084c3b1412187ee49441fb920f07ee0d848db8abb10b232441e3853b0a52212c4278ac3100e1e9421484250242049c7c28575095d021e10983f725be4b9c05d835f23ea09b495180870a7614a46a383c7062638146718c4c9c0b0b141ba83469a8f1bac6a39057062618046148d4b16a30dd41a1c6e523b5021e1af837f064e42243558e091c263744299870508be03c41a1877b02523814189814d010e2d42973c35f0426483a972c19b23714b7e5029251958e0d8496f4a05a5d62aec1e38c911096213c3ee87a520e210942fe860d08ca) (q (ReplayFast.packedGroup 6 0x48841bf89e0831f063c243835f00de01841fb848903361e1c0cd835f0c8a34dc2cf888b212a286432c86dd1a6512261af864707ee2cdc86389da831f121c030806f06be1c34322870b07ee12240cd818f0f0f018c3aa909503120dc43ca864d0bfa1e1a0c7ca270336277c50f83f71cae063c1098d331922180442587dd1c9912263238b0c890f01845cb4129863a0482093c2131921018603786452546191c1fb852700c2049c43689d2824f1914323925101760d7c093819b02521d543ab888b0f221efc39b82dd0d3e1a842db84ab0bfa13d437786fd1aa104a61af929c824f0d7c05d87f7164d01861fb812700c20d74569806f0c8e191429381290c8a22aa094c12700c201bc322870d07ee066c05d835d241e1d5c445818904261de43df87370bfa479476a82dd01e21a84156869b025212ac1a2815b09ea0d8c37e859523f615dc6a444258426395a030c12700de191c3228527090e1224030806f0c8e109486389c08a5f4b5441a442580de191c38586450e1a289c1fb8327084a0d5c4d7818f0d5510961e38755241e1e443ca91b9085210940ce92c30116492a030c489078e01bc0308126891301bc323864511c5121e32383f70a5e26c41e380618e1a0c9c1fb80bb06be1fc403083c70eaa483c3ab87910f7e46e425681952586121c244923c93ff0b1472b83750dc209b4182452f8c8a191c59289b30cb20d7c84a412780de0fdc093852f078e2b4c3db8c91047a08e496947b7878e212c42787dd0f4a46e412184288a5f19145ca418f8dca1c0c7028e570a5e47b40c792a70035049e093806e8e4b155438c45278e1a1c92093c647157104861898ace810f066c3b1406f8242049c043853f00de0fdc29384770b264a7c27a89b51446272c1ae819b0b3e1d8c41687910f1a21f46dd86291442193434685fd0c22410c5124527810e14fc29383f7010e14fc09381211b661edc29f929f13c328944ff8313063e278450989a08f6f0fdc043853f024e04846d9922907ee049c09080870a7e36cc18e830f144a35a461a81091bae1edc2cf82c51ab6084c51b862e9b672efc4e58bbb0212375c3db8533176e084c3608c91146f0d1c3cd83631b650486043853f0e06216409049dba5922cc2090c06f024e276c090835f161a341c1fb8a37199a36fe0cd8dbe946f0c4c9078213194e395c6094a1386ea2826154839682430fdc0378087024e14fc4ed8b8721120484356821306ee0d124edcb97063a342a4cec6e5061105be17784ce824f05bc043853f00de1c0c093899d253e466c4ed8a1306ba066c51b847707ee167c3b1882d0f1a18a4326868d0d220a8450486111b76280a8cdc37f08ee05ac2cb49d19b7618a44e88de78c9a1844346499d824e05bc043853f00de1c0c4ce8de7253e28de42c8a369bcf14fc94f853f13b6284c1ae819b0a4e0fdc5048dbfa12a062432685fd05421a3a509c70310b227024edc70310b2275a4cec12702de021c29f806f0e06276c50981091bae21642998d8b16b22fac6d186c10dae15541ae899c93b7049c0b780870a7e01bc38183f713b604246eb87b710b214cc10986c119220d1c3cd8363113648545f0922b179d276e1fb89db06ae379c6df4a2d8b3e17f430885b7145a20b43c68dba9bcf066c1ab81890bfa0c3c50b90fd13b936fe4e090950cb2431c4dd49db93ae26a41ac90950cb2431c4e8499d868e234e1b191fa824f05bc04381270a7e4a7c509412791a6049c0b780870a7e01bc94f853f133a0d744d790890d4a1f14355499d87ee36fc4ed90950c9a26c40cd81890bfa18346fe899c9b7f0fdc90782131cae27ea469c31d024f05bc043853f0e06049c4e347c59cae0dd470447638b3e3a0c2db83c50bfa113c346869500ba193413d86291bce092a0b7c08700de1f140b780bb06be14fc8cd88d3245e066c293876318b1234e29f88d30a4e36fc676522f8e0621645ac48d38636264c41888d2a337466c8f3c313123d466e29f831d1b7e32b276bc2a90d2105be03780870f8a02ec1af853f1dae05bc4458737100e432c0cd818905ba17f435082af095613d437e8c1ea197149c58d509b88ee165a0b7c0bb06be0fdc907888b04261cdc4038e5702de2bdc0cd818905ba17f435084ab09ea1bf4658416f86be1c143bd888b100e1cdc84a864d017614fc84d819b03120b742fe86a10d1a12ac23b84f50dfa34940b792b91bf5426e58d8831063628fa76bc06f010e1f1405d835f1dae222c39b880706263b545684fe985420e7276bc3f700de021c3e280bb06be483c44582130e6e201c72b8ed69f0b222c39b88071daf3b5418e8af68f8b1f145d04db5a4e62e3a418c6e123e91f161fb87c5106214fc3818db510b22e92709c527110d36d66da8ddb86c22ae26dac3f7212a19345c18b5f1b6a0a8427e869108ee2e726dad057063217f46fe8a52990b11dc2c9483186b614fc84a888b10f220c46da90c71749221e32c8be690631934443927108ee164c34684f524f11f163e2853f0e060fdc6ed88310e1e395c1ba8c849c1309b48ed4ddba41e084c72b8b829b7f395c1ba9089190b09b435291da8f8b0fdc642835b212a36d437287c5174936d632c8b9e990b0d6c29f90950c9a221c5ce84770b261a3427a92e2910f0d6c27e815f20ae4b644434c2188523fa42dc49ab88ca193434645299566) (ReplayFast.packedGroup 6 0xabc613400d80c200340958703109d0036030806f02561b1400683f705660cac50f8414865728bc51489d313be26f2159c06102561b144fa4251878e33ea095c06f04a20184159899302560b4e9448908856701bc4c980611212105419582a519290946037806105660fdc1698ba1067609446d1433b9a421b34834855309fa39443e088150bfa22744128719135615f2169cb4517aa367c6c8835d03361b3427e84c70eae1d5419d87bf0f220b4c5b884a5085f16bc82f433b968a2f546cf8d9106ba4aa2128c33b16b20d74930406f80de00340308703140a213c128412b82561052128c6c50e06105450f8251085e2162128c3f70b3e2734846859f0bfa185c8be8a2d0b6e20b412889b6939b273c4e6924313a1287e3819066940b01bc362806113eb422420a89ef8a9a10e24f0c3c7172904ae06a91df025526e61ab8ea6936f063c4db406f937201bc03085270a8a11dc2cb841917f6004c8538ecf0d5a2042093c12706950b563669057208621dc40284ab05aa167c94749b980de018420a8477025b04b421c912100e20ecc53982608fef22741d247118eae417c3df82d309550e9632c86d50e31069e2428ea680df003403090ab07ee0acc03781a70fee167c1d28485137241a428e8c810f0e03c41ae8e05212a435c6288711055e10da4dcc59f10321f043cd875719220d741098e5715be0abc36c86a2874b2d1c515835d03362b4c84a81891a8a193432c85fd074a15346cd90890d4a17c23fbc3f70d9a167c3fb8485090e10544dc835d031e4254907905f0bfa18343268213055e37f472b8a64937326e42a690890d4a1f141898ad88fef0fdc20a87f706ba063c84a85fd0c1a19346fe8a868fef26dc2a690890d4a1f143bcc31315ad1aa61e38e1486870dd40e58342834f0fdc3bc8bd917c2069c2cf848520d2154c10988170f82395c44e8b6f219a1b641b186a90fdd1de61fb8b9b173a121e242859f0d9a41a42a9881710321f043f7879b113a0ab46488e6121bd063e1ae877880df0acc006806121560fdc0378487031e1fdc5848ce513bf0d7492647f7890a1b342cf833b16020d747c282d320bd063e24283570b3e425490790d70426204c28e8c810e22063a243c48715fe33841ae819b0d9a167c7c2888b0fba0b4c2afc4a520bd121e85583f706ae0c745a3819b212a06243fb864d0cb217f46cd830f0bea072c625406f93be01bc5c98b8d0d9a41a42a984fd0f82205444e88250abe437c2bf857d012a42c2037c06f15962f841ac924c80df1214366806f1586167c1ac8df121ae417c1098813055a121a4efcbd117b22e2c56084fd06b2415c84a85fd0c02183418b864d17a6296438a8b6693b70d7456949b586b21d5a037d0690aa61f0444e806f0ead0ace03082b3054e1054195c439025a3dba159c00d00c20acc20a832b136a28c467282231ede0a9455649b580c20fdc21c812d1ede0a943fb90690f821d5c1ab8cb08fef338418d8aa886570cac21c812d1ede0a9418e8a7e8d530ab41a2432b80c20fdc21c812d00e23dbc19582a522ad0cee945924c856701841fb841508720acc5ec8be1090a41a42a98817102a201c412920b13dd0ace03083f7087204b40388f6f054a0acc195833b20b10ace5c5832114b101be1c090de801b1aa40378061001a045c1fb82b301760d7c3fb89ff082a04ac58b819b1116435c39b881305ba0abc6269069188d1fde159835f0176045c1fb87f7025610523fbd211098f1fdc0cd888b0e6e1f7440382dd0d3e1a8472d85b68567045c1fb8bd5158e49441b0812b21ae2f74128c81320d1035623b8414801b045c037825107ee01843548ba10832105400c8017002606d406a800d08ee435c40992391a41003620c83b3073e02ec8558b170336222c7c68f8b1f123e3c39b880708aa0f2416e86a1056a0acc255800d098e1f6c441484f9b4a10523fbcb4524be2d2a354c061022e10e420a406f80de045c29384390d521fdc1af83f71b7e213a436c0f10691213e1af83f7212a1964326835f219610bc348868d055217f40c48199149a184452347f786be02ec1fb87f711161cdc4038ed48fef0d7c90782131cae1fc61898ad08d531aa408b8527087201bc1af80610e060fdc3f8854508ee369444587dd010e2c6a3f8c35f01760fdc84a888b21ae193432c8737100e204c3f8819b03120b742fe86a1095613d437e8d2520d234723f8d0ab163610641e08e1716291e1e5a39069169d1de60cd81888d53045c293843900de0d7c05d8f848a4f018420a42218dbe1b0a095c419002601cc110411f80c63b9a037c11700c242ac38183f7023e105421c859f02560d8450291b7085e01bc6dd86291bce2b12095c3f7212a1934095868d085e422470986a50d5217c2095c659173e18445d2411f822e01841fb84150872376c095406f86c22b04427811f0f8213d403784898a8a3212095c59f241e222c86b821310261b340958b9b090f27d41a5418fa0be03c4156834a82570ab43f78485173501be560906915850186030806f0c8a191c38683f70a4e121c0c78d3514462ccc031819b06ba1d543ab83710f2a1de4124824b084e084c13d846523ca03c4095815b0b2e359c649839d1991063e243806f0c8e19142938061031e191c4da819b06ba0fdc2448a250b3e222c84a8a190cb21b7451044898dd6))) (q (ReplayFast.packedGroup 6 0x306c1878ba099c7338c445530786ae0d6455c49db92a62e0c49a83f913b62bda981c947078e41c43c8875506b223826f7c1930e5d049e1fc83c722c237bc40480f10f36049a97fc83307a945f65e28bab22fa4aba97ecb87031e2bea97bd01d25eb0f1c0d3519586ae465253ecaff032e29f2979c3c722c24a342dd4835878e46e441a87910f7e1d54254848325354bc605c84f509554bbe09f81410072034a976c10925414bae1ac88e8a5d30c64487486790ce15f2973c363042636ba971d2d1102d4b863df92a89d4b0a0c1ac8ea4a5bf126c36152d981e23ab296bc0ff1d594b56968888aa5a7154c24282bf09fa4b4440b88991d5a437c07fc0f106c603fa968c80725514b261e28444a58703c440852b78d9a0d6486892ab871247ea954d28b095536fe67a8b111952346c6df929f86b24a7a953c2831d754a8615f8810a53f19441418ea4a53b204c28f529b999e0d6459c528b81720b8a944cb9d1206466e5d08b8323362ae293fc0d3245d49e661b831115352a5e6178311152d49ce2aa923a952730941888a9290cf1f2c4335271807a050a936cd99188a336c930c65113d51fde3e087f6a4bf0a0c33a4e1386362a5a618cc311c2612146214e6590be2174424904f0e321c7c34b8e64a4b70d645c952518ca21b6438c524d817204fa73fc6051cfe49fa925d26d1721490e6f39194a47b0c4c48c5239890a147a917c0770285476e72b826d1c0a04141ba91db06061b9c0745229890a414a756c4851d59489e5188b9306b22b2a910c4fd129d482e5ce920b172d48568d68956831b289c0c65213a4564334620521189063a9a6fdcd6324a63562686cf6f0689320e6868dfb190534366818d2509f234328f7c3ed0be9181e462895112ae181c87751ed86ea47760748302a39f11a45ca519b86b241a27e1cfc31749465655d8359170945f6560835917152e2655f83591711455e36986d116c9448e55c8359170544860e485f6a1970afc85bc0c905c5429e2aa8553178940765638359171d2fa65d98bd717d24074834c3f90a4141667e18904a03b2b241ac8b909f8713ec4804dd988d237627dfc50f09753e3e7b783469f1b13ec4a54f8b820a20427c4cb4724a62cfa7c2cf85203a15ec7e14f858aee15d47df4f6f85960b3400d4ed9921e0c444614ed582e20502513ced506fe289c18789229dab289c4a24523a1ae204c9298523196a0fe466a4ed3a1ae204c929852312ea0fe44ac4ecf82e204fa72dc419089939461098348950f0d5c5434e139886309c704d0d71026414a6fec651224537c6189891a9bcf0fe472f4dd98aa237648234dbf88d2346a6d9c5a10cb239947484dad8d320d8c315851f10db084c4364da587f22c2a6d1ce051cae03c4136925323b61b9c3728d849b2315546674d838dca489a6b3c30f188535261ba91da9a6f15748e74d358922140425d46058caa18143394d33861e30ba662c36316e1148686b88130eaa1e6c2a985211f0e03c434e86990c5e47ec4efc21313bd18b607885228a4b18b4662821306c621b42924cfb891647ba51bc2c5146d339632886d70e3514961b58c430a4a30e2662c6510c521a5c38d4c9386ea395c3738e088e6f222c3aa873706e20b74124805d1da5321630a874298a31b7c2fe86fa989b066c1ae9098884f11a4031842696e30b143708a3696971c0c00d82cb23291f1637287c4964f0dd41cc4b258766105a580c6091a592b3e07384f2955f0d5c1ae8b04955b191442c4a738766104a502c29f041127d63818a04801b00344fa8a72950f0d745804a7f86ba066c4e649f5801a4774249853d0a6627d429e8493155e104a4fac00d0a7a27d253cc36b245529160cd8199148929ce4e9841494cb1cdc526c69f05b9291e1ae89c09487312c1b58ce0946f38241a24a3186ae0d745844a2f8dca169c3614a2d8aba154c6c14827904e3382514c549145128ae5618359171928a603683cf089d289e18e8313121d289682e86f09447066c5214a218d4226f2502c2c520e927d6322921293df03c44efc3630691274e36386450a9242224e8c2af139b222c4dec7370fba0b7429385b8936f0f1426043db8a7a124c1ed49ab878a3a0a3f2c6e30d850f6e25d8e1b07660f6a293c3c50172130221cc6e523290f0642587eb0ba9021e29e8493008600fc2604061a4b6437a006c00d1a0e01841e08087001a431c3f243c18a4e191404386c513de4222030c00d0a4e191404386c5143e272c0308439157a0d8485583f708320f044d5929b1c2d26ae00680870a4e19143628a1f139610e455e8361177a0fdc96447e587ee34146dd879b0eaa0d7458647158cb236ec8868e90810f021c2d7c37705420e5a274c48b165504b63238dac810f003449b806109d203542d783570e2a10542a28645001a0fdc3aa812d0f22021c59b4715863a16ba096c645025913a600685af00c20fdc2cf84e9198633346628553098e331c3f2864d0e29213e85b90428fcb18a488691228e2b003403090ab06260c7c6018a790c261c52274d0ab07ee0d5c18e8d651ad2154c263875721ae35b43e0904f208e3e1c8ff8d5b090213a461a42b389f60aca2d7c00d172d131e6dd910d07490cee1578edc86573b6441a42eb890a120c6bd42b38aa2411c40b87e50fde0bac267400d80c200343228414825717f40c7406fa0be) (q (ReplayFast.packedGroup 6 0x25ba41bcb8b196e337457f8ccf06ba066c41b859f0dae1d548fd879106c646e45b889d081ff1d0c09582bf1266264407f874b0aa6251c4a983f920d2131c1ac88ed11e2239437a84f5024d2f8e1fc8ad281ff154c07f8be306b223bc47883f9098e431c4764be38aa61cd4834889712ea47fc9158cc5123d03fe2a9895911c61b5c24583591da603fc8fd499180da25f4036812b13221d2c4ad8933057e2f8c1ac875512ca2f963c88e2523712f8e4c8806d025624cc3a586df165a1bdc2fe9302966702e40c982e4932324cc15f806d1b6a21b448c86e121520b8c01f80bf01d20c24198895d83f21bda436c36b0db24bac8fd4743825601b4436895d13222ccc477855306b21cd438290d7112e1e9c40991ff0e86066c3f9821325b22db62a9834506960d8c07891fb16971a6428f47438aa60d6439a8897247620941418bb108d215f471184f50bfa1d0a599d31306ae490a4f7d25313de48aa3a1c74317c52b6e69f8c29198a48aa4c8c06d025634643348dbe92bb32a44c88cad26260d74921486d825601b44368adb0e9625345a582bf06b24c4c445880712ba25a424283c7251612b256dc12b00da2b6c5998b4b91de369472f4b33857e4b0c9734adb91d236d4954486d90da32a24c8caf91bce2c12436c9411cbe0fe465242478aa61cd443688971cb904ae2a68703155a091c4c8806d0a9a1c0c556812b048e25fc56d8943166623c42cf855306b226d439a852110da1f0444b86251d5a47fc0788811055a0b1415d8b6c96671c0c2a68aad11e2154c36f87030a9a2ab436283590e6a1d5444b8791074a25ac24885011a6a37b406080c7078a0f347418b4b03362f9256dc54d0e062ab412388f10e061534556812b0e960afc036824712fe2b6c4da87c11d9a25aa56dc7030a9a2ab44a18247825631441238ff70aa64b8c98c8ac7155e1cd486b8897102647fc91d8adb058a4b5c7668b32a6333fdc1238c51260e4c4e39a90d7112e204c3c68daca5c73fdc62883590e6a435c44b88130f1a36b42a98735112e48ec8ff90d7102604ac96b89691d5a03c440892d9858a247a96bc6df0a9a1b1424885011a6a37b406080c7079a2d2c4c54dad8aa6167c328871f1b5a1c627fbc06d11d23144123854d00da25f41ac8651212a3a940cd8b9a848f04ac628874b00da253447082bf0a9a0d6439a870521ae1f443d388131fee056c96b82471d594b5e4b48e5f1c4a3a92628cc5111bd3b3696c881098a32504036812b18a232a4766859f0ca221b4830c35d170521b62a9873521ae225c409878d0e3e3ab4315836310d93b3665686df0a9a1b1465384910a0234d46f680c1018e0f345a58b83195617fc0c74c5195ee2504095874b00da32a42a98ca70ca2314439a90d7112e204c96b871e98a301b46548553057e1944732906118a208fe2cf8675046a08fc7668f6e98a33144095506180da04ac3a58ca90aa6329c24282bf09ea204407892e29d4b0fdc14183590e0a1e9c125805d0fe61d543c88e830c4a0f149898ea4a017153469a80c726322042123c0f106960504109805d048d3ee67dc8d77186e19445b883630e3d3ee636b922b0e320d8c3288b71188d2bf602e83c507ee4c4a469c35d1f7104ae09580f10e061534556806d11a62bf4478808311d2239c36b92530f8222748ff922b0e320d8c3288b7115b52bf60418afd160e402c57f48d3825603c403687030a9a2ab483083590e6a435c44b881325ce4c948ff897f24a6147c61f869911a62dc2992c5530aaa35e2973c35921ae204c39a88971b6a47fc95492530a3e1a648fd871906c619445b88c3ca5530d6439a889712de4b9c4be50618e0615345568943106e418439a90d7112e204c992900b0a3e335434c92a8a64b333c66e92e78dae4aa63288718a0c31c0c2a68aad128620dc1ae893b20c2402c5c45061857e20dc49d900b25520b8c0648cc0a0171b5c92987c1113a1c6432889409fef0a0c1c892e71bde1fca7dcd06124a53eae3288f6e8107154c0414d9186b247ea165c6d70db22d9215dc19b0e6d04ae15d88110d6a0b141658933061e04ac37d42cb8576204436082bf058a0b2c2848dc5036a36426dac5530aaa25ba6c8c0531b220d241368265264936461398269264920de2a98d908577204415f82c500da15ac381854d155a429c15d8363069209941388db517060dac559932716d90aee0368811057e20dc85382cd058a03ac2b587030a9a2ab448586510e3e225c4248f6f04260d24139827704d23fdc7dc8fab0576402a993c6510506402a992c2091db1093e1278f6e9db33b64187831b117d3dbe2cf862a997303a41844837997240748fb40d38336092441b8eca80db04242a0806d2646126429b881108260afc1668013076648bc69a80d280db150408493230932318c20388111ede01b476a532382124c7c3608810a643425c83848378f4e20da123c3590506091a5decbbf0e2a2ef298fc56f1bb94c7621d8140a637065c45e5319879a3dba98bc23f0ce904ae48f812b11b54c564308678a62711942235311861e2452987c10910214aa624292a8a5c74b8c28f52a98a3e205c3e088070eae4aa427b88e706b224e2954c48525512ffe256928d20e12c7658e835d033628644454ba1974232b24e8cca9194e2e0c57b8bff0a82124c1ae819b13a14c2e1ae88de9743) (ReplayFast.packedGroup 6 0x2da45e3836b222d14960368a19132215342928b7106c615343818aad14562bf45498a87a22e25c2515ca8714552a4e5e88b411b262a4c543819b050619443d14afd99b233445c686d70aba2a1c8fd45258e062ab429247a38b3e225c44d882f0f46212439c8e83049618a457e867693df1b5c245855d171114962cf8b1f0a4a2b0c5a08b3b163a2b62292c35913de26d486b87c1209e1e3429286511d4a27ac0cd8b68963f33646688b8d18122c7636b848b150e45ca549cd7319ca364a511cd6717a1286615f90b7057e01b449e88eb06b2286437090a9032606242fe8a92943301b44c882bf144624f44da83590f8225ec96190d7209e30c450c922923fe157469d4a199432355a511c2bf216e1c0c2a68aad132201b449e8b1d2542288c0788b41165e2b6459d8b4d0ca227ac242855d1cf92c7615f86e1102242a41718105007e03a4184833103f22a4e28486fa944701b44c8854d0e062ab449e854d06b20afc4da875521ae1f043cd904f144642a40c98ea50a49288e6278d931b0228662ae91fe93df313c1878bde932304249918c53132126ae5b4925117bd26466eb84990212204416682c5057e150438181751d9e039c4ac900b185125660b892ee923f0ddc1a3471fa21a3dba1c2c93d06b223aa036c3851a7e01b44ff871f198a25644ff873521ae225c409897d123e1be44b4491f8aa63ab448f80f1219a0d8c62849598b3e1b7c381899121ae222c40989ab0aa64c4c83489ef090a3ab407889591242160448949ef8b3e2c742a68aad12d526ae4d5819b11d126ae2cf8a1892b31cd444b86d9219a417c1b192448e3f32d403643859a7e01b438f89ab0ad60e1227bc2af1b7e108624089bc870b13dc2a5838512fa25d486b88130e6a225c929904713de03c428b82130d3e0aec47743858e06167c1c2931320d2148428b89770b0225621c2c96f0eaa0dc43c88735112e0b3c4ff87030dae155438c838512fe16040068baf152606bc4ed8e831fae1084312824911d1276e0cc8a2289ef2c7c4ff8735101e225c27b897513fe1cd444b855313b60d8c86b88130ec227ba27bcd77188e358436b8555245613dc241816e963f27fc381859f0e6a222c44b8c3b0b0230f42a990690a420e9428b8d3d163e1b740cd8a18987b1d543c88c3d167235549728d38987b1b5c2aa8baf15262a5c1e384f7242130ee3aa87910e6a225c445859f13fe30ec98985210a2e356461f848513f930ee2cf89ff18762ce493c8d79033647249008d74987715541c28d631b4a31224d5c109263e1b041a58213068e0d8c03685410e3e34fc4ff8735112e48ac4d58b3d187a066c1578736935704241a383630e6a225c91590d70f1a0d2c109920f1b663dbc1fb86510a6a153c86689ab218e30ea6dfc2af0db61fba6d2c2af0db6370238fcd3f00da1c0c38f9323214e36942c089090e6a225c6df83a5218e2f4a6dfc59f20d2148428b8ba89b4b27fc165873521ae225c40987191212167c3288bd7179a362624585171f0d1d0e2a791fa8e3f34fc03689ff057e4a84171810902620e641b1871f0e6a225c6da874297130abc5c44d3f998a0d744704cc580da308c47d4cb58212314e1bb8c518ec20d22614c6df2546104c27780130a0249fa611c2bf25420b8c0988be9873a09a41cc4baf9b9a0aa430b815b072e1bf41b184f51757391c38e4b899d52494256dc6510c161c6454fd1f31d951c7e03689ff0d8a0afc95090a905c603c40c98137019204c409a908907320e741b18a9f0e3e192c34390c4953f154c4ed8897102a48e44b449dba456433461e471f8e062ab41ce827b07320d8c2a9871f1356225c40a92391bf526ae91590cd187d1c7e2a98e5f0ca20fdc38f8e650cee225c232882f1356111a4e8cbc517722eac41bc4f722091d0e91590cd186d16062a68aac8a472f541ae8b44870b49447dc412b8b3a4a3a07fcf6f221a1c7a036c12b01fe20dc0368385128e41a44a94385a32a0d5c8cd406d80da04ac3a180ff106e0e14291858120d225022c0ccbb1322276c6594523825603fc41b930b23362be41ae8b84870b148c2c08553070a41a439a870521ae225c3d3881323fe2b6c5e58c3d1b120b145b6883104262a7c59e819b13a12b6e86b88130e6a225c2a986d7245627bc82392530e320d8c136851701e219345b8859b0b3a0d1c62b8c530d6a18442f943858aa60d5c1ac901d17122fa41fc84c7208e2b143e088150dea227441284f524560e142bf49d184fa09122c0c523232a1cd444b855323fe2b6c2cf85210a2e308c58f86e1232a1cd444b91ff15b60e942c0886da38e063a28bd0d710261cd444b86d72456494c43685168b032ebc5f445238a462bdc2a9811713a241a439a870521ae2e3c66a8825112e1e9c409819b0dae48ac38c904713de117410982450492022420f90b10b0127461ae901d1712167c1fc86d70916411c40b88190f821fbc3cd889d055a18bc730922a8a47154c65d8af9196a2e142cf86d709160d748fd852320be21b61b180f1248920de03688e900da3464036812b01fe20dc654835919ea21b44c8c6df0a96140469a86fb078a2642436c3590eaa1e444b291b903364a2241bc0ff025601b441b886d01062ce456086d706ae47ec1b1836b16e22b5a436c35910d926462fe932090db1cd444b8db510da24645b883632456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20644698d8b18822cfc2cf82af0db2066c1ae888b0842417a40cc553179e2864929836310320d143cd821312dd28862a9834706960d8c1099213112e2264424873512de0d745ac8adf167e167c24583c892df2fac5b7859f0c5e2e341fc896f17d9234e289848b11a525be4e98bb48577221c28982390a9601b428e896f1462222c86b88130aa62db410982bb01e23e2428f819b09021a6e34e8a2085771cd444b834706c6445c38e8b3f0d360aea500c3c5098525be5f58acb17262f3c2cf8baf136a1f046c4488780da1f4e408810913011f16249931e8a3b42dc11c851d12911ede27d896e8f0f335c1ac8b3e8e6f33841ac8b468abf06840d4801a8a3b4c3c969894c894b204409882e286931b9c51b424786c628da11cc06d1a4a28040368ad90f6e08e45658b590b3e091c36086ad0d6a1afc1628adf06922d1c24283c9102e212c44c87871b5a0fe45ad89ef16510d260368b590b3e04242a08ddd0a6e153c1fb84c716aa0ddc1a48271042609b45c685fb16b627bc951424780da2d649878b47090a154c12380f11d5a205c40c87c10f3622746d98b5507921f1456f43c9855e1b643f742479c0a0d1c56f8363055e1b6475490cc84731edc56c8a010abe0b1435682ad0d8201b411c851d1326066c1ae87550f221c143dc82dd094a045c2cf8ce320be1b6436a8c4b0792148431282468a3b066c1ae81090a820aec10983490e6e248a11cc06d17d62dbc2cf86d904722f6424285530fde205c42588990a3a36b41fc8bed13de2ed211cc06d17d6167c08485411bba14dc2a783f70fa62ed41e3823915a51f4e4f78bed06ee39445c6455f8f6e2b64500806d261e157c5f58d9f06ba154c39a90d7112e204c75680f11c0a0d1c62c83632199157e03681170b3e157c72b821304da1f4c1ae873521ae309c44b878d1b660f223e9ce0501e2395c1098bd91d5a20643cd862b16a2221a2afc59f00da045c597835d03361cd438290d70eaa309c44b87b910261e343c88db30792084c5b68c4b055e1b642af82dc8793066c1ae87550f223a0c1e490d70f1a1c143d3818f0b3e18ac8f082450ca20224033874f0fa607bc3074b2f80da2e924acc27b04891ede03688f312b201b456c8a0118020ab41628b330f6e2ebc86b88131d5a03c4242859f165e417c2a68521048e1b6431282bb16dd30060368ad9140225645d790d710263002613d06919c6066c5ec4b2f975e1edc5f18b2f197d2566500930f0a8204241668958975f28c492d4a01975e2802611c645089d2ebe5d78c23175b0afc7c58bac984701b44c9806d15b20afc3648c230aa61cbc0c9881101e23ab440b87c10fba22748dc892324a225844f78994984701b4976898098430f1c29791b898131944305823c975f2b6403688f325da0afc0368baf136a1f04600cecd13012f6e24d8e70975f01b44a2473786c6150408486d9055e0d7439b91fb0426153c8f24bad9cae0dd41368a370dce47b25c6c65124a244343154b8986b218245b4ce2503112d3609485289683182411e49d996760c744ec4b3b9caa2e2a599cdeb17d52cbe95e8bb48f6f209c5ec44af890a4b4211fc3c719c62ccc257423d847e1cd486b818910be1e3433a82331edd08e63db862f047208f211fc23f10be20bc4248ecb04723dba591c60912d52c7e3068a2a8ec711141fb8762963b0c4c61b48d3963a167c5ac88d31b3d2c7658e835d1f122bf456f4b1d91161d5c6df87c124a6312a57ecdbf102d2b66036896c95271b6c8bb4a8783360d746008ce3181529f689b86f094571bc482e8eca944718243788877105e20147658b3309552806036898885670fe415949ef8c8a287a4d5c3c719ed26469468e828e3f32dc6678a7d078e120c292c32b23710e161b1911680df0d8c50c406d80de01b44c2406f80da01bc292806f00da308c15f86df070a42a40c9910e847b08f4610452591d61494482819b0dbe443a292c35d120913de7529094856b185417192f10df504de3058287233a3b2a037c9910b3e01b429289ff056a04dc27b871f00de2cec61c8bc71a76066c36c82af07f2222c82f8ad30902355c2a589bc80df167c36b848b0aba41940378bac8e3f1c7c59d835d178d1c7e4ff859f0aba2414245835d16462b641fc8dbf140113de2cf8bd1168235cc6218a2b03361b5c15784f70a9627bc82f4137856a2644292806d0d8a0afc95082e301e2032409b813121120e741cc864b0d0e0d8c37e84f512f6286469d81271aad0ad603689910a4a27fc2a68703155a288c38f8a87064e045c1bf859f21ae413c15a8c39178e360436c82af0ca2494482f851521290ad686b8813209e1b5c245855d222e417c4d5851f056a0abc9314a878b3e2f445a08d731886066c36b84f7855e222c82f84f713df120c6ae471f8b3e28ac4f78ac3178e2f7c543855d0ca208e438f89aa93df0d7459d8ad913de2d32543cbc717be0b2c2ae89ab15b6225c52d882f239248045ed4a2b97a20d745a04a238e06153455689910a4a27fc03682bf254242a417180f1032602e4064813107320d8c4bd8a19187236046ab86d90ca2121438d8897105e201476584ab0bfa351a50cc6d70916157473e871c8a4b26440368a19145614945b88363150e3452292c06d1322286451585250b3e2c7c5498a2321ae0c3c4098c2718720fe467d4a9397a2) (q (ReplayFast.packedGroup 6 0x5a42a392a125dd1ede40880f112aa19443db894a923f32b468788f586b22732425c55d0f6e1c640788897110e0d2a3dbc6d70aba122c73e8718856b1c0c0368547155a0ad43fb87b70dba346468d8b110252345a3dbc97d0f6e23a23fbc109123d0ad63f882b48f6f346c37b85fd0ca208f215ac70300da151c556930f056a1b743db87f7168a311c6ce8d9706b2208e1b591f71b851fde3db8b1106b21cd43aa88970f3636cc93647b799be337457f812919b50ad6987897d00da1c0c2a38aad261e32a43db82b5061e0d5c56b8c490336194427b42b580da1c0c2a38aad19521fdc56b8c49186e2d9c4da8c090252120c3df8a63056a31123fbc06d0e06151c5568ca90fee1a642418d7925360dac40cc6511d651fde03687030a8e2ab44748359136a1cd43df8897095602e4171926117ad1ede03685470e062ab43db87f186f62dc23dbd30f1ac635845968cc3185e19441ac91f713d51de62cf8dbf18251a6e6598cc918063304829859f15f915461e38cf48a5335bc6768d5106b24ab2290cad515f62a4c59544e98a3e1f044da8936890f35ec9578d4485670d649084239a2fa2ee20b7c48509d10586242848b1ab504a62ff864f0479020e848905280db01b404182bf058a04a40b0922d17b905860b782390252020c1628df08253020c094816105660b148f342b3825201b44c94161810604a415f89088253020c16282ad0d8208e40b7812914621fc2094c16f0472020c162812909fa3832094c16f0252058411c8083058a1fc4290923c82df121c0414129825208e404182c5055a1b0415984870212150429b83f71bae153c3f8859f03360d744de884b113205ba243c2bf11f50ace04181291bae153c11c82b309fa2522159c1090a821b0429b83f7057e0b3497790e1104a208c424904f02df32444ef90de82c308e404182c500da289c16282bf11ea0afc34d41298252020c360931f04720b143f88161247904a604186c1263e08e42cf82c5057e01b40b790a702522b045598fc31c160aca094c083057e1b04094931f214e05bc162823922ae167c03689031f861fdc705890b13a60acc45e8b6516c20fe474f8dcc82df020c360931f04720b1415f86ad055a01b440c90a7090e2b04705816f13de2b22243d0a722ae14a4469816f13de242a0b7d15702de2d8c5b083f9090d05be2cf87b7090a121c94783f9101e225c0b78ba88a53167c5dc8bc511a6120c5eb86a313de1efc4e8416f82de4332094c7790a9608e42cf8083058a0ab4360852914fe04a2294c23901060b1415f85290ef2299c11c8083058a0afc03689d91f8615423bcc77914ce08e404182c5057e27640948161831e1bbc0b0477994ce08e404182c5057e01b440c90a70ef214a2533c0830d824c7a518c54b0b3e29fa11cc06d11e601b404182ad057e167c11c86c1121a152c53f49cd8aba2732510c6e30d8628662d2918c9403194414187a30e3127362458757222e1f041b192590a3d25be517801a8107020c4a74959a5c226d228ec3cd09810d2602183d5057700640d840838576020c28e834912b2154c47786cd03360d748fd888b0eae0d8c3ee87c1068e03c428f869d0dde16da4acc2bb0692147429188e08f8b13ec587478591be0c5c46d4517817228021a4c51d01060aec03685170f8a1e142a98aaf06911e163c287c591de154c1ae831320ae47e43ab90d1063e180430483630f82056c6d18a671b9a315a3c2caaf0aa60c748fc875719aa0d8c3e0925924a5145e28e8083057601b428b89590a42324c3f845218aa60d7488a87c482c30c742a98e0b022e0d7439a852120d247e4868882507f6052c2be809502c211bc3b5878492b30c742a9930b069347e4513836306911f162a986cd03360d7439a87050a4247e444b87a706c61c641ca862512b1145e4b78f8b0a2e1f143f845178b3e0d742908517129525be18e8af70b3e0c7c2a9835d0626063c29091f90c02145c1b18cd314f6360c60248d38ca22d02030c87710ea205482780610a3d0ace366890b13a6240415988fc910f084c4248f6e8fef065c58f47c59cae09b48f647b7976e2e9c159c48b0565147628e88fa8ef34adc47c45518d8e455c34d8b5d16ca0d642a8848b21ba419430492bb13de492a34dc3171705148e377818e81071a6c0418c930a464c3c91e82ba8a4714743fb4421812e440a041c69b0576147421087c512061edc91e83751cae09b46a486e501062d146cb819b0b3a180414d905d0b6d020e366831f0a4628ac0cd8083193e2d0a291c6010c122a8c5048d9888431a6c15d851d261e10845cd87791cae09b46a486a50dca221c29192cb1b2d221e21086cd11a6020c4438b4291a7066c1ae8a2b0c0218246af8d9919c627bc6a14779a52a1de4210835d11a61b340cd8a2b0c120c7c1898c491412298a469c363259e2c72443c6590c02414240cc4fb1d262eda3fbc8110212240a34dc2bb0a3a4c3c481831d1951108627d84fd1aa90aee28e806d0472221c15d84910a96154c5d2881101e22c6c0cd835d11161d5c3e0869b0a3d0e96513890c8577221c28982390a9601b428e82bb0842395c702826d01e2352435986e50aa61fdc1d287c11f12147c0cd835d0d3a1a844e643a5913a1d5c1ae8b59074a2d523fbc55317d62f3c5f387f724a5108644382390a9601b428e8a2101e2) (ReplayFast.packedGroup 6 0x1c0c42c864b02de0b1435a86f70c2e3b620b7c0d300da151c38188590c960b1415f82cd0d5a0ab40b781691b9a4bbc078834102120cec1cd85250d12242424291df0b3e153c16590be82df0afc069816f17622f2c5df901d255d05be06984e9057e0b14156859f02de08e424282cb13c23b6a274c2bf059a1b040368547021214dc209801324fd05be069806d0a8e1c0c42c864b0d6a0b1415f84e902de08e2274c2bf058a2d8c5c3836b00da151c35f86c1021214dc1fb92a3177a198c70b40d380da3b9403682cd09d2034c16282bf1741034e03682cd01a613a60b489d106820e62069c06d058a0afc15684e901a61b6c290871f0cee2bda38fc6b510d914862908ab88db72e6c48c830f127519de1ab84850b3e222c5878dbf15a11486242859f17322d7c5c186db06b2417a274c2c5057e13a227bcea913d505be2cf816f10da2edc5c38b6305960d6471744e991fe4c44653416f82de148455e40d38a8e1c0c42c86b50d8204246ee8537087605042c390c880df01bc09b899309d201bc06981370cee13a4069806f026e01b425484f702d2151c381871f05420ddc1cd471f8c96378c5a38d4517b20d7434dc19b19c513de03684a909ee19de0938cfe8a53192c38744f78e6e2d1c6a2888b19c6201c0cd823f17b113a6037813712d912a62b38dd6890f065c84c40d380de04dc697848701a64c3c68583c99a3a12142cf8b1b174a0d7444583c91926307a243cd2f01a6342c58d806d261e2eb436489ef1a3a12142a387031bc605a42438465088245b405c84ab10121efc3cd87390eae34c43288677046a3dba243c48500da477c2a7881101e2147c3e0889d1a62494460f42b3905e48fa069cd2f16364c3c4b680d300da11dc322870322663474913854705650ad64c89160856712143b18ba481a72c6c987896d01a6489c036854719621f4c2428d31047b194411e40d39636034c2328cb1253e34c2069c2b31962034c242895881a71b9c3648f8b00da151c3818da10ca2034c55482e3215220442af81350f3e20cc22342b380da151c65882b3090a26d43df87c1095602e41728193102203c46408ea51a610ace1ac8a431896368436c84f684930d6436c836b09ed04de772806c81a7065c09b406f81a601bc15982b5261e09246c58d511b3e120c1e3855d0952200c40992c30a3d092603681690a8e167c1248487024e0f1c5a38d7b09d22f62243cd451a822ed40b0855d0dae277c5938c2a8493258409383c7049235ea15ac0d300de25b2159c2b3261e0ad40b08487024e14a45ac44879652350447a8cbe856b1cdc24342b39ab62cdc6668359261e27346b2406f80da151c38188590c9601bc0b489ff1b9a0acc0788109056a0cec29284850fee09448b088031026147c2ae89748a4b149454c8bbf062230ca292c525152a2edc1888c2c8a4b122c2ae851f102e1de45cb433b867614945528c4706222f52292c52524f22f12292c551090612a440487911d06276c5cd433b952e2ee215ac06f00da151c38188590c960acc08480f102d23734362839d05c642a41cc86890d0e02e40c9836323be431c37b854f0d960ad419d84851baa147a19dc9690676226438e433b8fba3b2c54186031a090ad64b2855112fa1cf474142b380da05a42a387031fde2162037c06f1022042407882b312d209448b0880310260ad448f8b3c856b122c2ae851e856733746bb8b451ac21544159406f9022042403685470e06216432582b5047201bc4258cc1176e0c3c616883106362a52037c81101e201bc0938ca5232a2732037c33b00de2dc219dc55d09160cec28f87c1113a47fc4da8ad486771a6c5c342398472355459c8d39178a066c41a42398b3e01b42a3870310b2192c2928483067620c42a8871f137208e219dc4830dae0cec11c9177184a0d5c956433b996e301c19d8b8a8a4b330c5dc8d331062384a274c4830336149215ac811021203c43f882b509d2258c425c12719e513a627487f7824e251a274c48b0aba147c3e0889d126e47fc2748ad4856b0ad46aa8b39199e4a6c69c89b50f7e08fa15ac96509061fdc15a8b208fef1fdc1ac85511d4d1fde65b82b59c4a20d2124c48309522f9440440d380da151c15a80d302d21fdc42584770491212e4c980d313a6212c6894a31a53a435a4efcdbf055e205c351851f0f7e03c492684aa884b1b5c2cf8d711786194438c8897113221246df8f6f084a30d2425c6d71462212a4e9c7f71a391e1e4028f1a81a7264c0368787261e274c38186452266489c23b80d302c2151c4ef8bcf1ab62cfc3b1c19b0ec5277e91389cd01a701742a38737168e35ec5ec86d701a604cc124c5710b2d034e0cd834706960d8c109824901a61e842fe904f1afd1d8e3228ea70eaa0f143c887628f0f01b42a389df261e21440b0878719de2d6c47a8d8c8f0f19443c386d710951e1e59f8cd70f0e08f2428c06d0a8e338439b8b471af6368414186d70ca2298c5ec819b0f461c6c1b18345042621447b74a639af61b5c5a3873719c23e2c036854709ee0d8c521834504da477227bc65105061c6c71287a2847b13dc75385b3047928c63288d3094031b5c36c8c4093bf01b42a38d5b166e33346b886d706b24c3c6b2855d1402064c0cd90a91785274e32287b788ee2fec84542b592a601b415a85470e062ab43db49d180da))) (q (ReplayFast.packedGroup 6 0x1b1c0b282cd02d21c3c22081210c962c9c19d806d02d20c4c18f8dcd117d0cee03681690d8e151c381873709fe455c1ce83991b9a1a241b191df0a9e1c7444c88791c82294a090c06d059a05a4593806d0a8e003416681690e061b1c387833b024213fc220816509d21c46189891089d327bc03681692376455c3788875209e24241ce839904f60d8c15a84e921bd0cee249833a888301b41668169164e0b34381806d0a8e0034363870f08821c4432581690e3e01b40b485051b9a248c18888d68e2301b4090850512ad1106381806d0a8e003436382cd0e1e0594220864b0e221cde03681690a8e1c0c38fc5990d120e72388c06d001a059438844418e3e0486381806d0a8e1b1c38781690b3210f422084bb0282124c24881208e3f01b4388c50512191b6e07384ee8a2b2e0c5cd8b99260e2732274cbd70aba2f32257c609195d0f263048b18859b0b34375816524290b360b284af07921ad416282cc87930034363806d0a2a27bc25785470e060f247688491018e12ec27486e725fd13a60b28703001a1b1c28a806d13de0f2476880c70a8e12bc24884bb074a1b7c97f43c9801a1b1c036851513de4c3c25781650db613a491383a50cee46c440880f1079113a603684af001a13a498786770db701b42a386a58ae21652351c5470e1d145628a8956824315c409046778262204228ac4af059601b42a3870310b2192c257800d102214547688d350262148621e85988a2b01b400685470e062164257864b10220484084857089d338ac8d843c9858a0f2424089811c122582257c16500da0034282921489531b5c36a8d868793367c4e68d8a859b43241d241218a8e0484098859485971ad486442478b3e18a211fc20f03f746cc1054165a19600320b0c60d0c122a3a093c7151a550486261843d0b250036006806f80da05a41bb8398801b01bc00682bf058a1a6c093859f001a0b1415f86ad055a01bc0b089ef02ca048418e859f02424aec1e381fb15822acc24286d31db507ee1ac8be313b104860fd8a87024107ee5c58b5d170a12143698edc82cb1ab44f784e882c3003416282bf00de059418e81fb02c22b220fdc31d11a6492a0b2c127001a0b1415f82ad0d8201bc37581651bba153c1658e0b172105962548b3b090a05940c78609181905962cf8b9116ba18243698a7c824f01bc00682bf058a278a006c06f001a25a4093930f02ca07ec18e8bd525ee2ec20fdcb8f160a32ec66e835d25e905960b2806f001a25a4093806d13de191423b86a503f614841ac82470ced07ee5c78b050a2a0d74123412791de32b41ac930f079225f2006c16500de252411f930f059a12bc0fd8127001a0c7455d400d80da08fc98781fb0a8e191423b800d0d46410a006c645090a21dc03088050a9e458400692c883f71bac0fd44af80de0b340b28949047e0d6436d8127095e0c745ca806d13de191423b86a5048d1b6e166806f02ca2524987823f063a2e6a123c735048e1b6a166caf700de05944a482cd047e4c3c6548127126a01b44f7864508ee1a9451b83630db6418439a46db8d9a21dc44b8db90de10b3611f84a9047e4c3c0368b3b059a049c54392ba859b12142a3847717060d743b1423f8d9227bc166930f047e23a409388e2847f0d641e4835912b6388411f42cda61e1b244f782cd12751a8e2fe908c8d37145433bc317063a2daa28acc0b171d12be18b831d16bd12a60908ab6859b049c49a416580de059498782cd095214941ac831d0d9a46ec86e44a99722332c2578ceb160e0d7424286cd0b3e1c42166d30f00de059416681610952148216ace611edd0b3630484af059a121428a860911a60b5455b4525863a2b22290c31d158d147e36890dc8a2b2e3c5579056859b332c664860925f90596037930f059a059227bc55f215112be66e8cdf0ca21824877904306c621dc44383448793121496a42cd87920b3447883c9059a0d6444584af12fd0b361668b17095318241ac9056859b2e2416688e887930f244a1442589361e7c1e143c9995a234c57f82cd8d9a1214511416582ca25a215ac6511d02410a0b2c0d3166a2bec0b0c60920ae0e0490b40d391a625aa037c06d00de034c0b0816f02c908f61e38cfe82df05a47f441658d5a27bc16282bf244e13a475e81651bd6167c11e848502de27f456f423d968e1a6c6a24165a44e05920b7c19b056a0f1c95f416180de034c356806d0a8e1c0c0b0852882cb2ed45f58acb17c62f620b0c2c5057e0ab40368161095205bc0b28d2f00da12a41e44165966e35bc5e18c351ae235941ae859f02ca194439a9095112e1454928416f80da058425482c5057e151c9138ebd02de209c2428b1b1a622e8411e8cb082df489c5c98beb17da2b2c5ec84850479058616286ad055a1b0403685470e0605bc0b4870f059a0cec697806d02d2151c2cf8a011a3a058421b86a310061f0425580b922da04fc22080f11d8a477a19dc109263a14da166c06d02d20afc2a38d5b1ade0b346b281610aba1092166c2bf059a0424977416f858a0afc156816f05970b14513416f97262f0c5f58bed179e2dbc2cf865109061b5c27b40d380da3b94069806d0a8e1c0c42c864b058a0afc16686ad02de05a46e692ef01e20d04084833b07361a2429291df090a153c28f8817100e458411cc3c7128d05be069806d0a8e) (q (ReplayFast.packedGroup 6 0x48e344847c8237150c8d4811b0246045c363908901ae146c3874123824646a42a186c70b921c3c2cb815b08ca049421e852b0b2a191c11589548b2b251c03188e08a573b44091811b022e056c2a189570a0a434c2ca84bd01da0ed429583ed1f023df47c184cb1295165e0ad85430b3214142cb895696cf04345aec00f16b90ce615b833895bb0c4c485459782b6150c2cb854f024a2b748fc4b65862623ea5b1d1011cd50bce0bc823305e52d867a58f45087e3d225aec01707a917ae7a68f3f1e823d1c2f58f4896b3190c2204b53815a03a25a8c3b907e92d360d7833112730af401f82e2915f24e40af88ae8afb118c22b857c968b44941044b438c8e09725a0c40b18c5156632b85590e312cf605280ea8ec30ddc3b08dae967711442374b399a9e42a259bc48309f248dc2554b358c122cce86e869723992cbe06490d4965b064c44a4249849223ca4c8c6c913212cae37f864110b10ace32882b31d952ca632a8e4d15ae20bc1b1885f1ec52c8635a90a8963f2a4c71b4b1d86f20e5a57fc655240221849354afd85da2b5a210c45502b21082576c36303720c123cbc79711352a4e1b18a9295bf0a8c8bc4ad9881a14c256bcdc323e6480256ac09708aa440a569c70122312b1e9208628957b010c49a422b8c12475c71142238456088c0364383812e0e0a55bc5e520dd28d61788a3495670ee48558e770b460fd2496c45912592abe056915c955b161423d4aa98a7a465a444c64511112a96047804a808f021400f8046954711840bb8730953714f43874a9985de0bb47cc4a97a4020d8484b473b8e761bc254ac647054e1a3a549c27b072d06ce86a81b28e171b5472443358e160cd20bfc2f102fd140e36f850292ff18fc4bf49eb8c2627aa19dc07106752a1e3208fea92b314ec4ac41658a82059253fc53d1c6929f605280e894f70064744444982962d4a223c4490e1a111a0d6c2ed03591cc62e8873122dd140e28186fa94cf06948544a6385860b8a521c1930b7528ee1aa8734945b06943974a2782be15fa511c1370ace25a694389689127224c82148c991fe0c7c4644a018aa643324fec0e507de13ba3e0c7790f8127ae14f86630d2502de35986b5016d278e0b48dcc8d4b1a94801838f1f81278635f86b1060d12a636684a893bf05a45a449d98dca17da413c2a9104d1c7e516871f1b29274e00d81051f1d274624d83c2939b1b9c96f49b99d5e362a4dad2e91185264615e8e7092b719844ad8690848b085412249598ace38e2313c62712b217124bfc65f0c7125ee3718e1092db1c044b6497192e23fec7b8823b1fa525c64b8823304823db24b8cf65046e3f3a4b6c77912c90b362fa82cd0e590596083816492cb12648394963859a47ba4adc26504d618e24acc26f147608dc3114187830e08ba49bc0ad01cd24d61d9801a923f31dc27e8c7092330d741a88aec87370a9c12e826f0735086e312821a91eb130446fc6c105c522fe1198af6910f0af4839486d86a6421a185c30b0605214638090f690972a0c7218a88906b304c60c84fd183d209e23d86948e6f1b943bc86c2895f12bc39b481986d22fc240bc78d0c5520261d8879a8fef3e344a747f1999a0da464347d3861202c436147c18dce38423d1c0bf00351e6e16082c300351de6163877889a7137426986c28f0b126416a47798592006a3b1c13502e91cf691089488e6f31b41b78c0e8e3f15546bd40d381a6251238ec6e7093a0b2436146ad8a96412400d80c109791a961c383891f791a6e6da897b0aba25c2292cdf91291148e2aa8553153514564a28923062a235a274c317064222fa257c36b06d22ff2252ce8703e607bc0f18f14874b1b841d244418a8e2162054c0a901561b0a1d2c2c906090cee2a68ae8863b3ce49018f7685ab150429842d386d2370a0b2c4a10a65048623f844e81a7329c27c893880df01bc00684f500da151c09082c5074a034c322847702ca1662069c12101a60b5418e833b05a50c7600684f502420b54869899285ab0484069844106760b5457b831d1571110600684f5024214541d282c5094a13a4869844085ab0b1416a88d3063a2e8a16ac4af0d9a2e0c0cd8ecb105a413c3c68caf0ca20b5471b44e9824213a428ac6e706f628da274c1210a2a13a44ca45158a2a0d64252806d02420e941628547050613a44288ba50336194468987a31a6d14560908cb109d348c400644a581a6048419dc2c5216d034e4a9812101a60b1419d84a50a2a2bdc2928af70dce1b342748a3706c6206228ac8f111be18245b484e98ca21b341c6838124d642e471b44a591a6255219dc00d06760482069c00d01a60482220d22710a2273459f40d3867609240698136874b0b1498740d381a613e44698976867713d486989568243003427a806d0a8e0484322847713de1664356930f02cb20440998bfb089504860908165169a0594090800d0d36234c2918ba282cb05943c2812082cb01b42a38953057e0592124cb0d09f22c3a09bd2b51a0d048609083a5026e23820c7c3cd003504de0368ee5024200344a984f505964c3c27a8515031e17f437e4121801a048409b8b1b001a048409b8993057e0034090813700da151c4ca8cb10492307a166c6e30be5048627a812100da151c97686a482cb255448882491265048615f84a4801b01b42a38703001a) (ReplayFast.packedGroup 6 0xb8404b8f4d07c205548ec4a73955a11fc2c0914c8ffb39a426a80592392143a077c09508a243d47a580ef0ffa47540a5814d0292051c7a68f591e7e3d0405687b31856499c7ab47b38cde2202077c451074e472c1f1892d098a1ecc0a58149028e3d3479f8f4101de0bfc7a385d1110309dc7ae47b38f6641e47a247b388a209ec1d3920502b61ecc1c781e716c629dc7ae827707291ece0e881ff0f663d1c7ae81ad10af09dc7a64473871e059a149c29308e5215601a87ff84ea3d7201ad0f51e96014c8d48f4f05c200d47a281d31e8e07fc02c41d383a630fc2e887e12236470a3f6d0f51e950b8626287ed05c23cfa3f6c4c5099613347ab8f592352161c10e85690a12152c70742e185c203a23e6c09100951ece6238c4f1dd516fe11981d30521155e0f6838705290a4e23088010b7e0f9c11a8f530aae0a4c7ac476f83be074c0ee8f5b0f663d122adc55b1eb61dbc3d9d0791dd51dbe04b81dd16d119ae2168a728c1f10b47a743838a5a42aa05ec07d0b86077c8d287930f0202f431283831ea502f61b180bd08c619ac33685c303be215c0df8793240a1dbc3d6860f052a1b346c847658b86077c1d7866b82f611be1378f488707077c04083830cda170c0ef826f1e9205ec8d288570f2644a411987810e7e3d1432e8621254610b47a78bef23663baa1c1c66d0b8602047aa855b1ea20ee423786631e9a09bc7a491a50f261dac3c083830cba106c31084128cc705640a88f590a5a3d02237c3b90cda42b420c841b0c4211bc05e87690ffd05fe0bf8f3e8c5f177c7ad85ed1e8e077c2de827704e2198c7a68f49234a48143d6907f1eaa19c48574429a5223cfa1d5c15b0292051c79f8f4122da2aba149c453075621543e691cb0ff20f8c1c1839f00160e8420d82931e9d0eae337809708a6197431083ab07c6472c3fe838308e6106c2b98413230e005c7a08151029e3d3479f82ff01cd0eae6e98dd1073e0e8420984191e9e14fc74642938cde114c85984130a5a18847a091fd02a23d147a682731e8e17440e9865d110206fa11ac3a11e9e0e7c337809708a64b748aa93090f021e7420d82350cba17447a391fd1e8a39bc6244235874e0e841d5800b012e114c21487ed0f2a1e343aa862f046a0a4c1a7914a8ab719ac2ad81ef1cd5156e0f7866b0b8219bc04b845305220d643b2855b07c51d9633780970cd60a441ac85c108a61ecc1f3855b8fc2472c3b287fd23aa183c239836d0ab647e23d9c66f012e19ac148835908a61ecc3fe91d508e6155c36b836d23f51ece1d08f4f0016001433780970cd60a4411885c122e2481402581bf1dd63d1c01b87b318963d123d9c1f7066119ae22987ad0f521ecc8e587cd0ed639b43358383073e0e9c310841b08263d4a628cf4b0cde074404b8c4f1eb6314c3d890af18a23d32629c7e10e8e39b4002804a98a32da41398f46989f025c0e88b691e8e19bc0fc8f450046012c3a387b10522312e1198c4984da3d22623c1d103fe08147a38aa31e8931160298eea988707547a24c4182f631047a881db22dd31060bd90791e8a074c0df91090b7a0ba41f7801701cd0bee02c8053001e004c07384e31eb213846e98dd10e2e3d3417d8269213a08fa61fc5d1074211841f44c3d89c630ee38b8f588fab1f542794c398bba3b0261bc73d12ad30d645688b109fa22e2619d0a921aa30c601f80ce83230d4c15b819089b3136426886c289cf139c3614c2f91ca228405d88d8985b15342224b3b8122438c59d4c2b88a615ec23947fb883a2cec31291690ff52cee20e8b3a98530ecc1eb4a9995323ba240cc819121d309e46788c302be227a612c0b30219205e1ac835b13611f9624887e48b0711a42c147a18c92419a2f8c6b50d7e17c2122c245042a205c3d04c0f8396083a606c6e10df5162e2c58694848309046068eef04663bca606c23704763c32605ce3f0ded301e7a285b31e9d301629d8536980739d47804c019e26189478e42419de23c2c1208f1e8a73126429c4bfd8c8e21625fdc017093e04346314beb944a41c25f2c22900ea09825f1c5fb0e5a18da5eec3c720e12f564c4846912c1091e1fb8246979f2d944884bcd839618625e5c52d0ad12f1694182949787296c0cb8ac2977f04247024bbd863e231216dc2d905b63d825dcc2291cad2ede2ce8eb8976b18244aa4bb1853e071c1074b63812e2d8a5d7c6d906de0d547594a9f953e38da5d6c6430b4618e25d4c229045a06c25d3c549165529be3638a6e974309cc2fd4b93832e3b2a5c8c6c706121f4c83a80e8971f035c631424586a609125c6ce151be9216e008885a971700e403d47c18f82006a5c4c1eb03da4c542dd4535881614d25c3cb0319ce08546334b858e1a050254dc6c70e022a6a12fc70d04bd2e0e768854309fe2dc602084ba96df0dbc15b83368c571944315497f8b4625fa5b6c54b09812dae2ff86550daa42ea520c47714812da623091e89697085463783f918e9204e042804a8e33072c10546898aa6413c4098b4b0e31172630b86fc8b2f171c2e88f948b2b3d3c7a38f5108c205dc1d087308a5707c4027422b8d8e38f208dc11b02b6150c29584b70b32017436388a901820504873822a8a57046c02e89df1151146e3d8828c84570e74387843d024504963ac81668237165c08d843d0e0e150c0ad86c7073a)))) (q (q (ReplayFast.packedGroup 6 0x5ec1358f4b10e2054404c80170f1648148b390fb23aa087c08184590c42054a088c00b1eba09d47a382711e9205ec1358f4b10e209dc7a680ad1e8202c40578dd31ba216f42f38c391ea23d6c0ef8595022206fa005c00b1e9609a413282671e9a3d247a382f30f160d342de82ed23790d36179878b00163d2c1338f4704d23d341328f4905723d44176920885e702b47a0800b1e9609a47a682651e920ccc1338f4702f6054404c801722ce43ec10f81030c4218940a9c51308323d4a005c0b1015e005c00a8dd31ba2002c7a381531ea20bcc2f783f501ca073a179c1531ea2002c7a3801703920fba0a9c00b1e8e054c77581ed015a3d041398f4d04da3d24199887102a211848aa87b1069a0e1c43882f30b7e165a1a6c099015a3d040058f4704e63d341368f490666054443881531dd611841d687730206144c05781ed069a09ec1c38b6314d21c5c7aa8395051741b47ac4153815a3d040058f4704e63d341368f49066602bc1a6800f05163d3401a8f43071621c413d82f31e8a07dc1ca8a688017003c00581d103ba1322005c87102a2005c0a98f5908c6002c77586f51ea24c344388183a52e3d2413781831e991bd643885d1227246cc7a2400b82a247548e5915522361bd47a885d122de0cbc00582e926020fa237ac151230217668b185bd004a036a0a9c01702a611844348f5082a721c40a880b1015e005c8aa911b02a63d340a8801710d23d442e8818282a721c413787651e923d6c0bd8c4122de3bac2ec8f5082a302b47a080b1015e005c03e808102a6051c0a88f591e863d3413b803504d209cc7ae8eeb1e963d1c0ee85d916d23d422eccdd31ba202f42718f5b0bb20fd233fc1e11dd516560a88099002e05ec1999297234a040c22c878b0a263d4c8b384190c42087a273c3f50b2a139a31ac4e307e917be2f485ef0d85165e7ad81f91e89165631a8e9685f713342e886f483f7024444841d99e923d3439f912903c2495a0d6c1dd154905de3c991290fc61cfc8ba412584ce3d1a080c26b1eb9038613585d11eb900be0708f51006a3d0c0178f5b024a3d2c049817704ee09d41388f4d1e8e3d240a5838b0202171c8d2878f240a1d643d68167052a15cc3ef41779eb607647ad8f511eba17047a581fb04da07dc0e48f4904b63d141198b14824b3d6c7a880351e86099c134826b1e8e3d342cb85f502022a2c14e8389195500be0708f5120f23d140928f4b005e3d3c13383a104d63d1c7ae8a731545049683c8f4501c23d4401a8f4301260bec87581d103fe3d1c1c781771eba09dc33f8f4d08fe052c0d68573024a1e3a0bbc0351e860e3c0bb809322de1e3c90287590f5a1d7414a8f49155e09bc2b98f4d0296059a17dc27b20f23d1407080351e860e3c0f382fb1eba16540ff8273117f0e5453b42fb806a3d0c1c7827b1e8a09dc13883951e92096c45f40e185f60fbc0708f470bca07247ad81d9a1d6463c603410183b2077c7a281011e95038601a8f4307da138c79f8149098a0fbc2de81c11eba09dc7a682f501c209c43b68f491887446c8de41c1806a3d0c79f814914e6070242ad1891eb50246048809510a922060f0800290f746a460346838d0611fa438c093011e21567a180351dd51f7e334847e8ebb08cc8a946578fbe03821f3c4cd07cd183e1778f4c8b7f19b414a43afa5023d3a05ec26f04e609a47a48f471e9605ec307808f017a0eba264c0511dd50c960bb81d522390b861778f3e812f16242b74035a35200d47ad91b3180d00d604b8f5105c200d47a64097812e3d1c0ff87fd0026014204bc0971eba462417dc01300a5025e83c8f4500b2074417d8f4d035a48143d6878f0eb6427c1038f4b070e0bb40dc8e6b1eaa132479f8097064a3d5a264c2fb1e9a0ca661e887a864b3d3406c815506060c9407084c9208a16247ac403590aa3d1c01a805885c309cc17d8f46851f38b47a940db87de0ec47a7409782aa0e1c04b8eeb011e036c0f68f4723221ec414a91930cae1ffa04bc2e12366014c02c8f59002609ec38b8f5d07de46240e4820a806b41e47a281d1035a48143d6878b22ce081c7a5838702ee00d47ae809704e23d2204bc03520f23d142fe823304320a3c1468329012e3afa17dc2fb1ea200d444042fb84de3d2483c8f4500b2081c7a5817703a206e42df81bd0f16459c73786210f1e1d7413b8f5d0c4a3d4c716872d0c2a115c8d4872d2156126428984c51c5a16f495183b91eba06e417d91431e7e1bd47a083831eb213ac0ab85110ae61592307c5c3110116fe1748f4705e221c479f41c38c1e11f2003c15505ea475410b9205000e070a2adc66f012e09cc1378f471e92156c3b78f45234a42942df4c2b82f644e41d78f4503a207748c78eea9447099c1348f471e9a05ec17a86f5838644ac04f44579eba115c230846308ba3d547a88f591ea60fac26a8f570dea168c4bf8e7b0ace11fa37ac4d5254642ac896856708fe1bd432d8a231a5d09fe22e827e947f096c11981e9147d2abe334866f08fe3d5217fcf3f05fe3d32556c4e31eb107062628aad0382170c7ad907923823d12556c78f213e0bc407041c185e20702539c1d1231e310a3fec5e507dd16ce4198e7285c346a47a785870ffa3d446e9821d14e63d5422983a100a646cc0078f4524ce16cc79f8f5b006a43d47ae8f4b04ee) (q (ReplayFast.packedGroup 6 0x1f47a4404f84d63d6c7a5887104ee09c413a8f4d1e923d1c176838703b6442490291290f5a1cfc14682331e8a41e40278eea80ff05fc775404d88fa151423f40019dd621c47a5807f04d6099c1328f5d1e8e3d242e181e5234a00040bb8f5080033bac4388f4b04d63d741348f4d06523cfc4388f4b04ce3d1c0f2826b1eba170c1328f49234a44a439f878f213e09a47a6920700020132050c3870b7d02661d3845d229e0f8c2e88f47125a131404c80b2813f04547a04099801621c43e7815501d23cfa03ec26d1e8d016e3a387b10e7e099c13a82731e963d747a6887103e231e41b685be80ab053474a400b80163cfc02a8f51013e3d0402d846108be11642298f5d1eb23d4c7aa852d20da3d0c13a826b04ee3d1c7a58f4d005e202c775405b815a016c7a380551ea2002c79f80a100fa02bc7ae85d1000e3d34134826f1e963d243b7855b234a3d543c987e31d3230fc7a9906b1e9d01f6056805b1e8e01547a8800b1e7e026403e88711e960444135826501c63d747a4876d0ba2310a057c0ad00b63d1c0058f3f013202d2050c0ad00b63d1c0058f3f013202bc0508f5d016b09dc7a681550ac10286057809f1e8202847ac852d1ea6144c056805b1e8e01547a8800b1e7e17440038e9d1e9a189423740af815a02847ac800b1e7e026403e88711e960444135826501c63d747a4876722fe02ba056c05b1e8e02847ac80551ea2002c79f84c509963d5c056809110e23d547a58585022209ac13285691eba3d242e891bd0bf202ba056c0551ea2002c79f84cb1eae13140508f59015a052474d8f42816307845b440ad80163cfc02d8f4705e2002c05a8f3e80b702847ac826d1e9209d47ae82671e9621c40058f3f04e63d340aa92dd00b602bc3e7877d013202b47a1838b0ebe0554262817d0ad102be04f8f4100aa3d44289852d1bca3d4a056c26d1e92099c7a5887100163cfc1398f4d02aa4b7402d82751eba02847ac809f1e8201547a880ad098a132c7ab8587179615a47a985131bc902b61338f4b10e2002c79f82731e9a055405740a181423d1c13980a11e8e037c7a680551ea202640058f3f0162055c2668216814302b47a580551ea202dc7ae85d100aa3d440058f3f013209941348f491e9a0bd4050915a816f02b41358f4a815f02643af40ad80163cfc0ab80551ea2133404c88710ebd027e056809f020102b67a58871013e3d740a88f47001603c405b8f3f029e01547a8809904ee09c47a68f4905ea0ccc05680af0206117c22985131eb23d542b8856d093a474a04fc1511e8e002c79f814f00aa3d442e8846102a63d2c43886f501fa3bac17a809f1e99054e02a8f5102a23d1c2e8800b1e7e053c04c826504d23d247a6817b14460ccc17a82fb098a132c90480fd1eb23d5c3c5809121f63d548af810281fb01547a8846101f9054606f815100163cfc136827304ce3d247a68f4b05de02ba0a8c0551ea211843ff40fd80163cfc0a780b481bf21c4059c2671e9502be02a8f5100163cfc0a78099042e132c7ab84cd1eb245540b1913d21f603f41998751022e11241bf81d71e850156059800b1e7e015406f409f84d209bc7a58f4910e24c1202ac0551dd602bc15c80b300163cfc2f685e504ce09b47ae8f5b1e963d24139866d10e207c47a68155013e45541b287b105290156059800b1e7e183c0058f3f006a3d0c0a480af057201542de8269039209bc7a58f471e9221c461540af8166002c79f860f0572005c1378277015d04460058f3f04d23d3413382f51e8d037e1788f46816b02648bd40b3801e311405a80b31e9502d600b83ed016a1db484f911b0e8a044406f8f46822321c493d852b1e9e2adc7ad40df83ba0ea40d640b580163cfc04c84c501bd02ce0058f3f0132005c133826904ca3d1c7a68f4907da0fbc26285bd050a028689591bc813f027c7a580a1024902c600582e08143002c79f82f502f6027c7a581550132005c050879923aa087c32d8100813f002c79f81550132005c04f8f4101623d4c0598f4705ea02843e491d506e62fcc228845b06fe3d0c7aa8f59111a041c83640b39ba2374c04f8f41016602d42f782b88163027c7a080b50166005c6e98dd101623d1c2f783ee8163027c7a0800b1e7e055404c801702f60bd405087990f92475410f821906e6188413e838322123d643c78563213e0a12050d185240a038c42291bc813f002c79f815506c6084c04c801701e202c4081851302a23d1c0bd809f1ea642ac31085eb0142077c42a8110813f02640058f3f02aa02c4081851302a23d1c17a824d1eb205ec00b815307ea131410b809f07f6279a0a9c5bd04fe46f47ae878f0c5e49bc5f98f4282a3002c79f8155042603c40a891550ed209d47ae81530b7a17a42f28e771eb63d4c33686250cb9054e0058f3f02aa026400b83f5098a0bbc10b415184ea04467ae846308ba3d647a98ab31cee1afc26f40b180163cfc0aa8213002e1dcc1d680ad1e8e0fbc13a8017015f115c1f640ad8eea058c3ce8771240a05ec17a9255037a09f43a8400b8132005c6e98dd1015a02bc0588f4102a2002c7ae826b04ee09c47a58f4d1e9221c4199811102a63d4431a8f5909ce3d4c28c845b2289054e0058f5d04d63d2c13a8f4703b609dc7a682711e92495c0058f5d04ea3d1c0568f4104ee3d341388f490666) (ReplayFast.packedGroup 6 0x2cc7a7802503da00bc01b8eea809701f47aa82731e9a09b47a482751eba0004438802f1dd6012c55b85e51e9e38b40128f5301be02da025c2751eba000403e8f550cde09cc7a6826d1e9221c413d802f1dd63d6c34981f1151e008c0e48f451c5a016a01bc7cd0e8e0e1c3d88e6a806b09ec0178eeb18a219bc01a804c8047008c0f4823302f2012c39f874723461ec47378219006e0a341b386530f9d01f61368f4904ea3d740008871005e3bac03e8f5b03e219b40488f45105200dc31086250f5a3d4c8b8866b17de3d3a048c00104ea3d7403e8f5b0cda00bc77581f104e63d34136805b01320244547897f1c5a2a2c2e08f50813300bc77581f104e63d3413a8f5d10e207247168f5101421ec46294091805e3bac438866b1e9e2fbc3a387b10aad016e0c28001005e3bac0f8826d1e9209d47ae800b1ea6189402d8bef1e9e010c00d83b1076e3d4431e85c1151a0724693407d84da3d241398f4d04ea3d74000802f1dd6374c6e8807d1ea2179492483ef1c5a0ef47a9845d0c4a02440fc91c505d2273417e8f3f02aa464a048cf4910e200bc7758f4503d20e1c21f407d84da3d241398f4d04ea3d74000887108c2026403e8f530cd60ecc216906b0c420f54331804322aa3d143ce8e6e80fb09cc7a6826d1e9209d47ae800110e209ec312807d03a207e41c38b6080fb09b47a482751eba189404c80ad000200bc7758091016601f47a240b3830a010c0d991c4813309d47ae82731e9a09b47a4800110e200bc7758f4f004a037c0598f5301321cfc96640df90e200bc77581d103f2012c7a28747070e08cc28d40b3805e3bac056826d1e92000413d80b3238a28fc7a240b3805e3bac7a7802504ea3d7423082731e9a00040598f4303da21c40178eeb22c6037c331828a815b09d47ae846104da0004438802f1dd616f42ed81c9015a3d4c0708f4f004a0e840488bf481c3040c4bf866a815b3d747a483f70c4a18f45468091805e07b4775404d90e200bc77587cd003a001401188011e8a1f840c287b1036208c414840358cde114c438873f0e92453c3b5829280033d2c092802f1dd6078401a8f491e9602b48d291290e7e00047aa802f03f63baa01ac2651e9500067a580ad00023d6c0178eeb04ca3d241338f4702f600d40e88203037e3d148948023140d00d60008f5b0122099c7a3803504ca3d240bd868b009e3d7405682ab04d208c47a6804d0f16459c10d92551ea63d047168f5d175a0e0c61d404d805e03bc775403580023d6c345847f13be013c7ae82651e920134745841b015a05ec13480351e9a10c421e8f531e9e117431283a308021f9c3f492050f3a46f41b7821e812302b40008f5b1ea20244027868b1eba03841338f4708fa013423f89df01fa106c23082651e9200d42188f530c4a10048c583e2806b09947a482691e9a0dfc0178eeb00163744844810d03c200d207ec3a70742070c7a940e1824a3d440008f5b01221a2c0808f5302063d3c1d0804f1eba038407e4103885a11f2080cf51000202440278f5d08c23d6c34580ad074e0f8c3ed80fd22ce0744155826504623d240bd821a81fb1184398817b04ca3d22077c1e1234902467aa82671e8e3d440568453005e3bac048888081c300bc33f40ad84ce3d1c05680e11ea102b60008f5b0b7a02b47aa868b07e611fc7728618815b00bc77580011eb602b41018f45004607441338f4704ca1f3413481d8815b099c7a385bd00023d6c056826b1eba17447a88e2d01de3d543458e8b20de0aac0268ae881df099404880011eb609ac7ae82671e8e17447a885bd1c5a3d4c7a480db016f11741d1886b0ff502b615080010b7a186c7ad4001824a00042e18100800300bc77581f3005e3bac1338f4704ca3d2400080a3908e4692028caad1e7d00de1198290806b028c7a0402f805e3d6c8d9887a805f00d47a180b71e7e05240178f55012201640e8820703fe08147a58f471e8a0e3c17891bf0f1e481488d87590f5a03f414a846722a900be3f685fd009e3d7405b8f3f006a3d0c0178f5908c641e47a2814910e200dc02881ff1e8e0bc419240518bfa013c7ae80b700a2004c1f687fd015900de43885fd009e3d7405b8f3f006a3d0c0178f5908c605247a88053099a004401b91d91e9e30fc1d08f4707d207fc2de8e6705d2073a05bc5fd01c6131483c804f1e8a3d7405b8f5709b643d402c91a91ea23d2c0ff8f4f03a63d1a05bc5fd016e3d540278f5d005e3d6407790791e8a00d47a1857721ea3d2c0f380fd0f061ec43ae8f490e2e09bc7a640fd90e211ca077c0351e8605340178f58816f038c01a8f430016374c6e880b7029a052c0a38f591e9a3d0427184e51ea203bc7a983ab0a5a104408a83410f3d02de05b87ec81c7002c07440b7816e00d47a180e31ea20e3c7a18091001603a42718f5908aa44fa071c0351e8603bc7a980e31e9e0ecc01b8453016e02440058dd101fa08d43e78f5d0ff211b420d80e901ce428c4b68410816f00d47a1800b0af215ec05b40fd806a3d0c1c7800b08a603f48e592fa81fb02443bf816681c7114c048800b074203a426291d907c1037e0ab815905fd02ce059827b038e3d2c1c781ed02b60d8c45f40b79eae499c7ac40b59e9e00940ee87b316760a3a057cf3f02aa10a2056c1c11e8d01f6011887100961cfc8d18e6f16d2))) (q (ReplayFast.packedGroup 6 0x11be3bc801b0b5641d2233c21312fd11862488e3a88bf2014764440389fe100c768445da3762e9222dd04f1d21116623b869488af421c2a792b888ab07f4224c26d04b50bf617e8984887f261c4a1815f116d10e624c8e3915d613aa216c4d715d638e2214c4f109da0ee4850440392b2159c52844019dc20d441af89f684e31afc35a826d04e217ca1fdc9f107f6273a1ffc10d0a6d0fee4f8835516f50fd6363888885c306f417042078bfe081a1f3c45f07cd0fb636b872487d31b1c3f243e3880e2fea1f0c45907fd0aae2a182aa824b1bfc09243cf88a6220a1e0c64915a50ebe2a4851c875b41dc31343ab8c8a29021d4c6ff16b10e9e1538b428737007c409438b8a7a36f207ec13901f90e1e2488b8287071bfc35786b70cce17dc38090ab04ee00b21b9ceb10e0200b437f90aa86db191c1cd436b85921f4a1b3c6dd24690d96007883a869b1b2444343338e022592197c63f12b50ca60f88956858f0b1c5174327807e433a192c0cd01a2010453f42ff8a8a166217ec8b512810bee1e384fd17190bd62ce88370bfe4a3476f42f38c8e29ba170c2e100d90bbe2aa8a791c8a289a170c649143d0b2e1b792768123120491980908573191454d42ab8a0a12f2149d1351bbd0a4607c8a30851f151c860428b870e218a142c0a107a9067e0cf874e84ff192484442618dba4322126c361111509162a2909a846b11f42c9423384e609b41a242298336393210fc21f1b5219646d5421f8ca219546d3421b88c21744410414b829a052c449421986c2018c82d824a81c30a04070421788162e3c25080cf008200e454342078b3a48ec3cb85d283ff18ec0fdc2710c6d07c64a484f9129507a6292894e83bf152425d41d989de029436d41d7a2260c1a0e9c2730411070e16590a88383141437e41bf87f2020c31441bd8c82287a0d9c2b7251d06b62ba923a8307066c41787b5149a16da0bfc02f0d7a2d020bec40f10dd05ee33e870e82ef05dc4d7834f135905de1ac835313c9059e798841f1e5d058e4888315126500460088015019d056606280bf143105565408a8282a7185487e4151811e451c1c78bc480931f342298048829f00fc01d8142808b01144964149878e2ffa0a3c0ab16f90496321885882230af44c8896e8207191c54d4101814e043a07ec03900e903ee00c822f04e2460a077c5ab005d038e00a800f036103863058655233a3ad206fc6430452098206dc4690ce502f63229054816f1bfc71840b5879e45aa059c939112902be15e90a91bfe06ac072801a815b192413140a3857a225486a8397060a00fc75140a1802e004c066409f9aea15546c74099a64a364a04bc31f1215024635986c1060d02066dd85a1078101fe2d1861880fb099c1cb405b86c241ea028c3611be5013e35a86b301922db417283c5148501362a58fbe80970d4c5bd403786b21cd201ac643045218ea017c40b111d008e0d580cb05c9007635f86b10609002e32785a10489001e40c836b06de2492002ce85233e34c2001c64116ad00060178eeb00463d1c01b80031e7e05547a6826f1e92000439f91291469000e00580e28003002c0028f5500063d440178eeb0002008c7a381dd000e0eba005c02f1dd600040118f4703ba21c40058f4d04de3d2400e85bd014500760058f4d000a3d540018f51005e3bac00080231e8e41bc05a400b806e000c7a8815502b20142003c0250f99001600280031ea200040118f47005e3bac0ee8871000e013c1388f490016475494b91710b7a2fbc06d400b800e000c7a882770039001e0018f51005e3bac00080231e8e0774438800b0b7a41bc7a780250e66000c7a8800b0b7a0fbc1cf83f3000e3d4c7ae8037003a09bc7a48625006a3d6c0028dd31ba2100420d847d08f61a140258f59029a163c7a1404b89c61624893400b800e3d4c7ae80031ea200dc00e826f1e9218940118f4702f60014000802f1dd6077400591a50f161e4c8b3917f0f02087c32e83270cd211f420d84030a2603ec04f4037800a00040118f47005e3bac0ee8871030600040118f4710e200bc775800500063d440ee85d8806b001c7a98f5d00063d44002800100463d1c0178eeb03ba21c42e180bd1e9a007463c832f06d61ea42df401d9e9a05540ac814b1e7e3d647a184e3012d001e0018f511c5a16f47ae801d1e9a000c7a8872d000a000443880231e8e13140038c3d1e7d00760018f51005e3bac00080231e8e07741378f491c5a16f407091a51e9e44a4012873f035900160018f51003a00147ae845d051d00160018f51003a3d7422e8f530002008c7a38871005e3bac0ee8005015e3d3413784570e59007600080231e8e21c40178eeb03ba00140578856800b000c7a8802f1dd600040118f4703ba002c6e98dd101ce03a417484e109c63d64231845b1eba3d4c02783b904e23d2488491290e7e06b45f7801d1e9e1de421c906e8007002c00180810009000e0118f47006e00bc775800103ba21c40014005806a4be400240378ba2171c0278f5c800b00040118f47005e3bac0ee887116d23d7402782710b8e3d248d2879322521f8c39f83e5000a06b201ac00100463d1c017807e804700040178eeb04ea3d7403e8f5500963d4401185bd03da00d2011c02f1dd6000443882751eba09b47a482731e9a01f47aa804b1ea2008c7a2827b18a2) (q (ReplayFast.packedGroup 6 0x89c63f834f06a632c458d87930c9e0d4c58d8c1f06de1b646988d0b0a821c046f183c10c8608f46978e15112e38da113c2270bfa0584331876906a618ec1e442278366249c11387930f05089e1a98541208621dc3e1832d1826342458682b706de0b2c90b90ef112634141138d06865b1b341a987010d921bd4196833f16321e8467e433f86de410c43b8e150d9a1bd41a985410e021b2490b833f04a21e8458b433f8e021b246f1860f0c862c2a196c1170e0219743c042278c9a153c5d6822702ca084c317833f00d6031419641b3885e06cc49384378a4a244207cc0f9086d14961b790d71c660ce44a680f9115110de5259086885f06cc19bc92706aa22a20d9c5f303660584331865706de1e4c5da8d0b1a623474217848506a62c6c3c584eb0f0e225a0d9c5f303661b4c6858c1f18fe347436c82b706de121486b91fb086e413c71985530b36167c38d83371a4a34bc326821302d218e432085248da706cc2f9879320ad18b636990dc836717cc3c981b31a62307c63f8d1d06de0d4c58d878b0c5a225a3c9c293186d1e3e41a829382d20a4a0d9c78f0da61bc443b8875209e1e4c264879703651e3e821878f10ed1e2e36c8e37140234bc3c58d248c5b342c2428805102a385476483c50c6a02e431647978f1e0dbc3c9c815100a31c463e8c751c2a1aa42428ec9078a31bc05c854d0c5a2b8c4698c7b0dfe19046f1462d8a9a18b20d9c353036634045888e15054606940568550836706cc5868a01054644bc68141b3900a1aa42428ec9036602e42cf84eb05c62c5c58586bb0c8244ca3c7c815100a304c5f88c170f0238541a984851d9215341e28ad1017218b23c5c6430a8e1bfc6f1442f9a16307c68e82b70db21214217478392660d3c4934781982630743bfc32b18211d4e3a98a0a8efb151484047698cc60d3c329466d896a0b8a1a2c7690cda2dca186c2c50c8e0bcc1a28347153609b493a830c8eeb057c0318dca8ee70c6c47d467f8cfe24ca3b8c30f12651dbe50484c885370a6c4a8408381f2122c04145d985e617623b6c04320911766363854b0bb11d663ac88108bdb0f142f6408381063b1a264c76d122104be15181a52152326c275839d055a0d8c05c815b066e04bc10984c88edb0c64462476b905a1e347b745a18982168424b84950356068c00d41bf9a2633fc50b81bf1a3915d62a58e1b097a125c0a1416782ce3be420e84231ded050e08a81428987152c70d84bd0986125c24a81150ae91da61a8835d15c515d62ba83d48ecf014c10645778aee31741ac8ae28cc7198c63f4765979a08423afd1b511510b9600882e48ebb18343008a8a8eb3043c08080e31c0d1d4e50b84f914191d461af8dda861f244418788fa862b0c54462474f84061a42292ccff0c6a151c3a78ea7017213d45a4859900ba1194292474f8c6a493a3a4cb53060d1c5e6988cff0c6a1c5c6924747902e27ec1b08af684ff09fc0de806e8e7f32c41ab8ba48e670d5c98547318a12434a368c6c9016d147e3688483056e10bc28f4725911643743ee86970da63b7c608432b8c120f1c19586f48d33192442c42fb878e0bec195c6970d320cac2da471788d240a237ac6a91be919fe47d831b1189189e3138bf08c5b01c419d814307ee18b233ec6c9017919be2a68b2a8cdb0d4c1a88ab88cd70d4490d43718c820dc2331c60918f9197656887a113b90dc61b887910fe616dc109859b0c71196e59681888caf30743048c1e8ca732bc3048cb087f30fe4714464f8bfa058431dc1a505460b9c8d082108aef0d4c1a78af68a6b150408485351bba03142bb4635847a342a317c4a115b2006a29ace07057e042429a814f1bc248ba314c40f0d85189e1898b728c1f14fc1fe46038c8a420a2fcc3cd03bd17de06287a28be724cc4ab83171221059e0b38ef4879717fc59443a187420f2a2f8c6410a8a378a2f6ca250b7517ae1e290988b43168417245e9819236dc3608b6c8bcf03246db86c109790a461aa82908bb302dc03645d38c8a378a2e3c6d7153d170e09d87768b7f1b048d845ab8a7a383a2d0c6c10981165e06484e2815b01c4056442f885e3a9a2cac0c911be2db22c4c1db1e1916163238de28af716742ff85b48aef1b04250822d069515d602092708ad326fc1af8ac88ac717f410785f7055200122b0ca910c0634aa2adc043154d155e10f90268a5f3f840f08f208a5b1afc35a85f704ea17c2295cc6f08d231f2272c3612131138e2a584c2899b138c339446d802e4354429889488a329145e1441f960239e46d543e7a14e13945e8416182c234c43058a9083ef07dc8c7415782ae133432b83e680ab15e402a406988a2107c236875300d114961e38fa48a3b27343e0451b9f363e843128f9c8943128424f801a8a33064c56b44ef86aa0d444eb42278c8616ac113863889db055c56a44eb834a0b9a1e7c4f912d502561e78bf9107d0156228809500aa20f21a0c3411849139e0428b6889cb15745e344e3883a18a2270c3511359047624c84ec813b0c4c47f408996b62b5c5aa40658b52103431e4027804e022411b809d023a019226fc7f712ad0f861f0918b1259135e3608495092e157c6db444b878e14bc76f440b88964b1422241bf891603e40df40038816000a123c849048d117e22f8876899711a433c44c980ba096a239c6eb2415) (ReplayFast.packedGroup 6 0xd841ae89c28f030d84952477ba24a08423b7c1c9047d1da622b8bce8ea709ac10747498152033a3a1d04909751cee167835d0ad11cde1d6802c8e671a6c023cf751e6e3e9c0238fb28e4b1b9c4fe415f9166057c4c1471d952a09dc90e471b891e02a237ac6f512cd19f6381867c8deb13e44b946d38c8a11dc846466396060d4c633465d86be380232bc4fb12e5194e15e8c330c9f123c38e457f871215fa261c53b0e1d05de0bb84c306aa0d84570462d8032004c0d8462b96a60c0a22bc4570c0225422bac57506ba0d4451e46278b562d9c554460f892614f41ff80a70a6d18365a6851e8aeb293c1a98a388acb276c52c445788ae183446245638d8e1c0424986c28a731b1c82487368a4b004c53d451f861213c615e80e9014a0b8a217c0cb085d13a61628749068d130e1ad817686430c84462446f8bee435222cc38708b1118e5b884bc88c31c34347445987aa118222bcbb508b246b40e586e50bfa115a22ec57120c511662fe82a90e3246cc6074429892610a222bc2bd060a10e6134823e886f029c08942918916157414844358dfe11ba217c0c3003510a63638701010e210a1f4c2bd21aa32841b7436b86d632e21e4c1c5034208321b7c55f11290cfe27489b4866f1ccc891424d976a09345e742cb8e1a12ea126c955009e1cbc0c986cd049a254c2cf8ecb153e20b41b1878d1b5e084c315424d809e1cbc701803f03260afc16586cd0e060cdc12686f109ea0cfc06184c911c222a420781a106c241241b787f707d20f067b0895086df17ac71d433f8e7a1cbc0c987030be223844a488a906c23c1c4a3424d90f2238412688a8866f013c70186cd0be603244a4833f066e1bc219fc04f0be6380c06489490e5e064c3668877105e16dc34e8e0301721cec19bc29324410cb624d8a20862f0afc85481a91022380c17fc0a7019d0be682485f88597013c5e78a2d09910a6e1e280b916d9089e32880da81f30ddc68640f389ae12f2027c957005f00bc07985f30596244418988fb005e03cc2f9891105361bbc27a86c9124e22a41aa82270a8603e405b894d12a6013c53f859f105a371a113c92711521dbc1aa83630652149429d822685370be449388a909920d546e68525209a013c4f5887505350be618988fb124e22a41aa876f09921b24154894904e6436411f80bd0bfa1c92165c4c9047b05b46e64227a1ae47e4719845681f30d5407c41b38c8a11620bfc4ff08c104762b3811c81eb11dc17f40f38be60a4c0798911129e05fc4888313005e17cc07986c70a9602dc36684c911f6254c50480c90b2a0b9c17183c5235206a435a86bf17d609cc404856281e717cc1498c37005e17cc14980f5129e1b3449384c906de37340ad8bab0a9e154c2aa894d01e6252a07ac02f0be60a4c60c86cd09923734504815b06c62eac2a7855301e905fe2a584f51f1a37b40648b64825f0d4c39a40f58aaa305c60a80f38a8238e424c87850a2224dc21440dd8c8a44ca02dc215049d013e1b7904f1c6643342a7804f067100be0178956809f03c4554402f979e2ed4488805b124e013c017862d09ea149438084930a7a386c53f80c307fe0f6c21a8de280b72ed4488802f0192152c027805b0c59013e19b804f01ba0d4447d40dd8c4e013e017854b122203244938353009e016e27a85e709c6130c25e85750086135c0388aa6809f03240278b1909d61322027c36f01921824165904321de224c90b887710ea1934417904f009e037402d8b111a2e03cc68c40dd819228042ae80dd1626347c69080f3975a168c275826d241903762a58c8d1a1e2c3c37f8c8a80b7124c5b683c51c3216ea017c957005e0274017891102fe00bc4888add01e6016c07a8911025e037482b412f81e6016c07a8436813b027460940f5805e04bc07a817f8626117207ac02f01e604bc82b831301ea0632097c02f01e6195c82b878f031903ce0178225068a016c3358351172e2e8c5af86cd08ba0dbc07a86f5059643bc90b80f3172a2e7c326890900062e6a07ac293241503ce24286cd0dea224c39d8b950aa602e403889df1739016e313802f8366089c0798d0b1a62307c63f87050f8e421c5b780f1042600bc50b8baf0c9a19543288d2b1a5e168c0bf863d175a08f467f83f700b62c6a017cd0b0db20dbc38287c7210e03c42a0802f06521d0c71c402f86de1b648438b6f01e2084c8fd90d70eae153c82787bf1c7214cc71b8d130d7a34bc882802f19fd03ce0d9832d01e60014591860901ea348c27a84f91a221b8c4ac856715d6047207ac0f316460cb40d982270cc61b3473186090cae058418b86530a3e34441b790d70e0a47ec719877b0a9e421c0788e390a7214fc1fb812f12be33f402d8b1881e70cb411381b320ae13d436683c101e6304c5258a0b16de084c84380f106de34248fd8baf0eaa153c32686550ca21e546828d070b4618f40bf8bad0c720fdc6788b0d0e1a109c11a8d0281e706cc196822720ae0f0427a84f907920374691833f1a210376525836f056e13e427e86cd0a26421c5b780f1085e1cd45d780f301ea47ec3dd84630caa0c642b2881d230a481406e91a505f110be3a9895914210f2627a8835182a0cfe29d833e878313d4638891f09f214ec639833f92b2159c558843915d60ee4278432d976a0cb43c985f2865b415c113c3370366))))) (q (q (q (ReplayFast.packedGroup 6 0x24e42fe8be90326055c27a850d0a12185c2c685870b220e5c4a089370f3a19143608acd0a66250e4a4894725e625324a0c277025924e62fe8be902ae0aa415383930d0e099c3728303126e1ecc19488db924a229649188a511b60d8482b47b38f66432249bc50d0a1216343ce86bb10b10c66462895706322442496ca8515062cdc548409b83b6078404d492b910e07b4444484b909624a649481db03c23c92494cf1903da3f92492c92505e20bb47d149259c9e3fb214acf911fce3ec47b480271fbd077604781dd250a0a5248fc9750aba25f23f6c6f70f671ad43ce415782ae254a15dc2bb07ad07ce13387b282af1b240f986eb0ed214341948157123e1b943f690a905ce1aec019c6b50d7e00cc3a447ed83a20dfc16781f7040a06840d28317045e1fb248fc86902ad234e00b8013019d17be34d903a82af07cc12688d303e61bac194850d0ed2055c3338d29207d055e2de86eb065214343b486e51f521ca436482e921aa0af4410851f055a02ac2f789e120660d8c0ab889291a707cc43cc6eb0c320d9430f47ed9f523fd417887ec90af09ac4b141f383e6255a372c5a7057a21121cdcf3907363dda225cd311a1634ac2258cfe8a3f0af4372851e8f03344c50b8b1b0f0234922f1c5e314be006a400c93111e63c8c49142ad8d92215a0f9c80110d20ab478290fd0dee1ad485491c503e6189625288c483e71bf437b86af0d6a42a486282e3007e033c5f4858d1bc6095c07141e3918a07cc0f1452f8b222fa20f1c87903c6221a0f9c1f303c214bc7fc86251fe122fe46288b583da07ac0f08fcc86cf09cc1b348918f3a1afc16f889081ef2fdc07b42ad8bfa2554156894891673dfc76545c7951e171c542409b81363ca43128f1e912309cc553801304ee0d9a005c95512a223840058926911b008400f80009097212c54248899fba3c9c7f14801a392200431d8128910f300478b4801a3922004094c12912a9074e0e9839691070eb41cb48818082010c173487b82da0e7243ccf351e42189479e487197ee0e6c8ac8000848f34c432584470dae194412387e890df46cc02980cb05cd13062a184970982032c039486b896e20ee1e6883a83bf152424b81df097a0f3406185618ac213da434d219231e0b9a04cd3250131183644a82bd0c19219e0b68be890c71afc1e143e98d7e16941f44857a1aa208437280a8855b252c36b82ac8253254409488e0855b120c15687e8813336042ae809890ab307463e8f23163119e64338678908f09dc5d04845a1520b8c01f908484a7380c39782bf02021d64129834a90870bdc30f4841a1fa1b8415e80b3112a06c40fc851e90030a8c27581a510022212225c5ff0b3a112a41fc419075512262b88488907b153c828829f1465052624181488afb1a74256414d88d2036c2c191e30cf215f40a69106855b167c417928f1d960ab4712483b8ac20b8a271c3c50172138a41bc3eb0db7144436d483584e609b46d747f3997a03242ad85948ce7194415a92171bfa1084339471b8e36033a3aec34f06b22b92351caf906a6317a152c1a50c8e0a9413145d98d921a8a131c25d04c609b45a245618d821fca27ec7030bb10bee27e82fa84ff153413f453b8eba1582201c53b0805060e1ae81828f070d4c3c145f18dfe17c2301c4770c05179e2a585e6875f12541d740818cb20202414c6c90221208615e8c328fff07cc5c4415183da05423c2c64317c91bd637a898e8b4f2cf453180ea85ef13ac06582a305ee1e143ff826d0b4d2076470880b06b20d4c27e8c64903303248a8481586b20d3c46e481391c20d64499480b90162bec1a98c6090170d641a78ae68edf1dbc582835318d11dbe1ac834f15e113e649484f912550d961b281a50e5e1dba400c0390066115410447ff854613ac0d28cbd01961e1403a845489e31b8c35f84f10f3502b614b80ac85ef069417b826d0f0b069402982088ef7104c307476f86ca372401745a7834a1dec7af40238d92008c97f436586ca184c14f876e87d3169c3c24365849a0af437281cb061222541b283e889e30fac2fd43e9857a1b940e5830909e202cc15e86e503960c141f48a1907d609dc91247fd81ca2f6c27b424d8dd609323fdc499079a16523fcc443169103ce06480f28fe70b0421780b50f351fb67ff88411fe91fa6328885f112e2c7c33a44978d82125c3f3c49509ed1f9652e835114e91f8e1a9835d16fd1f7e1a888dc8fb714b417147d392860d5c485448b89164a3a1e7c3cf12ed1e5e3cb89a906a6270a3e7cc1909fa24523e6c2231b5d198e3318359069e2bba04fc09f0aa635f23e4c7c913760d5457747c986c20d4c4f947c38f8626ec1ac8a028f870d6c1b08b028f831f041af835d132d1f064cc836114711d6615f87588f770aa43dac20f0f6709cc1cb43418682035c17144998f5206a40d087a282cb12640b28ace8f5b1b0416186da8f5342a417380c50f351e8e3cd85f705c51e861e38fae8f3b42a4171879981c630c2172c2c105c91e5e1b0835515691e562308277072d00be375802e8f272c641b08a148f1f183c70d47698ed2115c3c6c6eb0be51da622b86eb005e1d843b4478b95ba24823c3c79b0f0b10bc1714563892214f429b8c250ac51d463a8834f06b22bca3a8cb0706a631aa39dc75113620d744e345698ad21cec1b089d48f07) (q (ReplayFast.packedGroup 6 0x15cc36483f1046e1cb4223864b2112378c54d818708e21a9c39385c50c461c8c20f802b01162d2c034423783a215cc11b851f000a199c1d59039206a40bc7bd8f3d0846114c01590e4846f07441bf81f504da072c1ce80050cce0eac2c380e920723dec800900d20823eb411b84ec87e315cc3168161169a11c428f8de307e2199c325841b075640e481a902f1ef63fe479e845300560784872452f8a5e219a1bbc03310ce14142f1861f04060e5c1bb804e8ccb25e42ae89808beb491c8a445e38c3e18640fc851e81fb12dc07e45dd8c96378a2e3d1c9025114b63ac804e843715ac34d90311e6e40f47f981e1043503e607c804e88631a14345895b0739078e0f1895285ef0fcc21883c2825304a44a942718ade0e2a12ec72d0e6e178a12dc61f03620cc400c885681ab05b41cc408580660bdc04288950e5e0cf406a861b05c903f60e1804e81ab00cc04282e7019642a435d833d05ee03542a1877d04ba1414421827105320e7407e825a81ab021417380d50c920a641ce839701fa0e56137825a84bb1b040e184bb0c3e14b206ac29904ba09bc0b68394810b00cc17b80d5010a171c323822b0e3a1abc8e8861c8b8f00cc04280d503260bdc364861b038214ec2388e3d04ae0e5c1b182730b8d021606a81ab0346064c01982f70b42186c042878707660ab428780b121fa095c8e284a515160f2c54745a182da1dda042c08510f5111626f866707d340fc1d5cd29235d0ab637e853b075502c628790f30559021601982f701aa186c12b924704ce3ccc15686fd0a760eac42684df0cce3ddc79c8ff5206640fc04280b0875729fc166c4df0d3615ac81d42ad8a1e1bdc42c82538d6a19b206ac03304a60ab41668103054e191c90e80d525310b360d581a30f0e1b241d990491c7614141f482f7108605842388e3d04ae0e5c0f982770599094e0d180330532094c3238777243a05b411586bb04de4b6c17184450755094e14c81ab00660bdc12985a10c920e5c1ea83b103e6219c2ee82610c3e09dc2fa45dd8a0a12dc30f87da8b8f12942e38a8c8b43068c01986c910f638f41cb86bb22220b8c2228ec28a5b20242964445879a10ba129c2990356068c01982f7088a1c1c38685a104a6412471d425380661c3447a839d0e0e14142c3838b04a6030c2588829009d16860d581a30d920fa42d0904905be12ec36186dd0a1d111614c80330d920ab42a18e3d073a0e5c35c826f1c764b6c2c88444855b0a6443d412d91be12fa01fc549089900ce364812d0dfe00fc15690a900660b9a156d1b3007f1b2401f82ad1b9a1774096863f0dfe1992156c5dd007e074c156803f032606944a8895511522a5c47046e58c86323a156c03f239204b42d186ff055a18e2341c72f0c0e47240274639849a255a303c95512a219542c645dd853a00fa2ebc70d16ad11861e88935111d0d9e23c86832305011e34d8fa71fe60bc4023403f90d20d9c01f8b3902af22542c7403f86ce04b43648157016e00fc3308460807f175c1b3803f02ae1c7437283930fda099c181804e8baf0e740ab82a706ce04b41cc83630bae193432f87ed0652181a2ebc157054e04b431f85d686cf04b40ab85dd06ce18fc37f86c90e9242a21b3c5dd02ae04b431f839d21521a041b345dd8bba055c096863f0dfe1b2431c82e30e931afc4ad832e8c7317740ab812d0c7e1bfc36486390ccb256c33086908c730a9c3cc45dd82ae04b431f8777073a1a042ebc79905c60d9e13286bf0c71055e0ab889506ce163e397804e86cf055c09681c3167242a417386f30d7e2214009861b0cca01f41b3872d072e099431e407da4ca2e8403e458d924e24445d788a882af055c01fc12d057e380c01f80cf014e2ea41a5433583d2212a0abc157066a0ca4286819302c23ce42c681ed03c2401c1338ff48b1b235c460889f11aa0d5459a43a7881e18e219ac12d0dfa1bdc35a82e3007e2fa428480cf0b1a049407141578c3e1b2483e8be902ae0e5c096861b0a121634092889082af04b4132861f04ce09ac30d85a324ca1cb431e412d825a055c0e7d1a105cd055e0968157039e0aa40e941cf825a1cbc0e742e59672013a0e7c12d039e2ce4120c895009d073e096872f025a073c0e18329074e0b94117858f0dca0b9c87c824112e20e5c1398929117509060e188950bfa0e4c13388da839f0e9c09682e5045e163c44a81570a1a184449b82e7039e0cd434388e1117e0902020c04107ad163e0968157073a42a417386870d02099c35d86b50d7e02e44428de30026163c0e192350c39163e2fe85090a8a05221d3c12d02ae0cf619e83a6825b46cc096858f0bae1bf4194872902ae1b242ee8a09055206a418b820f009e43544108c0f0602123c3a445dd825a163c2eb86fd0bb9175e0ab850d0dee1ad43dd879c8b1f04b438e8156825b25040ab812d0b1e0ca439489390bfa2fa436485d70f660c5c4af864512c7258c86a804e92c702e40a4495f82ae0e5c1948ed70c9a0d8c87789568f67055c4a0812d0b1e17763ce82bf057a013a2ebc68512b5163e2e487b2825b25045f481570d9206940d5864712be0ca430e87291bc6163c09685dd0bae0ab43a4881f9c06013a2c7c58f103e11ea4afc1570c8e25042fe8be921921abc35a8de305c602e440f814992a6252c4a48149128d256e2c7816c9283) (ReplayFast.packedGroup 6 0x1bf42ca83290e3a1b2405b8895001a013a06ac069004e165414981e90e52378c343839706c61914364858501aa02dc07190c70b92434c86491c50d6a4a2c19a40e3804e1654149806d0bfa258a06ac6c900d202dc01385e9112a070c19487290b0a2194147806d009d01a6013854b0a8e142401385470a9a1c34077882701de1c7437e8069004e152c2a3854d0a821c2436480d501c618b4251811b0166044208dc56b03d20b3434d804f20563cdc41a815503ca3fca077c02701de37342e4813b21aa207a077c0ef21aa03f670182e30d6a432402740ef8bfa01a4013854d0a961c3405c80bf018a04ec1ce87770d0246641d3814881ab14ec16640698386055a019c6b9092a010c1fa83d4805725544a38469129d009e019886f00661b240138069005602dc40d8dcc80ff22041d98786805700ac03487b5053a01a2015c07f02ae00ac03481a500fe178c0c983c50bfa093450b84e5163501fe015803300fe0b9c25b81c280ff01a48e4819300eb25541e58950805700ac0ab8027005601fc0348033034a080c2f18619092e01d471d84df073a056c126878080eb00cc03481a103521e1c00b84970406069401386ff0d92143c2a18de309820e7447a821d05be18bc080825d078618cc1a5804e805701a4013803323922e9c01590a905ce070c36086bf0582032c27a85050f0e0fcc1e183f7081a03ba015c033004e2e9c03481a5035206840fc8203005601ec824839d0b4e01d453f8e3b01fa432203ac50502d901a601386ff00661b2403490a905ce1ad435f80750c7e02dc11581f3096a12e40e180d50c3a0ab206ac63f0cbe2f8a03ac069112a1cbc01382e50c3e00cc17380cb21520b0435f86ff038607cc28284b7096a216430d878700ea1cb42ef863d04de035203ac6bf0d820f0c318926480d3009c01986c900d218fc05b807509720b8c35f82c305822af40ff40e18c3a1c7203ac0690066009c37f863f04561b2405b80e1021a143c03a812d0cbe25fc0658a952331043637b82530df903860348033004e1bfc31f822b01c2143c09680cb021a18748cc897e821b1bfc31f822b0b4103863648033004e1bfc03483f50c7e08ac2188a9b218e00ac8e285a70b42038409690c90bea03f6847869b01f9038636480b7096a0b8c35f832e810b1bdc37e86b5096e0b8a034c0690c72038401380330dee1bf478286b505c612d4092808481c3187c01980e10c3503f64708911128e047c45440ef92aa251c4a7894b1bb22532070c2610a0a219a058c469183101a6013803321aa02cc015861f00d212dc05880b302c20d240d891990be203bc16640b1806612dc06186ff0d92190c0d18e3d02c22af420780350c1e0b32034c033004e00ac30f8069169a147c042c955118a254407088e080eb143c1564069857a02cc86a80270dfe00cc3648643034638f405882ad0b46149429c402ba1aa1bfc36490d30dc212d42589093024a2102013c0270e5e2254173803301fa00cc433802721521b0471d850502ad009e0198867010a1b24015806900ea06a40d08a090552125c3c38073075a046c0bd820f0c2e184c01391b105be1ba44194027805601d450482a9035202144338073075a00cc2a186c900d205ec1078865045619ec30b85fd0b4e06843c3811b076602f400b8dcd046e0744334837f059e13d425b85871c06189c08688a5030e063c17881bf1dfa3bfc7818eed004e3c020dfc2f1111a247c0ee8f9e831f247c14a4187831e0bc428d81871805063e4438889030f2fdc5e2887082f709cc504411b90ce00cc03a8069092e38ec2828761009d01d6042802b0066219c08d8043069201cc03a411b90ce01a40198085023638ec53f86b3219214b208dc867006601a4282831880d300ac0198867010a43542fa806900ea0d2407bc379141101d63228a9b0f6d01a64338085006601a471d86b3092e1832034c02b10ce021486a85f50c0600cc15e81930d9213d428284b100d2373450482a901f2161c2c8837506820eb455480f7041e1a4c180864d0d86254c2cd80750ed206fc63f407580ea255c367895081ef219c019806921aa030c074850509ea0af40c985fd03f20c24365807592a628ac4ab40698066219c282802b010a43542fa86030166150c3648b4d0c5a466428f8e570c3a14ec3bd84170c4a11c40bd81e28057021407b803310ce00ac02180690a86061c0d081df0f0e01d432583b31bc61714016811b075a0e4c2e54187808601a436481f3154e06c4259818b20fa07040b08471212609343748a9104b6129207bc03300564354061808510ce010c03490d30a86178c07b81a101f200142388de3031e192a07cc1cb0a3d03de019808510ce00ac021806921a6178c86a85f501860af42a18349169a05848cc851f08e2395c3338de3021a10f453e83ab06163fe47d68f3d1f7609a407b40698a8612dc17186bb10d61772015c03310ce02140158e3b092e38ec24a86b32192150c03488f50196466407c40699c761acc35e86b90a8623d416f80cb0d920dac0c290488057021443380330a8623d42fa850506ee00ac2978187000a01a20c3c18706ee072414e820e830f14bc019802b06ee219c2a188f50a0a02142fa8186846f1d84117418782c201a62388de3049a34bc1238d1280570ddc01988670a8623d404285f50a5e14142a188f50186))) (q (ReplayFast.packedGroup 6 0x42d40a34075801a01d4011803b05c6031406480bf2152048c00686c902ce1b7c70f839d072e21cc09d813908fe21640c28853064e186c0f984d104ee05220c2c49b0f3e1b0c22385a90c95059e364861f0c320cb424c403b857e003401d8075a216013a01dc167057e1afc0918023001a17f403a861f0c36387c1ce839709ea056c137827308fe09dc278801311021ea40c2814f007603a20a7c4130137231404d8952807700ec0c9854d088e053c1fb80f1047106160c980130cde39ec2a0814f01e2094a03ac16705861ad436081230046003424c81d3032601d436d83eb0c31059e15f8023001a1d2c02741238542048c0c2826700460034364816705c602fc06281df0362062c18c8e1f2216136430d826b0291077e01182e3018a02fc1338193001a1b2424c8203065a442c0028c370a223fd41268d2b183e2bf469841678246061413386b50d7e0afc16082df04ca078c0d8862d08fe156c01d81e503be111c02786f72312231431e8237128e254c0b3885500561ffa0efc6b5057e077c09182670d6a1afc15f82df030a078c16081b1007607941fb862d04ca064c011800d0bfa187c8c48e1f1cee13d426a854121d238e40ad80f1048e19bc129c949046e251c4a785bb1c2a20b44128e330b062c6460e886d18f9091e0748239848e08e458b4247847231ec60d8353149621b2120cc131a0e396463842398ca222ca11bc239129108764d58d0283cb077c30f861b04d649920f1c2bf0d6a080c0efc6f7009d0616011829d0fe5048e150802321521ad417380c50e5e003402786f7053a099c30d826b09e103a642a8d2c804700344338ee5004607940748dc90246046e1bc921c81d3079401186bb21520b8c433800d1dca078c2fa888303be048a011c867001a079408d839d004603a436480bd0dce0af40b48821108a1e7400b849d06121f540e583ee82d313fc0bf883308b1008e37382bd0efa05a4011817e81d3079444a800d0dce0af4433811b043a0c240c290d5072e0dd41b180b901663b943648b4d039608dc4108017093a193c39285f109ea03a211bc6c902fe030c419801a843b003444a86e7057a1b240728845092205fc84985b2823700340f286e7057a219c08d8393043a028c0bf877d0045046e0f28867001a1b2408d821d8dce0af442282670611046e27f854302fe046c290870e83cb219c00687611dca013a08dc4ff0a86046a0f1c6bb21520b8c2fa82a11105077e38086b70dfe07d47998203215611c44ec80048247187c09141dd805a1c8c3a083ac839f09dc14c8396839314740dfc5a90d7a103c28887248137026c49540e9800a112c07486cf21ba49dc3c940b1983a02c4608418f92a625246108946830f033c053881080eb472403a417ba26213ca0b7c511186e02120b4c84503ad055e150887a82931b8c50c85fa827f4a8c4bf8e2c825b009402440e7a262298c073412382c211c208fc819186e1ca208dc1230b3103ce1a9848681d31f2482b40e38dfe168c021408587a20212023c63f0d29010e4bd832d003500ce3718846804f46cc0e7400d804e00348d982e6804f003401380c500a50036013800d0066010c1498508808721ac2ca4033804e0a4c013800d0a12152c0648595197a432c1718b5d10b61aec03f8de304b209c40a1400d804e00cc14990c90d6a0b8c06481e90d66434c2d381c304c21bf4006861b03a207e4101839d027604c409c856f0a66011a019c027006603cc088815700860f5c00b80e901c6009c14984df023e4354006803302ae010c079811107ae005c1da872910520014174837f059e046c7d481d106461ef43ad91650e8a1d341cd81351f69047e0068638823700cc0ab8043004e03cc088829309be038c006811702c20aec118807106390446064883a81e700cc01380ef80d20f4442d80c90bce1db425e40e381c6009c14984df0e5200cc440800d0c3e186407c81df0932163c0d280ef076e0ed400b80190d92460c2308c39057e03ea077c87900da20044a940e3804e00cc00680690c3e03cc1e84085849a0352019c0270526021401380330d920b842cb83290e5244cc320800d01c603bc02780f9000a1112077c085004e00cc36482e10b2e0ca439491330c821534840800d02c2013c2228b4d0a3d038e01980270d920b841204085804e00cc36482e1001a187c30c80f9009d00ce013800d006611f414740338d92009c2cb83290e5200cc387800d010a0354126845721aa02cc166902d017e038c31d849901f2192c24f840f081a0fcc1e140e39e7222540aa80e303da095c80340d588f21c5a042c00d0c3e186407c86388067003401385970652009c2a384790a821a6c2b590370066093422b88950bc60b32019cbd51a61003600680270066035444080850a120f441eb912f0b020ecc799408580d203240428cbd10d60b8c30b83490d762ff206ac0270a1a143c43580c90a9605a409f89e30d922d7406a834921ce450206ac0c913be05a41b691ea80670034013803321921abc35a858105c603241e84033801a009c06a80ef0192179c01984bc81df003419483d10e52174a06ac00d004e01a62a5854d07a1003600680270b2a05bc284400d81aa009c14980690dfa165438e86c9016e01b4006804f1762038e86a80b90dfa0ca45a6851f0a763ce47fa81e112590036034802701aa) (q (ReplayFast.packedGroup 6 0x2b5c4c7407b811a3f2c1c79008809f013c006807b057e1cbc7018a67035205bc0a7818721921acc37e85fd0e5e064c2a184bb078a07820a7c07b057e380c39781a9009e05bc282818680f701ec0b78c850b92181a03dc07b054a061203dc16f009e01ec0a786170da5053e364804f02de01ec2a280a90b8d04a6006800681531bfc1fe407b82de013c772800d02ee13d403d8949128e4abc4a540838e02130a03dc00d00f6069405481c30be501ee02780a900f616fc171407b8152013c2a1800d06fa1b2406180cb032212ec09483d500f60ecc016814f0ae2074c04188590b92192a0e9c0b70469064636087e682bf00340a7cee50be504a61e6856081071e3404140fd87e6053a054c04f0a0a05ba027c04f14ce0afc152815e80f70f6c307404f809e0c5c027807b03a603f4013800d0f1a02a42e48128815300341be878d02e61b24003819108ea321433381c30352033c24780a90dbe07a47e0902305fa194421f419191e624c449181911325074e02781bb02bf01ec2c6895501d719444a9404f81d6013c00682bf10de0a7c3c68233041e185c4ab404f801a03ac02785c900f61e34094c93112460adc3c6800711e624c47578992821b42a435a91f502dd03ae03d80eb057e1cbc70181a10352030c217904900e6057c23f81290bf20432094c4b70252101c0864129888e04363258a9a81d701ec027800d0be63214094404f801a13d40278501129624cc488894f05de22a203dc07b14ce0afc15280eb021a079402741cf88f20df40038947129200ac1e3900e821b14448e4860681d701ec53382bf0d820b0427580cb0f0e077c0d286b5001a0df416186bf0c8605cc08681cf01d615ac0e986fb000e1a6c13181b106ce07f47c28a991235073e0ec83b903fd043603d84eb0c861bfc25a8de280f701ec08681bb0b9205ba0ddc5090a221b7c8fa410d837606a4086813f05c601ec06780ab014e2d040d086c903e618e44088c850352033c0558017001a0df41f7820103d2073a100c6df03b107ce06780a70a12038c4088606827f0afc3cd80fb027d043603d816f021a185c86241e5990a181a086c07b129200ac47089470f4222a203dc07b0dfe18fc0b788590c2e043208cc6ff14e1044e31f86610c6d01ee0dd81a103521e1c824811900f60afc00b811303c714f42b7862e83c31d1c84c41498d4a24944874113802e057a03dc1a9001a077c00b8149075e01ec08941df802e14f40eec40d07fd05260bb85a90dfe1b2416f81490d861b2c003869b23f5074e1be84df0a1e073e00381b0823300340dd81a10352046415f86ff0d9241243c385a90d861b7c31c415f821e204208cc787002e057c17183af0d6a01ec08985a9081a158a089c00706fa05cc08981191151057e3c385a92092064c37f86c905be038c36186df000a18641be8173000e3f1421f8ad702be24fa0ddc00d21521ad434191f50be506c62b5869b20410616303817b801a47242f9416f801a17ca0b3cecb2402369a041c993117225e44c0893112c2020c479416185d6373a0aec5bb1c9a0f1c6a6414f882a0f0a0a4c40d0c1d04fe35f80e70f3504f60c48daa82770f8c00d4121824200b2091c39703ea0c0a03ec6f500f9048637f866702ba080c100847081cf1024447408d8ad61a6c7bc8f3b1f9602347db40b38b5218f2051c56f0a6502561e38d7080fb366c7648d6c807728ac726898a80472d6c6d58ca31e46316a006c027004600ec006805f86f2377a006c00d0076008c59790d5112a01f403890fd0146080c02f82a701cd017e01d8895001a008c597807d00e243f486a80a3017e02cc101861b01ce08c40d18255003617141f580950766017a04ac713098a1a9c04a847f0e4d039e38086ff0c5a106479940a3910604e41ce407d804600ec86a807d0146170c2c2407d807602cc15e800d00462cbc36488950146068c6e490d5017e026c28e8bdb0b52186c87e807c814700ec00686e706f2028a040cd2715ae34b203ec667186e14440b3800507d100ee0118293001a008c01d86bb05c60324038910b00fa299c04d80810c360a9c3bb81391105020638086af0d720fac2b6817a80fb0034011803b0d760b8c0648071018a42a438487010d5e1c1c37f807d23ea0aec3168fe90272077472d841480fb008c01d86bb05c61c2438087070dfe2fa409c81dd2582048420a40718a22047a01dc023007601c42c282a70eee487409e826f04bd01c6011800d00e200ec88586df0136020400b80130c3628641f581cf00f901c601d82310046045c006809b002e004c02782bf219628b40b38c370a2205bc0b088351e723fd403881e110723dda04dc7a9034606ac3d14081834a0a8c0e94075802e1b8c41b403b824600ec1cb827700ea1a3c87f869280eb048c01d8397001a008c1ce807504e609dc13785fd009e1b7c2c091f508f61a4431f808101360b9a040c397073a008c006807504ee11ec348863f0e96431c36f91f51c3e09cc13780e702b60d8c06280812152026e316814e810313d436086bf0f36020409f809a81030f4436f84f313a223842a783f701022eac86886d906a62fc2040cd211832347c54486d90376020203ace0300da04ec368403b8246008c00686c900760b8c85480bf0192031403a806d081e052461b851105c202120a4c0c50d921b7c1ce86c30262) (ReplayFast.packedGroup 6 0x2454490891d12260bd448d40678d92008415f8703009e1264533806d0b52003402a85f28087008402782bf14ce01b424c8029230616a47019131073e1cbc0d481a121961c0c36481d1040a07e40b7804300aa14240f4807707e615bc29a856b04361a6c77390311fe640f42738f3680ab126c1104045804e0522021cc8500861422014c277009e1f34010c04f00421262011caf5069e2c22010c00d009e00840a285f2804301d4011804f004205ec0949183075600341be9183004a409c07485ff12a1008603a80232306013c02a817b022204a4006837d0756008428481e92045008600986c9001a0df41d9802d0c321b7c43984c50762009407d81d11ffa406480b80290406081416f90051e5a3e4c010808f008900a61d9802d0836045c16781d11faa05e48998443087a3dcc80f808b0052019c11d819e80ab003409480ad00ea008c8c1804f004a05ec2fe80fb0aee0574006837d009e03b403a83ab20320f741b980250a9a106c17381d9027204d423f8fc702ea407c02a902480d301a468440ad801a013c011807523060094094817b0bfa02b40ff8171215102b603a817b0046460c094839f001a0df40e8840708fe02b4262802707563cb480b9013025a407a056c075001a0df42b581e480d309045864025834a02b2011c17b00460ec4012804f0b2a003407683bb003201d40348129016206940e940b188f20df411783ab0aee07ec3829013203e150429b87c7043a02c407883390a5501a60118025009e03b403a80b304ca09b411f4025801a013c011807501da0784012800708f20df41d5802b203d00961de8013002e006431b86190e1a190c1f98e1f00ee0454734862e8047013c012800d06fa073c01680230d9201a2011c201039e009400c8075009e00342ca81ff14ce42a4171822f032602e406e802303621bec35986b1078506c61be84f50a12095c2628007075606c40fd8239202e404c28983c707c103762d280dd02dd008e006878d043e12bc1be81ff2026299c85491a70a32008a100c00d06fa073c0168025009e1b24100806980d20f4406484eb0a51080601281e10bfa073c00681ff14ce42a40c98007010315dc04041ff8d82218a0fdc37d08f20eac0d88577203e404c7fe823904a210745a58b0a83c318540b741d3804e074a0d8c0070361073e02783b30b2a00341d981ce83630df42bb83ab04724254128901282e315dc0aec193010100960098017003201d4027800d0b52009431b870d0c8601dc08a849f0c5e0f0c2b7816f0e960f4208ac1151da90096012816f009e0ecc2ca815d09ea1bec36f81e882bb009403a85a902de037402783b3004e01262ca800d03a606942bb81870172302a012c0750b5205bc06e83b3081a0efc1cf85fd02e2009410281c2804b11e40278595001a0df40e88007004a01240c981a50aee0572024c2e7040207a2012d01b1e5640548088025009213140d8418784721d5c3df825282e305bc379804f0766165420683bf0a12005c2b68ace81bb18548f84075801a0df4027807501da00b40b884990762165412f80dd001a1e341dd837d0cce0fac8e484af030d05c6027849904ea05c40b791f50c2e1ad417191a10ea505c603a8275001a0df402780ed005a05bc13083bd002603b400686c9239209ac0ff83f30e1a190c36f8077004e05c452f82470411061e07781fa81db0ee424c4075801a0df402780ed03c200b406e81e101da013c03a818704c34724333418784be220408883d7076e061a12fc33b04bb12640a0c5a901cf03ec0734075801a0df40f0802d009e03b42a686c9015244cc3c68667095e0974221804f01da04440f0854d001a05c424c8141002e0ed408a807501dd097602785950932006400985a513a20f0c2858c83094206c20f0c0ed009e078412e85810d5e47d212ec04f001a03b424c878d0766165425781e10c8a0df42888c371d6e44ca0f0c04f001a1264204878d080e005c333827504be097430a86dd03c10976006837d095e0974899425f822a10ec0b88b8484bb1aec1c18475040a42a20a2c5c923ea1ad417180c9037503be2b782d481db05bc02780ed01de0f440648c0a81df165486240ed81da013c0778a67034a096c65e83d081df05bc076804f04be22041e880ef00d22d748f580c909ae1d2c917825d0289097e2fe800d01da1934027825b2152064c0038577239a1a5c759425d822a3a6c16a425b8d821afc1e1849884b316a4089424785be05120a4c2750ea503b6027849907661654006837d048e03b4284826b04ea05c40f4814884af202c3b78c2104ab1d7435142478d92428c027849904aa00342f983b3048e1bfc380841484ab013c24c86b504aa1eb41d98595001a0df40f4893304d605c4352425584aa15bc35a804f09320ecc2ca83bf002e1b6c0dd91c90cce10342b64255809e12641d985950a121ad40278499077e005c567415d8472425c0ae42538b52373c9598ec909020f0c206855082bb16ec0ae9201078e33e2123c6df084908e66828d09194e208c609423585062bfa106c619000a155a0fdc507190615ac38f90208103062404041f3831242641288d0683cb1a6c1d5902483c31694855912083b3199c1d588e11faa3ff411d8f7283a70844133820c8323103424f83c2830f19040fd888e830b32244dc8b3e829f1d3c346408d932a)))) (q (q (ReplayFast.packedGroup 6 0x15dc82b401f81d206a40d080250c7e1bfc0038457057a19a400681f503f207dc0738b2f138a01a4701822b0f0e030c0b985a920ea078c2b5869b1ef240247e58f3b003e0542034c0e9034206a407380070dfe115c15e80250d9201a428e85a9085e4352034c26d165e27140fb81f903ea06a40d0863f0dfe4354115800d165e05cc0e880c300d210dc2b5869b00f5039e36480e90352001c15e86ff0342039c28e81f903ea0094375840f0243435436482bd0dfe14742d4863f0156162c0df40e7804a03a40d081a901ce07e400384570dd60ca428682372059046686a800681cf0f4c1ec8abd04b103760fa81f90d1d02c62b5873280ff103c073801a80d3006c206817c804b0d940038069165e02c427a82bd01ba1b9c86a8895034201fc38180750a7a009203fc00700d203740588895165e00340bb90d50342030c3738457057a1b24010807f024216ca010c193092213d422b82bd09761c240109074822b030c06582bd0dfe103c83a40dd81d206a40d08193016200340038069165e1d1c22b90490bd613d471d91cd0b3a195c4c140258186032c364801b10660092034c365000e115c00680dd00d21cbc0c98813021901a6003800d08ae02c403486e7057a42a40c981150ea204443314115800e0af406e84572152064c086411195ae2bb4385410d831247342ce898a82130f8c2d6833280d301a46f7810881bb02c427a8007057a003436486ff01ba1cbc7018193034206a4084851d028e16a4392840e82131bac0698249079e08d437a40dd8dfe02c40038457057a0034364806901d206840d4851d0b521264364800d000e115c0588069057a1bfc07481a1035214742cd800d02ee064c0038457239902ae055872480d31bac27c80d304920f3c37a82d30caa01a2064c1a1094207742af40b186ca032406e872f0326001c5978457001a02c207ec2bd038e0c2a07dcde90196039c21781c501db18643b340e9912a001a06ec365000e0af4854819321aa02e400684570d9a00de3788877105e16dc726869d100a12ac01b40c9801a001c15e90a90326115c06486970d9e198c8e640c98de2437443b882f0ea2480433140b181621b3c3e19056816716742ea40b18de221dc41790dd0fea48043e140ad88ae415a047c6410231021627a8c3707b61e3a041c4910bf210bc89640779a5e1964695407582022042034d0b924bd00de5988037198d019e2be8ede80cb0d64953404f896e0102024d2c10815008e0338022808b11dc8418c290815010646980408087049c4c94029885a137492e402581961d0a010c59b2399002e43983d107ae1ac40734007809e008436480070052002c32280bd01061abc35d91f505c6032428684888017008402785470d92001c05b800b032600342f986170b9247d40e086b505c602e427a818e802f35bc4058ea11ad9002e0868007800e0afc027802114ce1c0c364800b0c72110413f864a8017001c15f8e03009e008433b84990d92022c01481bd08fa1172003c04f0932010c0bd8021009e1b240228ee5002e127c04183f3000e13ac171864b0d6a101c86482d503fe161c3fc400782f600840228ee5002e127c3648083008600341be8007004a074c37b8193034a1ac432580770cce01241d5901f12a62554338800a8093199c1d59026804b05ec021804500423b9400b804f01920fcc2a3804914ce069401283d1004e127c0ff83f7052e082422a81350a66153c4a984c712a10126006817b0086008436480170106013c003849f00320df4117864b080e301409a8667009242a4101806480930b7c0ec4017804201147728017008605ec0278547009213ac17181430d761104325843b08860fcc0ff4049804201147728043001a05ec02780c90092299c00380750dfa1bdc35986b107e601a203bc43d05ed01a627a8019045e199c1be8077078a15dc03481a7129901de1e183f712a61c544a84075809200341be817b0086299c8548203003208bc333806583f209e2024c021009e0114772817b008600341be86bb05be1104024802501f60fcc003806508860762032c1ff08760762024c021008a013c35f86c11dca0324021817b07a203f2022c17b0086199c006878d06fa12bc1064043809e1264027804305c60324010816f0dfe110432083d11dca05ec2d483f3032200341be804f00860b8c064802102de42a437f84410c820f44772817b07e6009c02286fd09ea0122022c5a90c820f440c985fd040607e402283c30d66432427a8942808b18c431982788087010c027817b0932004c36080210a8e01dc0d282df00ea04fc206804505560fcc1e8825a808b013c0bd84990042151c009807700ea1864022806500a60994136820e80ef010c027817b0932004c010800d05ce32f403b83a9038604fc1f984f5075202e41e88577030d010e027849900261ad40108547008601d40108ee500ef05ec30c81d280eb0b7c0d282c3028604fc03b406786a60d6463640439562159c24c83b902c900a60af8021809e008415f872f1c06299c0d480bf00da00a4021863f04460e9a021c04f0042126415f8a6700da00a470190cb0086019c04282330872022c8c1913100e9022e0848541093e103429b408580ce013c01082bf2196022c6428c8314ce01b424c802923060212045c0670042013c865850880eb15ac34d8a99122e) (q (ReplayFast.packedGroup 6 0x413c03e8665247500e600880071b92030c065840f00fe068407d4037993a4804651402d990e32247258c96803716a40364011800e00b40088e03017e006a016c011000e0af486a8895017e00dc0208e1f001a001c008889521aa00dc6e48b2f005a064c05c84f504ae43f40c985fd03e500de01680071b92004444a8193165e002c0068036802f1fc400b40378c6a008c01c402d80221b2437f802d000e0af486a8895018a02fc0d0840f0a3900b6008800b001a00b402180071b920af486a8895017202fc0c98499006e20c412c80231906142c5a8840d0e6a1d542b5871f02c2225c3c890311ada35a46ad8e4d0b820fb201bc3d103d2142406a86e1006e3032021c02d0022002c00686c90a8e02dc0038dc9057a435444a80b9017e064c02080230089010637086f7006f07e465c402d80222cbc003401180220afc01688110216006c003402d8022380c15f80748023001c01686e100221c0415e86c9006e046402080e903521c6a01bc007005a004408c8095000e124c0ef80c306dd00b60038dc9002200b408c80b9001600340bb803701ae2562016c00b001a001c6e48177005a0ca431a811901724acc685402d8022001c15e800b0232030c065802d038e183c1fb830b06c6010a016c53d000e032444a40118022001c6e48119171600b403886e7057a1b240278895104221140fb81f50c9e0eb46ff404f800e0af442283088023004400380710dce03a44ae807a8023002c0168635002200340038dc9165a013a008c02d023202e40038071001a37240bb8011011e03a40d4807b019e07d40fc8120811f002c0038b2d00890216207808e805b01c437c8085000e01c40068dc902ee0af400586c921aa02e40168036810b001c03882bd0dfe046483a80c30196103a038c00700e2021404ac0b11129021600380710dc2046403bc2bd018632e44ae80e880e300340058071000e37240bb84a900ee0212027c177007101163aa8791008a469c900804e80e301c400380e9012a02c637080ab857a21144ae8308812b0464074819300e2001c6e4800d02ee002c04a800b000e37240068177057a234c42280ab13c2344c1c28d1c815710440894095800a1d5484c87911c9a469a047c6ff17221b0c0e29048810b344c68e855d105501c608c80cb000e030c20786ff057a1b2407481a120921b0c00386e10016255a027c0951aa501163ab87550f7e1e442dc869d0b3a12b46b640418ef60a243074039a12e16e4741859d1b4d00de4a288f312c222e43ba89888017002c6e48006804b1e1401c80de80170d94005401f8ade14c2005c007057a002c7018811014e006e1bd80fc8017001c22b8025003e00dc0058b2f0a921b9c32282bd0d92435406580c300824684039801b079a113444a879f08e21a2c0fc83ad0609006e00d855f038a01141e44041a1aa030c0658549165e0dbc1e680731845002e0068025000e115c005801f006e0104038881d0cb625a2020c6e70c8a0af423b804121aa42a42ec80c5029e014c13b847103f20c12020c5450c8a0af4364804121aa013c4698011021220fa038c007006e009400f864508ae0af43758085215206ec8998071040a3b8a042c037004a007c322800b000e06ec02086c90e12194a020c2bd0d9243544698011008204240558e5b0072033a034c1f9112900de012801f000e003401b8b2f00d213d43fb816b01e901a600f803700d2001c597802508ee191422b800d02d620f41224069804a007c00380370dd6143c86a80cb00a600ec0e281a1140900ee06582f9085d00de012801f00161bac006803b190611dc2a280368077002c00382bd2152064c22b86cd0de221dc417803a808b1a2c104402180e6011200fc00b000e0af4375800d0d92007c597817700d2124401680ad09ea43540618085112a13dc01083b10ada3e5a016c6e7080605fc592816921b200b2034c069000e007c27a800d00162cbc047817708ae03a40d081a9209238ec1e28bb72642349a047c7f700d31b340068007003e2cbc0bb845721b9007e005800708ae0af400686c901d2064c0d0801f21aa02e404780b110162074331876f04aa01a432c83c7102a0fe449d40b1800e002c074819308ae0432047c45704ae2cca034c333258e2ac200fc0e90326002c00384570dd60ca4366801e806f1bac27a80d304921bd427c81370b260da432c82150a9e03fa00fc6f110ee20144178a2b1c9a36146a591051ad5002e00f808f004a007c005867d01d206a40d086ff000e0af437586c903921bac012801f001619f400384570d9a320c3788877001a1b244f787470e69002e00f80e9004a1bfc00386eb00160fd403d81f903ea09740d481a121aa0484067400b803e03a40d481a1000e002c03f80c321a9002e00f80e90352009437f800708ae0af437586c900160ca4286803721aa097410b82ff108a15ac2f782e903a2081403980b0806f11dc85e8488803f03a40d481a1004a18fc37f800705d21bac0e8801f00f600dc59789c500d2380c11580c303c61fdc28791a101cd0406315834681cf29f408080b080d303a401b8007165e007c03d80250c7e1bfc22b800d02ee08ac3fb9056806f1bac00380e9003e01ec19480691c0602e4366819308ae003401b407b8352068437f82bd0d921b9c28e83090b5203942af40698dd6001c22b8329001a) (ReplayFast.packedGroup 6 0x52c3d7405da08621fc3e5887d0e7200142b4814d1365008e033808300420d7c458904310fe1f2c01b802300e6040c5074023810600841af835d000a02243554021a08621d4827887d0e7221dc0418037000a07441bf808d00ba008c5d98021046219cc007890880bb0234821887f0f9621d4827887d0e7221dc3ec86cd010600140e8806706fe021411882a300e2188403791790dca0fec02e858323c6132c2348559193210ac0498553051a0e8c202917f0f55023619e8083010b001439d40838ed2415a040c19b166501ce86d8e1c806f01cc03f80670dd600dc1af8c35116e22ac19588ac806f1bac033803708ae30dc82b407380ce1bac61b8073006e284c03a807e80e702b401b406f800a020201bc037010a019c00283130f161f3c3bf809c806f02140028083010a0014033806f0e760a8c23986cd0de200dc43b887d22f220bc39c890900e623f2042c067047901be033847320ad00de3788877006e1aa40104067805e2254042808d011e115c3668097063e231c44f88d506be1d5c44587350f7e1f743f48c9500de23241e380bb00cd023e5de890b0e76236445e88fd11461c14140819700c61e9c125408d810a00bc375808d005e225404b873b011e01e42a1808508ae029c82b40b1852223a2055c98d045223c2053c4f508ae1bac454894711c201ec031819b0d661ae435e86c11ece2f345c84097805e225447d408f805e225422b873b011d02160178895007e00bc08d8457112a021404488fb11c2066c1e04095917a241c75a88d8811f23ec44588e10fba08dc88f408d8546326c0468765041102361518031072902265098048810b0aa43098718810718243c540818ad22b7c200402f805e093203fc00511f500be2d7802e80fb1cec82b407b897a118c14284ba8073246401c4077892a17e201ac7030619009630082da8043272451d8b7480270d7c1a8899a801f1e140108025001e004c2d580350d7e043c6f04035882200d203ac35f06a2229a037c6c700dd01c6417890920e2167c4248071174501ce5ee8073044e2eea039cbdf05f62f02038c651099901be37f86431c79001e82c831f000d01a664a890880b7152c00780c70285015638182c506ea28dc02786b120e9013e16283751cae09b4080404b8aea0c7c46c40498f2e1e0c1af84e0808712446f68463008501167688387092213fc021c0a10e4a0332020c26d04de0c1201fcbbd11f500f604b88d480772aec1a98b748073012c5614037939628ec5bb402d8cd62dca014d1cf1739008e4e4836106be2aea010c785007a037a00fc6ff0c51002e00588f280370cfc28a40198ed63b2a00bc9a313420bec4cf4011891a1c82005c7c511d5001e46784fb11950016003800b000a0af436486e303960c144ce90d90ff9002e00280f9000d0016364800500163b9400b849900221c0c15f805514ce006a008c005000e43f4002800b0dbe005c0068011000e0af444a91f51b9209740c985fd03f20c141b18080802f03a40038017000a002c36f80aa802f001437c800b800a002c00382bd21aa225405f80408017001c08c8019002e002a00cc0050dc201da00bc005000e434c2828094801700143708509009e01a4606400580221b240028703057e001c6e48895034206a400b851d001611b4207806e8017001400388950d920afc381801721aa1b9c0c98011001601d451b853f06c61c3c322808c802f001400886c9002e27bc0038005002e004433e88950352068486a82bf00ea204429f84a1014e13dc203801e802f0014003889521aa0afc40880a70016064c07e83630119001600886c9003215340108017000e0af486a88950dce031405f81a1000a1914011846f0a22014c08f851d0b661e7c52f927d0ec61132011c0110c8a225415e84770086053c13b8304800b00340058029000e22540c98dc900460012014c019000e372412e8010802f00840088019001600340038dc921aa225405c80c5017e064c0d0807f005200b46418499002e128420380ee802f008c0b08016805b191486a80bf112a0af42ec80430d5e32e2014c21f005233bc6518b5b1b5612a41b4805a805300a45848ce918da33b490082151c4e3eaa014c21f005200b401b8da709520da41274037a40220b482782d2805b087c014836901122b5c10a8da68053327457a80370bfe218492f402180221fec00cc039003200840748007057a1b9c0088645108a013c6ff827701b9008600c8039001a001c6e4800b002200a408c80b901d206a40108c83005900863228545004100b60bb888b100e00b400b894506d2373c95886a1030900a600c8039000e3724008800b001a1b2437f8119017a320c0bb821702e6142c2b5871f1f9225141c484a923f5006601c8019023200ec00380cb038e001c44a81a10dce00442a48645057a37243648305061201cc041886b21b200a401f403b8232032c0618019000e1b9c15e86c90109006600880e9034206a408c80c30276046407481a9034200640038dc9007200442a48645007611dc0398049089d00ee287803a8033001c6e48011057a046406180cb00fe006427b404383ea07e40d94039801a001c6e48177001600e40748193000b222c3ee800502ce04f201cc00700721b9c08c8115038e013a01cc011001a001c6e4800b023200e405c8177042e265444590d7100e))) (q (ReplayFast.packedGroup 6 0x415a003c19b189a145c02e400391f60084001806b0e76238418f84f50d8e115c0cd8c4d00ba47341e280b9004a166c25f8df70d661ae4360836b0046260c0e58006804713ec32b81cb11950086001800b80d6115c03e4003800601ac4704003800623ec27a845706ba066c62684e300b9000e04a806b08ae000c021904310ee476c04080288007000c03584570016008c55c88e911d6154c82b8893109e1f7c1b18465004201b2011c00b000602540358457208621fc3e5802300760d0c27e837500da0084232804b21da2e72025cbd31cfe2f5a01dc0030016008c22b8039a08600a443b402388ae410c43a880d10ee20bc36686eb033602340478e4d0d361acc35c86bd0d82224c5c88363039602444b9400b812a000c03584570016410c82b887710fa21fc41787390f96008c5618ac1157638742a991e302b637345644023822e02541bf806b08ae1f7c47588e3029a0d0c27e80aa8017152c04a80030d8e01ac22b800b06860b1427e83751c0a01b40829043061621dc417905700461b9c24889f5003e166c06389b70b69008e04a84570d3615ac5a983970732048c0fe813300a2090c7bc400b8006115c0358081012a410c82b887f00720d4c01d87cb16f2154c70e91e302b637343f14003892614f400184f51c36118c00580070dce008c05083250ef202940eb402380d6002c021800309ea29fc1e2809508ae2efc011404391b20c7c45d4023989a23dc07988bc8017124c29e800309ea118c70d800b01420c943bc80a50fee010c0e5899c8017000c27a8a7f078a386c04a806b08ae1bac5df80230016026455c87df264223ba011c00309ea29fc1e28457189a01fa001c09500d6115c01184570006410c43b8493012a01ac5df804d0096415a026c08f005304bc47b4003812a01ac22b8003004701540114003810e02540358457000601bc15c804d11de00a4478404d8572410c43b8493011e24240148493011e2e8a001c095010e01ac22b804d208621d482788eb11ce0fb4915864d06c628244789273005223b400188ee809b115c8218877105e1b342498dc50a7a1c0436384570dd6143c0268067078a071416385bb0116064c05b80ec810f01ac22b809f001e064c21480870d9606d400a80cd0bda16aa04fc09500d6115c5df809d868a415a04cc0c1018e14f421a829d081a3aac098839c812f0b5c16c904a80c30b140304095926646b40028320808b1b9c1c38ed1019a0b24072830903960112049c82f0306149c88f408f905e060c14d911e81030d74040406f892237145a0806f020e10d2046c82f0306447c05c83c5229a44b2045c6f110ee20bc5f5911f12110226861890880d701ac006806b000a0c84499406ba35a0a6458e91ac80b701ac02d40518ad601447ed4085857a21140e6899c81070a6458e407b8dce0af485481a321aa234c4229113015d01de1ba84e880e7001490a40218c8228a40108641079a1024616406f81160502033c0770d5901764458a652399014604c9201013d00f61d0828d0f621f5a01bc57908a1008601089d2805f00bc3c64029a08621d482786cd1c6e2a4c15a40238092415a010c22d1a190066726845b1059005e22f9042801f003c44a8016801f46ac0078932802f003c19f800f0dd600140c6400f804200a40118895001e005c18f88fc802f29541af899e801f01440118457112a00a40108067001e0c7c39d80170032395c5dc82131212017401e4019804600a40078895063e00b200bc31f08ae22541fd8bdf1cae2ee410989091f561944424801910be079c935400f80a2008c22b88950052008403380370f820bec037835f00260b5c4d38017001e11a415989a480df22543e080371332297452b8355149e395c0078213121201767d589ed044d014601188950052019c19e804902da2c9a01bca5b06be268a014c02100ce008c44a805d006e115c18f8ba3063e1bac30f84790052388c0f38fd8806f017418f8023112a0cf45ca802308ae225402e831f006e222c3ee8ab9138e065c5c9805108ce242202ec021118900de01080670dd600dc011889501c2115c118837f00de017418f84570e6a415c5d18073173d017611884570e6a0dfc02e8a8e80e7225c42f81ad0c09017644b885f00b901c62ce87dd0fd64a4c726406f8e6a217c44b806f063e2412037caab00bb01bc46840378042008c44a845711161f7404a831f117608a446840238992008601086ef128e01fc011835f1151008e038805d006e1bac011873510be0a8c4aa8639044e072c4a9820900621b92038c0370dd6008c30c82a30422082c018844880df19543028dc32476108475d4037800a1cec4a3806700ba00140118021006e1cd442f87570f4a13d401589550fee22a44708ebf0c0a109c11384910c9a25441fb89530bae01ea02ec067129d008e19e80050e76238403387550f221c143dc802109ea00dc01182a90336447c8e683c50d3e29fc16e80b91bee0e5c1b1869b23f1008e0118021000a019c01b806f12124c841e284f5000a416402e8491059501be31f805d8d9a00145048a9b06c610cc5cd402380ce00145ce40218ed2020c01b81d100ce0dfc821887d10ea1ce4827802106a20d7c1ae88b1004601740378a1d13d219cc0078a1a80df0dfc1af835d03a22854821887f0f9621d4827887d0e721b342ac85830996) (q (ReplayFast.packedGroup 6 0x16f41f287e1223646f42e785e101d60022001c0030cfe002c00190fd0bfa27fc46288fb0332007484c818900ba252411b89530cde0602005c00b21aa0af437086f90065002e003800b001e005401c400f8006005401d86e10dee184486484f50c8e1be40078023006a13f454d8363184e004a011c003002a00ec45e80030df21b8437b8611001e432427a88cb00461c0429e8bfc8047230c46888c1119a00942ce82b10915005637086f70c22432427a86f9000601dc02c894f0df2040c3bb815b243a0d8c0158023002900ae8538bab0daa1b5c5e440238ad61a6c03a872b05e5004e2918baa801f1b5436b8a9c8017001c0058003007600e4370922300061be40078a5306ae29da005c00b130e002c86984f50dc21be403b890b002a0d44497400b929e000c87e85fd21a613d437086f900ee002c0098015003a00b45cc854b0dae15540928adb121100761a88926802b1be400e894a802706640f38013002a190c3248909239e167c3288ac70cf20fdc2a7838b07cd005654d856b214e00b4537805b0045004e00e8b9880171be40058aab15421f9400e400b95121be4529800b0c8600541a88a6a80172a6c2b5800b06a2004c5368a6f00b61554011c0570e5500762aa86d7254a394c8fd40158e6a2a1454686d70fd1002e86b8023209e056c1cc836324562a12003c94f003a00dc021802b21fa18442fe8003000e002c470895106b23d82005c6e12192142487e8611057a1e7415e86e10d8a225486a862d231e03142fb91990662062c182830909b6134c38186ff04ee188c2e78713036e17445c34007803a00dc021802b00961b8486490fd0c2217f459786f91266205c39a8897104a13d400a827d0016001c457400b857a1cd440787d109ea0e441b18307239a036400586970d3a167434d84cf12e5005600a88e6805700dc00e804b12662554143860b11c20d6460480651c461d544a9864d06e200aa021c01d007f00e4025400f94ee003c465403b919e24f418d890480731dcc4994037832622540214033806609cc6508cb8806729f418340238d36434200ec00d00920074019800321a643f41ce90f50d0e1a2c3628851006e1be40d784f50bfa008c2e68581128500de0d785090ad629bc2e587270b9a00dc3954033803a012401f8003035e016401c86f9007600cc2e6858105420f4411b8054807700e437c90d321fa000c02c815b13fe06bc27a85fd0aea00ec2e6858103e500ee030804d0e0216040aa93208073434c87e800300b2431c0d785fd0a12231401c85cd14de1a1c58e403988a2065c0cc8ac512122afc36a865900e222641f64033832e00e200ec003035e43f486986e100b2011430d801d072e012c01d85e50bb600ca00ec26904ce00740274045a1a6011428440619212066c52440458df22c741348044809343f401f80030bfa27fc01180490312254a025c0031189010e0018022807f434c87e85fd0d8a1bfc021863f007e19bc4288a6f000613d402540559fa207b4787404d88a2487c2b2403f82ae010a01dc03b007d01161cb82670099010e86986e1002e168c0228043163a013e134830304d649a2025c0231285011602183790099010e0e68016807f22d42c48f088077079c0ea81eb1e29008e01188bb0073066446c4017a1fa186c001c0050006005c01c883101ee1cfa01cc0050072485400b8039000a1f4c00b8039007600fc0218153000a022447c8381071a241c2ff90f11d21010e00b8153058a1b841ab82d7022224fa01dc03b00860b141bd8db0808700e400b803f800a089201dc039002e001419b4039802e00140018043007e00e41518c9b225e0dd401d403f802e010c00291c91dca013c02284010092326c1b1803f005900e68db803906ea377c52389d68087020c00b804b000a000c8db8039058a0dd4702834301e201545f08bed13ae2b2c5f38043020a2efc32a830b17b206e4344870b10ba4c5a02ace0501e2000c1ae82d7169e27045ad8b55177e480432a8b470d1220b2025c00513fe0d1200bc01706f2012c00b40518006255a026c3a523b9012e14e8396808b0a74897400b96a6002a00bc0731062054c4a889550bfe1b5432a80171265010e5f685ff17cd00fe16b835106be2b5c4f9403b89de2e041af89f8807300e45658353170100e61ae835115e900a6241865c804b209444b80148043155410340178eaa0a2c75940158aaa15fc915400f8dae155495592a4801714f424980a2800f0e249154003812a003401f88fb000602540058293000e003c035873b0dda115c3ab888b0f7e00544748c2f11ca121402e84ad05a216c43f7401588ae066c626805d094e2522007c0070016025400184f503e20a4c3738959023a2bac0e38d488017002c04a82930005001e04a800300d6115c0038293035e003c02185430d8e1cec0118189015201a2003c095000601ac01084f50526011402a80150092150c22b8017000e237447380b11141005614980550a861b1c380849314fe386c3c78463064a00540da8e8f001d008e0cd931a8043025402a8022802f23dc48088a30522240a001c095001a000c39e806b08ae01f400b89050006005c04f806b08ae23fc4818021208612142a980608047115c035809c804300e446c4017800601ac22b802101022394474905705b2005a010c09500d6115c5df80810fbe) (ReplayFast.packedGroup 5 0x1512aa00044a980031266003447d80090022185c005400380260dfc00740018002000c006801111f5000e00080191189000600288fb0012000c0038013218e47d42e489110c2e24cc4a886b30dbe0abc00b80010e3a0aa42cf865912961424470879507da0d740cd89bd113100660018162802f00044a7400b80020aa4023801708f500060018911003222a4000800b128d0056334800680171b4c00340018012000428186fd038213d4003871d129624cc4a4835b255d00064708001001300244ab40018032106c0058079000a018c0e080d1002a0002005c01b118a064c188800b0dee2c8447d400b8012002c006890c8037018c20d8019043209ec46281ef03da076c00d801d00622714788401d9ece07dc77d401b894a44ec7b5401980060a4c00c400b8016485200bd1f50b92185c3dd86b30376014c8d080b48017001400540158ebe2522003c007002a000c3888956802b001c00d800d000609345d240078036007400f85fd00062554003894b1c3e1be427a8011239224444a48951002a20b4401809721ad001e00391c90023000c48883111189001e4aa801b003e17f401182af000e00444a8894f0a0a25242ce8483002d0046011895106fe17f42ce8311055e155432a80150042005c5b5882d10ba120c234846b0af6480433a819b033a00f2003c02512aa007c01182af098a17f44a88655000e225c44d882f0e721674010857b2402036c00b83df032a06742418010804b43243598955003e008c2fe802512a2253c71d83c5002a20b42bd40259292255400f8023055e17f424189510b3a005a011c0031221007e0018955003e008c44b889d0f961bdc36f894b0d961abc35986fd09ea3c144888951055e00940e0894f0aaa478c4a385490d3217fc04988e0804b2524241812a8047007c00d86f70dbe252c37e84f51e0a25544a880071b86253c1b18ddf038222a40148948803f006c00ec00d11f5006e0018019801e1dc200ac6550db2413c3c480151b85005e32a86d90fde315444c82ed1b85005617680b28027000c187400f8006003c002816314c1003e0028315000600140b18a768017000c00d4009800600ba003c94b12aa49cc4a8400380a21b840018ee5000e00fc00186e121921bdc02585fd0a0a27fc02f894911f6066403a88a901760172003c2bd00664352001c0070016000c86a8895034600340d58193057a1b843628731028e002487e86110bfa01ec05f801f12a2254c499865903120e0400c4009800e000c00587310dc2005c37b86c5112a068c0d582bd01c643540a384c5004e1b84174808502b2026c1a6839f07d61c4c020862312aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43971 : (runProg 6 (evenMask 217) (s43971,get4 s43971 0) p43971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h87 h94 h100 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u63 := (R (R (R (R (R Z4848 u12 12) u36 36) u76 76) u100 100) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z7687,(R u1 Z5 1)⟩,⟨Z1008,Z4983,Z1008,Z1008⟩,⟨(R Z1894 u5 5),Z5432,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u50 Z2668 50),Z6126,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,(R (R Z5127 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨Z2911,Z6424,Z2911,Z2911⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4790 u12 12) u76 76),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1385,Z5240,Z1385,Z1385⟩,⟨Z2271,(R (R Z5664 u36 36) u100 100),Z2271,Z2271⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6752,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4881 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u28 Z1607 28),Z5338,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5799,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,Z7061,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7791,(R u1 Z37 1)⟩,⟨(R u87 Z1050 87),Z5016,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1931,Z5454,Z1931,Z1931⟩,⟨Z2719,Z6184,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4734 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u87 Z1217 87),Z5162,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u121 Z2128 121),Z5582,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z6504,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,(R (R Z4810 u12 12) u76 76),Z660,Z660⟩,⟨(R u28 Z1412 28),Z5260,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5689 u36 36) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z6827,Z3317,Z3317⟩⟩,⟨⟨Z892,Z4911,Z892,Z892⟩,⟨(R u1 Z1663 1),(R (R Z5359 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z5835,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7247,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,Z7852,(R u65 Z70 65)⟩,⟨Z1088,Z5063,Z1088,Z1088⟩,⟨Z1966,Z5479,Z1966,Z1966⟩,⟨(R u126 Z2806 126),Z6260,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z473,(R (R Z4754 u12 12) u76 76),Z473,Z473⟩,⟨(R u121 Z1270 121),Z5200,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z5608,Z2187,Z2187⟩,⟨(R u121 Z2963 121),Z6608,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4834 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨(R u126 Z2384 126),Z5723,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z4935,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u65 Z1704 65),Z5379,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6000,Z2619,Z2619⟩,⟨Z3589,Z7457,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z265,Z3828,Z265,Z265⟩,⟨(R Z1127 u94 94),(R (R Z5090 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z5511,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u87 Z2855 87),Z6332,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5222,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2230,Z5630,Z2230,Z2230⟩,⟨(R u121 Z3048 121),Z6690,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4857 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1520 62),Z5316,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2417 63),Z5764,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3413,Z6923,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z978 28),Z4956,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5401,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2646,Z6060,Z2646,Z2646⟩,⟨Z3649,Z7576,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7730,(R u1 Z16 1)⟩,⟨(R Z1017 u92 92),Z4989,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1903,Z5436,Z1903,Z1903⟩,⟨(R u50 Z2677 50),Z6142,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1201,(R (R Z5131 u36 36) u100 100),Z1201,Z1201⟩,⟨(R u57 Z2093 57),Z5557,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2920,Z6444,Z2920,Z2920⟩⟩,⟨⟨Z635,(R (R Z4795 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1391 u92 92),Z5245,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5669 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u126 Z3198 126),Z6793,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4887 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1612 28),Z5343,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2489,Z5811,Z2489,Z2489⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7808,(R u1 Z41 1)⟩,⟨Z1058,Z5032,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z5460,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6208,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1226,Z5170,Z1226,Z1226⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5590 u36 36) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6524,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4816 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1449,Z5266,Z1449,Z1449⟩,⟨Z2330,(R (R Z5699 u36 36) u100 100),Z2330,Z2330⟩,⟨Z3322,Z6838,Z3322,Z3322⟩⟩,⟨⟨Z904,Z4921,Z904,Z904⟩,⟨(R u1 Z1674 1),Z5364,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2550 121),Z5866,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,Z7288,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z3803,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R Z1101 u54 54),Z5069,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1973,Z5485,Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6276,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z485,(R (R Z4758 u12 12) u76 76),Z485,Z485⟩,⟨(R u121 Z1277 121),Z5205,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5613,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6632,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u94 94),Z5293,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2391 126),Z5736,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3359,Z6889,Z3359,Z3359⟩⟩,⟨⟨(R u87 Z950 87),Z4941,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u50 Z1732 50),Z5385,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2625,Z6016,Z2625,Z2625⟩,⟨Z3609,Z7483,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3833,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5102,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2044,Z5517,Z2044,Z2044⟩,⟨Z2878,Z6352,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4776 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1341,Z5226,Z1341,Z1341⟩,⟨Z2236,Z5645,Z2236,Z2236⟩,⟨(R Z3069 u127 127),Z6712,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z800,(R (R Z4864 u12 12) u76 76),Z800,Z800⟩,⟨(R u63 Z1557 63),Z5320,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5772,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3425,Z6968,Z3425,Z3425⟩⟩,⟨⟨Z982,Z4968,Z982,Z982⟩,⟨(R Z1791 u3 3),Z5412,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2655,Z6084,Z2655,Z2655⟩,⟨Z3668,Z7586,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7772,(R u65 Z22 65)⟩,⟨(R Z1022 u92 92),(R (R Z4995 u36 36) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5443 u36 36) u100 100),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2697,Z6154,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u23 23),(R (R Z5136 u36 36) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2112 121),Z5563,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2928 u128 128),Z6464,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u28 Z1396 28),(R (R Z5250 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5677 u36 36) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3228 63),Z6804,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4898 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1630 u64 64),Z5349,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2498,Z5819,Z2498,Z2498⟩,⟨Z3505,Z7104,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z7827,(R u65 Z62 65)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z1953,Z5466,Z1953,Z1953⟩,⟨Z2748,Z6224,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4744 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5187,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R (R Z5596 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u121 Z2955 121),Z6576,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,(R (R Z4824 u12 12) u76 76),Z679,Z679⟩,⟨Z1459,Z5272,Z1459,Z1459⟩,⟨Z2342,(R (R Z5705 u36 36) u100 100),Z2342,Z2342⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4925 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1689 65),Z5369,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u50 Z2570 50),Z5964,(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z3550,Z7329,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z3809,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1108,Z5075,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2827 63),Z6296,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4763 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1290 28),(R (R Z5210 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2217,Z5618,Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z6648,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1507 62),Z5303,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z5748,Z2402,Z2402⟩,⟨Z3378,Z6894,Z3378,Z3378⟩⟩,⟨⟨Z970,Z4947,Z970,Z970⟩,⟨(R (R Z1759 u100 100) u114 114),Z5390,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,Z6030,Z2632,Z2632⟩,⟨Z3615,Z7514,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z293,Z3840,Z293,Z293⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5110,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2054,(R (R Z5522 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2897,Z6376,Z2897,Z2897⟩⟩,⟨⟨Z599,(R (R Z4781 u12 12) u76 76),Z599,Z599⟩,⟨(R u28 Z1349 28),Z5231,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2240,(R (R Z5653 u36 36) u100 100),Z2240,Z2240⟩,⟨(R (R Z3092 u58 58) u64 64),Z6719,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z4869 u12 12) u76 76),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u63 Z1569 63),Z5327,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z5786,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3445,Z6988,Z3445,Z3445⟩⟩,⟨⟨Z989,Z4972,Z989,Z989⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5419 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2660,Z6104,Z2660,Z2660⟩,⟨Z3674,Z7621,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3738,Z7786,(R u65 Z33 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5007,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5447 u36 36) u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6168,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨(R u87 Z1210 87),Z5153,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 Z2121 121),Z5577,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,(R (R Z4805 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 Z1403 28),(R (R Z5255 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2310,(R (R Z5683 u36 36) u100 100),Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6814,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u50 Z879 50),Z4905,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5354 u36 36) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2506 u128 128),Z5829,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7848,(R u65 Z66 65)⟩,⟨Z1081,Z5057,Z1081,Z1081⟩,⟨Z1959,Z5474,Z1959,Z1959⟩,⟨Z2767,Z6240,Z2767,Z2767⟩⟩,⟨⟨Z440,(R (R Z4749 u12 12) u76 76),Z440,Z440⟩,⟨(R u57 Z1253 57),(R (R Z5196 u36 36) u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z5601,Z2180,Z2180⟩,⟨(R u121 Z2959 121),Z6592,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z689,(R (R Z4829 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1470 u61 61),Z5277,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2347,Z5717,Z2347,Z2347⟩,⟨Z3335,Z6879,Z3335,Z3335⟩⟩,⟨⟨Z917,Z4930,Z917,Z917⟩,⟨(R u65 Z1698 65),Z5374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z5980,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3570,Z7396,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z3824,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1121,Z5080,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5504,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2836 63),Z6316,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z493,(R (R Z4768 u12 12) u76 76),Z493,Z493⟩,⟨(R u28 Z1300 28),Z5215,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2223,Z5625,Z2223,Z2223⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6668,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4850 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1515 62),Z5308,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2409 63),Z5758,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩,⟨⟨Z974,Z4952,Z974,Z974⟩,⟨(R Z1763 u114 114),Z5395,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2642,Z6044,Z2642,Z2642⟩,⟨Z3642,Z7559,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3860,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 Z1177 87),Z5117,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5527 u36 36) u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6404,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4786 u12 12) u76 76),Z609,Z609⟩,⟨Z1367,Z5236,Z1367,Z1367⟩,⟨Z2245,(R (R Z5658 u36 36) u100 100),Z2245,Z2245⟩,⟨(R (R Z3120 u92 92) u128 128),Z6726,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4874 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u87 Z1584 87),Z5332,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2463,Z5793,Z2463,Z2463⟩,⟨Z3456,Z7034,Z3456,Z3456⟩⟩,⟨⟨Z1000,Z4977,Z1000,Z1000⟩,⟨Z1879,Z5427,Z1879,Z1879⟩,⟨Z2664,Z6114,Z2664,Z2664⟩,⟨Z3689,Z7632,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,Z7701,(R u1 Z6 1)⟩,⟨Z1009,Z4986,Z1009,Z1009⟩,⟨(R Z1895 u5 5),Z5433,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u50 Z2670 50),Z6128,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z3868,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z1197,(R (R Z5128 u36 36) u100 100),Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z5544,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z6428,Z2914,Z2914⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4791 u12 12) u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1388 u92 92),Z5242,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2274,(R (R Z5665 u36 36) u100 100),Z2274,Z2274⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6753,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4884 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1608,(R (R Z5340 u36 36) u100 100),Z1608,Z1608⟩,⟨(R (R Z2480 u46 46) u64 64),Z5800,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3473,Z7064,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z7793,(R u1 Z38 1)⟩,⟨(R u87 Z1051 87),Z5017,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1937,Z5455,Z1937,Z1937⟩,⟨Z2731,Z6188,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4735 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1219,Z5167,Z1219,Z1219⟩,⟨Z2131,Z5584,Z2131,Z2131⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6508,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z663,(R (R Z4811 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5261,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5690 u36 36) u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨Z895,Z4914,Z895,Z895⟩,⟨(R u1 Z1666 1),(R (R Z5360 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z5848,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7261,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,Z5065,Z1093,Z1093⟩,⟨Z1969,Z5481,Z1969,Z1969⟩,⟨(R u126 Z2807 126),Z6264,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z476,(R (R Z4755 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1271 121),Z5201,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z5609,Z2188,Z2188⟩,⟨(R u121 Z2964 121),Z6612,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4835 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1487,Z5287,Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z5727,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z6886,Z3353,Z3353⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z4938,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1706,Z5380,Z1706,Z1706⟩,⟨Z2620,Z6004,Z2620,Z2620⟩,⟨Z3591,Z7458,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z3829,Z267,Z267⟩,⟨(R Z1128 u94 94),Z5094,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z5513,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u87 Z2858 87),Z6334,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4773 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5223 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2233,Z5634,Z2233,Z2233⟩,⟨(R u121 Z3058 121),Z6696,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4859 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R u63 Z2418 63),Z5765,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3415,Z6937,Z3415,Z3415⟩⟩,⟨⟨(R u28 Z979 28),Z4962,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5408,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2647,Z6068,Z2647,Z2647⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7731,(R u1 Z17 1)⟩,⟨(R Z1018 u92 92),(R (R Z4992 u36 36) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1905,Z5439,Z1905,Z1905⟩,⟨(R u50 Z2679 50),Z6148,(R u50 Z2679 50),(R u50 Z2679 50)⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,(R (R Z5133 u36 36) u100 100),Z1202,Z1202⟩,⟨(R u57 Z2095 57),Z5559,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z6448,Z2923,Z2923⟩⟩,⟨⟨Z644,(R (R Z4796 u12 12) u76 76),Z644,Z644⟩,⟨(R Z1392 u92 92),(R (R Z5247 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2291 u76 76),(R (R Z5670 u36 36) u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3204 126),Z6794,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4894 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5344,Z1614,Z1614⟩,⟨Z2491,Z5812,Z2491,Z2491⟩,⟨Z3500,Z7088,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7812,(R u1 Z42 1)⟩,⟨(R u87 Z1064 87),Z5034,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5462,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6212,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4740 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u72 72),Z5175,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5593 u36 36) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6528,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4817 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1450,Z5268,Z1450,Z1450⟩,⟨Z2334,(R (R Z5700 u36 36) u100 100),Z2334,Z2334⟩,⟨Z3323,Z6852,Z3323,Z3323⟩⟩,⟨⟨Z907,Z4922,Z907,Z907⟩,⟨(R u1 Z1675 1),Z5365,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),Z5869,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,Z7291,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3805,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1102 u54 54),Z5070,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1974,Z5486,Z1974,Z1974⟩,⟨(R Z2821 u114 114),Z6284,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z486,(R (R Z4759 u12 12) u76 76),Z486,Z486⟩,⟨(R u121 Z1279 121),Z5206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5614,Z2198,Z2198⟩,⟨Z3018,Z6636,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u94 94),Z5294,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2393 126),Z5743,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨Z952,Z4942,Z952,Z952⟩,⟨(R Z1734 u36 36),Z5386,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2626,Z6020,Z2626,Z2626⟩,⟨Z3610,Z7486,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z290,Z3835,Z290,Z290⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5103 u36 36) u100 100),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2050,Z5518,Z2050,Z2050⟩,⟨Z2884,Z6356,Z2884,Z2884⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4777 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1344 28),Z5227,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2237,Z5647,Z2237,Z2237⟩,⟨Z3071,Z6713,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z4865 u12 12) u76 76),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u63 Z1560 63),Z5323,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5779,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3427,Z6969,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z984 28),Z4969,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1805,Z5413,Z1805,Z1805⟩,⟨Z2656,Z6086,Z2656,Z2656⟩,⟨Z3670,Z7587,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7775,(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4998 u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5444 u36 36) u100 100),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2699,Z6158,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u23 23),Z5140,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u121 Z2115 121),Z5564,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2929 u128 128),Z6468,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4802 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1398 28),(R (R Z5251 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2295,(R (R Z5678 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3229 63),Z6806,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z864,(R (R Z4899 u12 12) u76 76),Z864,Z864⟩,⟨Z1640,Z5350,Z1640,Z1640⟩,⟨(R Z2501 u128 128),Z5820,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3506,Z7144,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z7828,(R u65 Z63 65)⟩,⟨Z1077,Z5047,Z1077,Z1077⟩,⟨Z1954,Z5469,Z1954,Z1954⟩,⟨Z2755,Z6228,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4746 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5193,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z5598,Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100),Z680,Z680⟩,⟨Z1461,Z5273,Z1461,Z1461⟩,⟨Z2344,Z5712,Z2344,Z2344⟩,⟨Z3328,Z6869,Z3328,Z3328⟩⟩,⟨⟨(R Z914 u114 114),Z4926,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1692 65),Z5370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u50 Z2576 50),Z5968,(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3551,Z7392,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z3818,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1109,(R (R Z5076 u36 36) u100 100),Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z5499,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z6300,Z2828,Z2828⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4764 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1291 28),Z5211,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2219,Z5620,Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),Z5304,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2404 63),Z5750,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩,⟨⟨Z971,Z4948,Z971,Z971⟩,⟨(R Z1760 u100 100),Z5392,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2634,Z6032,Z2634,Z2634⟩,⟨Z3620,Z7518,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3854,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5111,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2055 u36 36),(R (R Z5523 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6380,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4782 u12 12) u76 76),Z602,Z602⟩,⟨Z1352,Z5232,Z1352,Z1352⟩,⟨Z2241,(R (R Z5654 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3105,Z6720,Z3105,Z3105⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4871 u12 12) u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1574 u23 23),(R (R Z5328 u36 36) u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2454,Z5789,Z2454,Z2454⟩,⟨Z3446,Z7008,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z990 28),Z4974,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5420,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2661,Z6108,Z2661,Z2661⟩,⟨Z3675,Z7627,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3739,Z7787,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5008,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1924,(R (R Z5450 u36 36) u100 100),Z1924,Z1924⟩,⟨(R (R Z2715 u100 100) u114 114),Z6172,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1212 87),Z5157,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2123 121),Z5578,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z6488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,(R (R Z4806 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1405 28),(R (R Z5256 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2313,(R (R Z5684 u36 36) u100 100),Z2313,Z2313⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6816,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u50 Z882 50),Z4907,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5355 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2507,Z5830,Z2507,Z2507⟩,⟨Z3522,Z7227,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,Z7849,(R u65 Z67 65)⟩,⟨Z1082,Z5058,Z1082,Z1082⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨Z2770,Z6244,Z2770,Z2770⟩⟩,⟨⟨Z459,(R (R Z4751 u12 12) u76 76),Z459,Z459⟩,⟨(R u57 Z1254 57),Z5197,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2183,Z5604,Z2183,Z2183⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z691,(R (R Z4830 u12 12) u76 76),Z691,Z691⟩,⟨(R Z1471 u61 61),Z5278,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2377 126),Z5718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,Z6881,Z3337,Z3337⟩⟩,⟨⟨Z926,Z4932,Z926,Z926⟩,⟨(R u65 Z1700 65),Z5375,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z5984,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,⟨Z3574,Z7397,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3825,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1123 u94 94),Z5081,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z5506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2839 63),Z6318,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4769 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u28 Z1302 28),Z5218,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z5627,Z2224,Z2224⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z758,(R (R Z4851 u12 12) u76 76),Z758,Z758⟩,⟨(R u62 Z1516 62),Z5310,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2411 63),Z5759,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3386,Z6899,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z975 28),Z4953,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5398,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2643,Z6048,Z2643,Z2643⟩,⟨Z3644,Z7564,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z5118,Z1182,Z1182⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5528 u36 36) u100 100),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2905,Z6408,Z2905,Z2905⟩⟩,⟨⟨Z615,(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),Z615,Z615⟩,⟨Z1379,Z5237,Z1379,Z1379⟩,⟨Z2248,(R (R Z5659 u36 36) u100 100),Z2248,Z2248⟩,⟨(R Z3121 u92 92),Z6729,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4876 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u87 Z1590 87),Z5333,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2472,Z5794,Z2472,Z2472⟩,⟨Z3458,Z7036,Z3458,Z3458⟩⟩,⟨⟨Z1002,(R (R Z4979 u36 36) u100 100),Z1002,Z1002⟩,⟨Z1885,Z5428,Z1885,Z1885⟩,⟨Z2665,Z6118,Z2665,Z2665⟩,⟨Z3690,Z7639,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z7704,(R u1 Z7 1)⟩,⟨Z1012,Z4987,Z1012,Z1012⟩,⟨(R Z1897 u5 5),Z5434,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2671,Z6134,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z3873,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R (R Z5129 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u57 Z2089 57),Z5547,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2916,Z6432,Z2916,Z2916⟩⟩,⟨⟨Z631,(R (R Z4792 u12 12) u76 76),Z631,Z631⟩,⟨(R Z1389 u92 92),Z5243,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2280,(R (R Z5667 u36 36) u100 100),Z2280,Z2280⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z6758,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4885 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1609,Z5341,Z1609,Z1609⟩,⟨Z2485,Z5807,Z2485,Z2485⟩,⟨Z3475,Z7065,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7795,(R u1 Z39 1)⟩,⟨Z1054,Z5019,Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),Z5456,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,Z6192,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4736 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,Z5168,Z1221,Z1221⟩,⟨Z2145,(R (R Z5587 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u121 Z2949 121),Z6512,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z666,(R (R Z4813 u12 12) u76 76),Z666,Z666⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5263,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2321 u61 61),(R (R Z5691 u36 36) u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6835,Z3319,Z3319⟩⟩,⟨⟨Z901,Z4917,Z901,Z901⟩,⟨(R u1 Z1668 1),(R (R Z5361 u36 36) u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z5863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z7262,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R Z1098 u54 54),Z5066,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1971,Z5483,Z1971,Z1971⟩,⟨(R u126 Z2812 126),Z6268,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z483,(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100),Z483,Z483⟩,⟨(R u121 Z1274 121),Z5203,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z5610,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6620,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4836 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1495 u94 94),Z5288,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2388 126),Z5730,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩,⟨⟨Z945,Z4939,Z945,Z945⟩,⟨Z1712,Z5382,Z1712,Z1712⟩,⟨Z2622,Z6008,Z2622,Z2622⟩,⟨Z3595,Z7459,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3830,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5095,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2030,Z5514,Z2030,Z2030⟩,⟨(R u87 Z2864 87),Z6340,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨Z535,(R (R Z4774 u12 12) u76 76),Z535,Z535⟩,⟨(R Z1339 u94 94),Z5224,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,Z5636,Z2234,Z2234⟩,⟨(R u121 Z3059 121),Z6704,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z782,(R (R Z4860 u12 12) u76 76),Z782,Z782⟩,⟨Z1554,Z5318,Z1554,Z1554⟩,⟨Z2423,Z5766,Z2423,Z2423⟩,⟨Z3422,Z6955,Z3422,Z3422⟩⟩,⟨⟨Z980,Z4966,Z980,Z980⟩,⟨(R (R Z1789 u3 3) u36 36),Z5409,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2649,Z6076,Z2649,Z2649⟩,⟨Z3663,Z7584,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3716,Z7732,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1020 u92 92),(R (R Z4993 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1914,Z5440,Z1914,Z1914⟩,⟨(R u50 Z2681 50),Z6150,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u23 23),(R (R Z5134 u36 36) u100 100),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u57 Z2099 57),Z5561,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2925 u128 128),Z6452,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4797 u12 12) u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1393,(R (R Z5248 u36 36) u100 100),Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5673 u36 36) u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u126 Z3207 126),Z6795,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4895 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1617 28),Z5345,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2493,Z5814,Z2493,Z2493⟩,⟨Z3501,Z7090,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,Z7813,(R u1 Z43 1)⟩,⟨Z1067,Z5037,Z1067,Z1067⟩,⟨Z1951,Z5464,Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z6216,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4741 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5176,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5594 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4822 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1453,Z5269,Z1453,Z1453⟩,⟨Z2336,(R (R Z5702 u36 36) u100 100),Z2336,Z2336⟩,⟨Z3324,Z6855,Z3324,Z3324⟩⟩,⟨⟨Z911,Z4923,Z911,Z911⟩,⟨(R u1 Z1677 1),Z5366,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2556 u114 114),Z5956,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3547,Z7292,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z3806,(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1103,Z5071,Z1103,Z1103⟩,⟨Z1975,Z5490,Z1975,Z1975⟩,⟨Z2825,Z6288,Z2825,Z2825⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4760 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1280 121),Z5208,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5615,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6638,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1499,Z5295,Z1499,Z1499⟩,⟨(R u126 Z2394 126),Z5744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R u87 Z961 87),Z4944,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1743,Z5387,Z1743,Z1743⟩,⟨Z2630,Z6024,Z2630,Z2630⟩,⟨Z3611,Z7490,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z291,Z3837,Z291,Z291⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5106,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2052 u36 36),Z5519,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2885,Z6360,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4779 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1346 28),Z5228,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2238,Z5648,Z2238,Z2238⟩,⟨(R u28 Z3081 28),Z6714,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z4866 u12 12) u76 76),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u63 Z1563 63),Z5324,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5781,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3428,Z6978,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z987 28),Z4970,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5415,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2658,Z6092,Z2658,Z2658⟩,⟨Z3671,Z7601,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,Z7778,(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4999 u36 36) u100 100),Z1032,Z1032⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z5445 u36 36) u100 100),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2701,Z6160,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u23 23),Z5148,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u121 Z2117 121),Z5568,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2930 u128 128),Z6472,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4803 u12 12) u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u28 Z1399 28),(R (R Z5253 u36 36) u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2306,(R (R Z5680 u36 36) u100 100),Z2306,Z2306⟩,⟨(R u63 Z3230 63),Z6807,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u50 Z873 50),(R (R Z4901 u12 12) u76 76),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5352 u36 36) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2503 u128 128),Z5821,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3517,Z7172,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,Z7832,(R u65 Z64 65)⟩,⟨Z1078,Z5048,Z1078,Z1078⟩,⟨Z1956,Z5471,Z1956,Z1956⟩,⟨Z2757,Z6232,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4747 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5194,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2175,Z5599,Z2175,Z2175⟩,⟨(R u121 Z2957 121),Z6584,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,(R (R Z4827 u12 12) u76 76),Z683,Z683⟩,⟨Z1464,Z5274,Z1464,Z1464⟩,⟨Z2345,Z5713,Z2345,Z2345⟩,⟨Z3331,Z6872,Z3331,Z3331⟩⟩,⟨⟨(R Z915 u114 114),Z4927,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z5972,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,⟨Z3564,Z7393,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z3821,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1114,Z5077,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5500,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2830 63),Z6304,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z491,(R (R Z4765 u12 12) u76 76),Z491,Z491⟩,⟨Z1294,Z5212,Z1294,Z1294⟩,⟨Z2220,Z5621,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6656,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1510 62),Z5305,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2407 63),Z5753,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,Z6896,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z972 28),Z4949,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5393,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2635,Z6036,Z2635,Z2635⟩,⟨Z3632,Z7538,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3858,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5112,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2056 u36 36),(R (R Z5524 u36 36) u100 100),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6392,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4784 u12 12) u76 76),Z605,Z605⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z2242,(R (R Z5655 u36 36) u100 100),Z2242,Z2242⟩,⟨(R Z3118 u128 128),Z6723,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4872 u12 12) u76 76),Z811,Z811⟩,⟨Z1580,Z5329,Z1580,Z1580⟩,⟨Z2459,Z5791,Z2459,Z2459⟩,⟨Z3447,Z7031,Z3447,Z3447⟩⟩,⟨⟨Z997,Z4975,Z997,Z997⟩,⟨(R (R Z1817 u67 67) u103 103),Z5423,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2662,Z6110,Z2662,Z2662⟩,⟨Z3677,Z7628,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3753,Z7788,Z35⟩,⟨(R (R Z1047 u5 5) u23 23),Z5009,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1925,(R (R Z5451 u36 36) u100 100),Z1925,Z1925⟩,⟨(R (R Z2716 u100 100) u114 114),Z6176,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1213 87),Z5160,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u121 Z2125 121),Z5579,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,(R (R Z4808 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1407 28),Z5258,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5685 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6817,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u50 Z884 50),(R (R Z4909 u36 36) u100 100),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5356 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z5832,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3524,Z7242,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,Z7850,(R u65 Z68 65)⟩,⟨Z1084,Z5059,Z1084,Z1084⟩,⟨Z1962,Z5477,Z1962,Z1962⟩,⟨Z2771,Z6248,Z2771,Z2771⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4752 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),Z5198,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2185,Z5605,Z2185,Z2185⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z693,(R (R Z4831 u12 12) u76 76),Z693,Z693⟩,⟨(R Z1472 u61 61),Z5281,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2380 126),Z5720,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3341,Z6883,Z3341,Z3341⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z4933,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u65 Z1701 65),Z5377,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z5988,Z2613,Z2613⟩,⟨Z3581,Z7440,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R Z1124 u94 94),Z5085,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5509 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u23 23),Z6324,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4770 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1313 u58 58),Z5219,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2225,Z5628,Z2225,Z2225⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z762,(R (R Z4855 u12 12) u76 76),Z762,Z762⟩,⟨(R u62 Z1518 62),Z5314,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2413 63),Z5761,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨Z976,(R (R Z4954 u36 36) u100 100),Z976,Z976⟩,⟨Z1765,Z5399,Z1765,Z1765⟩,⟨Z2644,Z6052,Z2644,Z2644⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5119,Z1193,Z1193⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5529 u36 36) u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2908,Z6416,Z2908,Z2908⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4788 u12 12) u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1381,Z5238,Z1381,Z1381⟩,⟨Z2254,(R (R Z5660 u36 36) u100 100),Z2254,Z2254⟩,⟨(R (R Z3123 u92 92) u128 128),Z6731,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4879 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5336,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5797,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3469,Z7037,Z3469,Z3469⟩⟩,⟨⟨Z1003,Z4980,Z1003,Z1003⟩,⟨Z1888,Z5429,Z1888,Z1888⟩,⟨Z2666,Z6120,Z2666,Z2666⟩,⟨Z3691,Z7659,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7728,(R u1 Z15 1)⟩,⟨Z1015,Z4988,Z1015,Z1015⟩,⟨Z1902,Z5435,Z1902,Z1902⟩,⟨Z2675,Z6136,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),Z3874,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,(R (R Z5130 u36 36) u100 100),Z1200,Z1200⟩,⟨(R u57 Z2091 57),Z5549,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2917,Z6440,Z2917,Z2917⟩⟩,⟨⟨Z632,(R (R Z4794 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1390 u92 92),Z5244,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2289 u100 100),(R (R Z5668 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3197 126),Z6763,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4886 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1611 28),Z5342,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2487,Z5809,Z2487,Z2487⟩,⟨Z3491,Z7073,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7796,(R u1 Z40 1)⟩,⟨Z1056,Z5025,Z1056,Z1056⟩,⟨(R (R Z1948 u46 46) u54 54),Z5457,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2738,Z6200,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4737 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5169,Z1223,Z1223⟩,⟨Z2151,(R (R Z5588 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u121 Z2950 121),Z6516,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z669,(R (R (R (R Z4814 u12 12) u36 36) u76 76) u100 100),Z669,Z669⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨Z2326,(R (R Z5698 u36 36) u100 100),Z2326,Z2326⟩,⟨Z3320,Z6837,Z3320,Z3320⟩⟩,⟨⟨Z902,Z4918,Z902,Z902⟩,⟨(R u1 Z1672 1),Z5363,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z5864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7287,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3801,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1100 u54 54),Z5068,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1972,Z5484,Z1972,Z1972⟩,⟨(R u126 Z2813 126),Z6272,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z484,(R (R Z4757 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 Z1276 121),Z5204,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z5612,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u94 94),Z5290,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2390 126),Z5734,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,Z6888,Z3357,Z3357⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z4940 u36 36) u100 100),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u50 Z1729 50),Z5383,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2623,Z6012,Z2623,Z2623⟩,⟨Z3596,Z7460,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3831,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5098,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2038,Z5516,Z2038,Z2038⟩,⟨(R (R Z2872 u103 103) u127 127),Z6348,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4775 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5225,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2235,Z5643,Z2235,Z2235⟩,⟨(R u121 Z3060 121),Z6708,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4863 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1556,Z5319,Z1556,Z1556⟩,⟨Z2428,Z5770,Z2428,Z2428⟩,⟨Z3424,Z6957,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z981 28),(R (R Z4967 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5410,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2651,Z6080,Z2651,Z2651⟩,⟨Z3665,Z7585,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7771,(R u65 Z21 65)⟩,⟨(R Z1021 u92 92),(R (R Z4994 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1918 u103 103),Z5441,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R Z2691 u36 36),Z6152,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1204 u23 23),(R (R Z5135 u36 36) u100 100),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u57 Z2102 57),Z5562,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2926 u128 128),Z6460,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4800 u12 12) u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u28 Z1395 28),(R (R Z5249 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5676 u36 36) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6798,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4896 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 Z1623 28),Z5348,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2495,Z5818,Z2495,Z2495⟩,⟨Z3503,Z7092,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,Z7817,(R u1 Z45 1)⟩,⟨(R Z1074 u69 69),Z5038,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1952,Z5465,Z1952,Z1952⟩,⟨(R (R Z2744 u54 54) u61 61),Z6218,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4742 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5184,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5595 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2954 121),Z6572,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4823 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1455,Z5270,Z1455,Z1455⟩,⟨Z2339,(R (R Z5703 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3325,Z6857,Z3325,Z3325⟩⟩,⟨⟨(R Z912 u114 114),Z4924,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u1 Z1678 1),Z5368,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u50 Z2563 50),Z5960,(R u50 Z2563 50),(R u50 Z2563 50)⟩,⟨Z3548,Z7298,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z3808,(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1105,Z5074,Z1105,Z1105⟩,⟨Z1976,Z5491,Z1976,Z1976⟩,⟨Z2826,Z6292,Z2826,Z2826⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4761 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1288,Z5209,Z1288,Z1288⟩,⟨Z2212,Z5617,Z2212,Z2212⟩,⟨(R u57 Z3020 57),Z6644,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1504 62),Z5296,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z5745,Z2401,Z2401⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩,⟨⟨(R Z967 u67 67),Z4945,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1756,Z5388,Z1756,Z1756⟩,⟨Z2631,Z6028,Z2631,Z2631⟩,⟨Z3613,Z7508,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z292,Z3839,Z292,Z292⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5107,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2053 u36 36),(R (R Z5521 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2888,Z6368,Z2888,Z2888⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4780 u12 12) u76 76),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1347 28),Z5230,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2239,Z5650,Z2239,Z2239⟩,⟨(R u28 Z3091 28),Z6717,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z4868 u12 12) u76 76),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u63 Z1566 63),Z5325,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5784,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3443,Z6987,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z988 28),Z4971,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5418,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2659,Z6100,Z2659,Z2659⟩,⟨Z3672,Z7602,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,Z7781,(R u65 Z32 65)⟩,⟨Z1041,(R (R Z5000 u36 36) u100 100),Z1041,Z1041⟩,⟨(R Z1922 u69 69),(R (R Z5446 u36 36) u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2710,Z6166,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u87 Z1209 87),Z5149,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 Z2119 121),Z5570,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,(R (R Z4804 u12 12) u76 76),Z652,Z652⟩,⟨(R u28 Z1401 28),(R (R Z5254 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2308,(R (R Z5682 u36 36) u100 100),Z2308,Z2308⟩,⟨(R u63 Z3231 63),Z6812,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u50 Z877 50),Z4904,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5353 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2504 u128 128),Z5828,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,Z7843,(R u65 Z65 65)⟩,⟨Z1079,Z5052,Z1079,Z1079⟩,⟨Z1957,Z5473,Z1957,Z1957⟩,⟨Z2766,Z6236,Z2766,Z2766⟩⟩,⟨⟨Z436,(R (R Z4748 u12 12) u76 76),Z436,Z436⟩,⟨(R u57 Z1248 57),Z5195,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z5600,Z2177,Z2177⟩,⟨(R u121 Z2958 121),Z6588,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z685,(R (R Z4828 u12 12) u76 76),Z685,Z685⟩,⟨(R Z1469 u61 61),Z5275,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2346,Z5715,Z2346,Z2346⟩,⟨Z3333,Z6878,Z3333,Z3333⟩⟩,⟨⟨(R Z916 u114 114),Z4929,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1695 65),Z5373,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z5976,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,⟨Z3566,Z7395,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z3823,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1115,Z5078,Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z5503,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2833 63),Z6308,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4766 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1299 28),Z5214,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2222,Z5623,Z2222,Z2222⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6664,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1513 62),Z5307,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2408,Z5754,Z2408,Z2408⟩,⟨Z3384,Z6897,Z3384,Z3384⟩⟩,⟨⟨Z973,Z4950,Z973,Z973⟩,⟨(R (R Z1762 u100 100) u114 114),Z5394,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2640,Z6040,Z2640,Z2640⟩,⟨Z3639,Z7554,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3859,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5115 u36 36) u100 100),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2070,(R (R Z5525 u36 36) u100 100),Z2070,Z2070⟩,⟨(R (R Z2902 u54 54) u64 64),Z6400,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4785 u12 12) u76 76),Z606,Z606⟩,⟨Z1359,(R (R Z5235 u36 36) u100 100),Z1359,Z1359⟩,⟨Z2243,(R (R Z5656 u36 36) u100 100),Z2243,Z2243⟩,⟨(R (R Z3119 u92 92) u128 128),Z6725,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4873 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1581 87),Z5330,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2461,Z5792,Z2461,Z2461⟩,⟨Z3451,Z7032,Z3451,Z3451⟩⟩,⟨⟨Z999,Z4976,Z999,Z999⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨Z2663,Z6112,Z2663,Z2663⟩,⟨Z3679,Z7631,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3754,Z7790,(R u1 Z36 1)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5010,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1928,(R (R Z5452 u36 36) u100 100),Z1928,Z1928⟩,⟨(R (R Z2718 u100 100) u114 114),Z6180,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4733 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1215 87),Z5161,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u121 Z2126 121),Z5581,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z6500,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z658,(R (R Z4809 u12 12) u76 76),Z658,Z658⟩,⟨(R u28 Z1409 28),Z5259,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5688 u36 36) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6818,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z885,Z4910,Z885,Z885⟩,⟨Z1659,(R (R Z5358 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u57 (R u50 Z2512 50) 57),Z5833,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3525,Z7245,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,Z7851,(R u65 Z69 65)⟩,⟨Z1087,(R (R Z5061 u36 36) u100 100),Z1087,Z1087⟩,⟨Z1963,Z5478,Z1963,Z1963⟩,⟨(R u126 Z2800 126),Z6252,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z472,(R (R Z4753 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1268 121),Z5199,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z5606,Z2186,Z2186⟩,⟨(R u121 Z2962 121),Z6604,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4833 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1473 u61 61),Z5283,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2382 126),Z5721,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z4934,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u65 Z1703 65),Z5378,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2617,Z5996,Z2617,Z2617⟩,⟨Z3585,Z7456,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z259,Z3827,Z259,Z259⟩,⟨(R Z1126 u94 94),Z5089,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z5510,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z6328,Z2852,Z2852⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4771 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨Z2226,Z5629,Z2226,Z2226⟩,⟨(R u121 Z3047 121),Z6688,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z774,(R (R Z4856 u12 12) u76 76),Z774,Z774⟩,⟨(R u62 Z1519 62),(R (R Z5315 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2415 63),Z5763,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,Z6914,Z3390,Z3390⟩⟩,⟨⟨Z977,Z4955,Z977,Z977⟩,⟨Z1779,Z5400,Z1779,Z1779⟩,⟨Z2645,Z6056,Z2645,Z2645⟩,⟨Z3647,Z7575,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,Z5120,Z1194,Z1194⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5530 u36 36) u100 100),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2910,Z6420,Z2910,Z2910⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4789 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1384,Z5239,Z1384,Z1384⟩,⟨Z2269,(R (R Z5661 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6748,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4880 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,Z5337,Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),Z5798,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3471,Z7059,Z3471,Z3471⟩⟩,⟨⟨Z1006,Z4981,Z1006,Z1006⟩,⟨(R Z1893 u5 5),(R (R Z5431 u36 36) u100 100),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u50 Z2667 50),Z6124,(R u50 Z2667 50),(R u50 Z2667 50)⟩,⟨Z3694,Z7683,Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43971 ok43971)
