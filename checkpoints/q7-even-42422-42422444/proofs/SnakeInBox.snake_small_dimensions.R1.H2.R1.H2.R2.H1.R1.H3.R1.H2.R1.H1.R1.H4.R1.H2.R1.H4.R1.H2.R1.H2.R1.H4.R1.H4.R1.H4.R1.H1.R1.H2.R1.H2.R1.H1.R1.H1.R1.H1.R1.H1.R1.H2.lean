import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 1324114368224616482) (lf 125356405981236) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 44535388921925) (lf 9371999943915899535436) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 8191264183819008819232) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 148439304486928) (lf 131951596797976) (lf 148439304486928) (lf 148439304486928)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 972862189759823898) (lf 14295916739) (lf 14295916739)) (node (lf 135255098540210) (lf 7969876242132420296752) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 100065759912082) (lf 8634103132980131954716) (lf 100065759912082) (lf 100065759912082)) (node (lf 3691405351) (lf 1785946) (lf 3691405351) (lf 3691405351)) (node (lf 1008925627905638552) (lf 7969930263337716285448) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178761)) (node (node (lf 1318945) (lf 112161729380396) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 136353133035596) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709957996704) (lf 8191102048734865047574) (lf 123709957996704) (lf 123709957996704)) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 8486421107193269551156) (lf 1384489) (lf 1384489)) (node (lf 112713499443340) (lf 8855473099850629562452) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194661) (lf 7453340379872779288612) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940489) (lf 9150548914451132366872) (lf 9731940489) (lf 9731940489)) (node (lf 11611185293) (lf 123157785346106) (lf 11611185293) (lf 11611185293)) (node (lf 118761551708356) (lf 972886379418288198) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114800375) (lf 891817187206545470) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780631) (lf 9150404808059149271080) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974220062870) (lf 117661971955796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489244874) (lf 7969714092754625363980) (lf 122060489244874) (lf 122060489244874)) (lf 3326223)) (node (node (lf 1008894837687255184) (lf 131952938975276) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235342531) (lf 131955757547606) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 7969930271034297679894) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309887))) (node (node (node (lf 9740061028098951421956) (lf 3359103) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727649128457) (lf 8634103146174271488052) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 8855464093750886432854) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 855775195645329446) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1466515) (lf 8264952078723155656732) (lf 1466515) (lf 1466515)) (node (lf 97318524526761) (lf 136351925076026) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068487) (lf 7453178234893030866952) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 7969930299621600002122) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404368998033204142098) (lf 119858042454056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638576115739) (lf 139652339056726) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 7231979437793722482700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522845)) (node (node (lf 15235080355) (lf 9371900847131911159852) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 126459138850916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369535652) (lf 7969885237237047148570) (lf 15369535652) (lf 15369535652)) (lf 3539285))) (node (node (node (lf 9887797112474236461060) (lf 98966247473176) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1342130966965354539) (lf 117659958689846) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 123709085556881) (lf 8855473108646722584676) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 855777394668585002) (lf 974947) (lf 974947))) (node (node (lf 810733705035399300) (lf 116558702215196) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12550840499) (lf 9371927876426256826426) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 7453277314084833198088) (lf 66526426882073) (lf 66526426882073)) (lf 14093884496544902398014)) (node (node (lf 10805813403) (lf 8855473075661373751336) (lf 10805813403) (lf 10805813403)) (node (lf 1532077) (lf 136354877866086) (lf 1532077) (lf 1532077)) (node (lf 1144036915530088654) (lf 972854492306014220) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326247)) (node (node (lf 95119098552453) (lf 8855491092258906521644) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 135255433986214) (lf 7969741125347505913888) (lf 135255433986214) (lf 135255433986214)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 136351522422836) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388872717) (lf 8043744303011894837332) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 972865487824945184) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13825851536) (lf 117657945423896) (lf 13825851536) (lf 13825851536)) (node (lf 59926672416781) (lf 9150503894947532996662) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 792724801734443046) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 8191264192615101841456) (lf 958517) (lf 958517))) (node (node (lf 117659959222418) (lf 9372026939125384740892) (lf 117659959222418) (lf 117659959222418)) (node (lf 3691307031) (lf 1917034) (lf 3691307031) (lf 3691307031)) (node (lf 1117015867454554264) (lf 74774173515784) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3293449)) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 139650796044462) (lf 123159530176596) (lf 139650796044462) (lf 139650796044462)) (node (lf 6913040483) (lf 7453277321781414592534) (lf 6913040483) (lf 6913040483)) (lf 3227961))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 9371864822732938641460) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 8191264186018032074788) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715081) (lf 9371927857734559154200) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 6124949611188743929864) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 909831585313407038) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394327) (lf 112161460944936) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120623157) (lf 126458065109076) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 738667311682322444) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 1335331) (lf 8412634126500250615852) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 125358956118106) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520133) (lf 7453223280784909303834) (lf 59930162520133) (lf 59930162520133)) (lf 3227975))) (node (node (node (lf 1188972293469110281) (lf 3506559) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318121824393) (lf 8855473082258443518004) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412365) (lf 9150621006130030886998) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 7969903258232626429990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 1277980) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 7896161328929044070458) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 7969714090555602108424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040024) (lf 111058057232458) (lf 2040024) (lf 2040024))) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957909018) (lf 139652607492186) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 855760902396821516) (lf 140202833862875) (lf 140202833862875)) (lf 3277089)) (node (node (lf 1351717) (lf 8634040091381441675308) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 139653278580836) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 909811794104107034) (lf 61029942616103) (lf 61029942616103)) (lf 3490135))) (node (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322190992) (lf 9150639029324633423974) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007699) (lf 7453376411968333201450) (lf 1007699) (lf 1007699))) (node (node (lf 954862087519223940) (lf 126454307012636) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12282388643) (lf 9150611983537613340730) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 7969849198544423469064) (lf 66526963769369) (lf 66526963769369)) (lf 140204243140798)) (node (node (lf 10805813389) (lf 7822230229749414133804) (lf 10805813389) (lf 10805813389)) (node (lf 1417373) (lf 139653681234026) (lf 1417373) (lf 1417373)) (node (lf 53332689952801) (lf 7453178242589612261398) (lf 53332689952801) (lf 53332689952801)) (lf 3260715)) (node (node (lf 125905424130181) (lf 100067638165556) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206509478091) (lf 8043744298613848326220) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273498665) (lf 7453277327278972731424) (lf 57731273498665) (lf 57731273498665)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 117659824472116) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124496039062568972) (lf 8265123246295321624660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772434602) (lf 7969759141945038684196) (lf 15772434602) (lf 15772434602))) (node (node (lf 3288473613) (lf 128653061865496) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 8486466144289054965814) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 855777395541000234) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8191327243009885143088) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233367) (lf 9150359772062875484200) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 116561923440716) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 7231799293808627335180) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244301)) (node (node (lf 87046200935750735069642768) (lf 131952938975276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 131955623329876) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 7969849206241004863510) (lf 15772459235) (lf 15772459235)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 9371900851529957670964) (lf 7046766631) (lf 7046766631)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 90167336304676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027071633) (lf 92369446043676) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 7674476113383164837896) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 972881980096708670) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877001) (lf 123156577386536) (lf 14563877001) (lf 14563877001)) (node (lf 3557105689) (lf 139652204838996) (lf 3557105689) (lf 3557105689)) (node (lf 69825498701911) (lf 747674510937079820) (lf 69825498701911) (lf 69825498701911)) (lf 3195163)) (node (node (lf 3422904355) (lf 9150503889449974857772) (lf 3422904355) (lf 3422904355)) (node (lf 125908377247941) (lf 136354072559706) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 7453250302382673575962) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125))) (node (node (node (lf 756688309946753156) (lf 92369177608216) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 792726454291169416) (lf 7527109351664846848054) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12396644407632502292496) (lf 9372062999808240975958) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1974448) (lf 8191327237512327004198) (lf 1974448) (lf 1974448))) (node (node (lf 14295474323) (lf 119857237147676) (lf 14295474323) (lf 14295474323)) (node (lf 1080961229026328744) (lf 8634031091878768312378) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002144061472918) (lf 6494001586253917896712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 999917871914795096) (lf 1007675) (lf 1007675))) (node (node (lf 119859250954395) (lf 8634031081983163662376) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325083) (lf 136354475212896) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099727) (lf 7674755338759085572108) (lf 122610245099727) (lf 122610245099727)) (lf 3227941)) (node (node (lf 88253503491431971867082756) (lf 8634058105779951190060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504854511682) (lf 139653412798566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118798886) (lf 8191327230915257237530) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755))) (node (node (node (lf 774704907479523460) (lf 112160387203096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167022243) (lf 139650191573046) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 9372026982006338224234) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 909820590197129258) (lf 679987) (lf 679987))) (node (node (lf 10256632915856673923090) (lf 9150539909450900865052) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 6863008549520194945170) (lf 9150620990736868098106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930391) (lf 7674728314962298044424) (lf 136904298930391) (lf 136904298930391)) (lf 3195139)) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 116561923440716) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7453205264187376533526) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522861)) (node (node (lf 8412526040113757855906) (lf 8043618184630142189620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 129207314800843) (lf 8855464088253328293964) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 7969849211738563002400) (lf 66528037642341) (lf 66528037642341)) (lf 3359079)))) (node (node (node (node (lf 106663500726404) (lf 3424627) (lf 106663500726404) (lf 106663500726404)) (node (lf 1035923583082487970) (lf 131953475846196) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 112713566560397) (lf 8855464092651374805076) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 7969786163542802956324) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957257) (lf 9150503878454858579992) (lf 5435957257) (lf 5435957257)) (node (lf 11611234445) (lf 1523770) (lf 11611234445) (lf 11611234445)) (node (lf 1531287650886656068) (lf 909823890007081008) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 8523800631) (lf 7969876249829001691198) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797321) (lf 7822239234749645635624) (lf 2214797321) (lf 2214797321)) (node (lf 855784546461073558) (lf 128656551526476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825607806998102042) (lf 7453178237092054122508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211535)) (node (node (lf 123705863938201) (lf 116559775957036) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584323) (lf 123159664394326) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7674728322658879438870) (lf 15504007363) (lf 15504007363)) (lf 3162431))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 2751766537) (lf 8265123228703135580212) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 9150566962934502342742) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666995278) (lf 8191147093527231856678) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 62125695639569) (lf 125356808634426) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 5903633718300100444168) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 107759522349124) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 32437673631771) (lf 131952670539816) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405152774043533336) (lf 126458199326806) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 69825364451407) (lf 7010555458514021908492) (lf 69825364451407) (lf 69825364451407)) (lf 3375389)) (node (node (lf 12013838499) (lf 8486457131592242069548) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276964839618) (lf 128657893703776) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 125909316706469) (lf 7453340374375221149722) (lf 125909316706469) (lf 125909316706469)) (lf 3375445))) (node (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 8855491117547673960538) (lf 123709085573325) (lf 123709085573325)) (node (lf 974965) (lf 7969786166841337839658) (lf 974965) (lf 974965))) (node (node (lf 12147957893) (lf 128653330300956) (lf 12147957893) (lf 12147957893)) (node (lf 3691421747) (lf 9150548933142830039098) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 747672311913824264) (lf 66526426882133) (lf 66526426882133)) (lf 69826975227999)) (node (node (lf 156132798865434) (lf 9150566937645734903848) (lf 156132798865434) (lf 156132798865434)) (node (lf 105015911276699) (lf 131956697071716) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 909804097925365772) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559)) (node (node (lf 99517145063587) (lf 8855464070661142249516) (lf 99517145063587) (lf 99517145063587)) (node (lf 126457663250626) (lf 136355548954736) (lf 126457663250626) (lf 126457663250626)) (node (lf 135255434215622) (lf 7010501426313609642016) (lf 135255434215622) (lf 135255434215622)) (lf 3277151))) (node (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944578930204834) (lf 123157516910646) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933395) (lf 909801899774525448) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 93465871188010) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 8634058096983858167836) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482931) (lf 9372026955618059157562) (lf 1482931) (lf 1482931)) (node (lf 123709622493337) (lf 7969903241739952013320) (lf 123709622493337) (lf 123709622493337)) (lf 3318163)) (node (node (lf 6375596059) (lf 8412535047308448284716) (lf 6375596059) (lf 6375596059)) (node (lf 1432213954964668446) (lf 125358016593996) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 123710025113761) (lf 6493992586751244533782) (lf 123710025113761) (lf 123710025113761)) (lf 3260721)) (node (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053962173398221003) (lf 8855473095452583051340) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030211084363) (lf 7453376406470775062560) (lf 61030211084363) (lf 61030211084363)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 1324114369164148775) (lf 126455917625396) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 44535388921869) (lf 9150666036628746534988) (lf 44535388921869) (lf 44535388921869)) (node (lf 58830516477995) (lf 909815092638990368) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 139650191573046) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 972862190162477082) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 7453376415266868084784) (lf 991349) (lf 991349))) (node (node (lf 117657945956498) (lf 9150611967044938924060) (lf 117657945956498) (lf 117657945956498)) (node (lf 3691405335) (lf 1835104) (lf 3691405335) (lf 3691405335)) (node (lf 9150593986187843240088) (lf 8191327221019652587528) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211529)) (node (node (lf 18144022470681) (lf 116559775957036) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551833775) (lf 139651667968076) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976446263456) (lf 6494019608349008805910) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 8633995059783214399540) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968211596) (lf 9150621005030519259220) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584194637) (lf 855774096133701668) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 9371909843336049639448) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 125356808634426) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 111058527043658) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7674755366246876266558) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 102265856147496) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 7010501415318493364236) (lf 122060489244826) (lf 122060489244826)) (lf 3162391)) (node (node (lf 123156108116120) (lf 136350985551916) (lf 123156108116120) (lf 123156108116120)) (node (lf 14161633475) (lf 136353804124246) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 8191327228716233981974) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 1188963496839159812) (lf 3383707) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7046766601) (lf 8855464075059188760628) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 9150611998930776129622) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 882796793409601574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1728659) (lf 100066027552796) (lf 1728659) (lf 1728659)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 7969687068957837836296) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040054) (lf 8191327257303536304202) (lf 2040054) (lf 2040054))) (node (node (lf 10404369013426501156891) (lf 125355600674856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638576050203) (lf 125358956118106) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 7453340366678639755276) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178785)) (node (node (lf 12013887651) (lf 8043744281021662281772) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839556) (lf 128658162139236) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 7674755346455666966554) (lf 1892455) (lf 1892455)) (lf 3359063))) (node (node (node (lf 9887797121270329483268) (lf 100065759117336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1342130966965346338) (lf 119858981978166) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 132505178579089) (lf 8855491123045232099428) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 855777395071238186) (lf 974931) (lf 974931))) (node (node (lf 954848893111255172) (lf 117658213859356) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12148170915) (lf 9150593969139103825978) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 7969786148149640167432) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544365527102)) (node (node (lf 10805813403) (lf 9150638995239772962856) (lf 10805813403) (lf 10805813403)) (node (lf 1532061) (lf 139653412798566) (lf 1532061) (lf 1532061)) (node (lf 1843297) (lf 972854492708667404) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 125905692598437) (lf 9150638997438796218412) (lf 125905692598437) (lf 125905692598437)) (node (lf 58829979623499) (lf 8634031101774372962380) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 7010528447911373914144) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145)))) (node (node (node (node (lf 1161964990027153412) (lf 3408241) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 100617059377319) (lf 139650057355316) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 8265105231896812109908) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288167125515646877738) (lf 7453232293481722200100) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786292772) (lf 9371864823832450269238) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 909818392046288934) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 909823888732012592) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 94569274638376) (lf 1253401) (lf 1253401)) (node (lf 7986405399) (lf 1966192) (lf 7986405399) (lf 7986405399)) (node (lf 1794139) (lf 6051207673089068548108) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 53328528777233) (lf 125355869110316) (lf 53328528777233) (lf 53328528777233)) (node (lf 139650796011694) (lf 125358553464916) (lf 139650796011694) (lf 139650796011694)) (node (lf 7181475939) (lf 7969786155846221561878) (lf 7181475939) (lf 7181475939)) (lf 3277113))) (node (node (node (lf 1122437) (lf 3473785) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 8412670159695316156468) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 9371999948313946046548) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 8191327236412815376420) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 9371954879332323426328) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 6493884492663606050824) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 909831585716060222) (lf 17114783959) (lf 17114783959))) (node (node (lf 119307280507017) (lf 116559507521576) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691323417) (lf 128657088397396) (lf 3691323417) (lf 3691323417)) (node (lf 53332690034775) (lf 6494001588452941152268) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 126458467762266) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162520101) (lf 7969732114849716273178) (lf 59930162520101) (lf 59930162520101)) (lf 3293511))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 8855491096656953032756) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434573) (lf 9371981935014948159574) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 8191264187117543702566) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537345171) (lf 112160655638556) (lf 10537345171) (lf 10537345171)) (node (lf 132503030833297) (lf 8043735281518988918842) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 7010501413119470108680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 972891875701358672) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 136350717116456) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751532957843482) (lf 125359358771296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025162959) (lf 7453367388276404027404) (lf 123710025162959) (lf 123710025162959)) (lf 3293473)) (node (node (lf 29139809902627) (lf 8855401020266358947884) (lf 29139809902627) (lf 29139809902627)) (node (lf 1468220762757849154) (lf 128658296356966) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 57731273252903) (lf 909811794506760218) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080978823360118928) (lf 9150666050922397696102) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007667) (lf 7674755355251759988778) (lf 1007667) (lf 1007667))) (node (node (lf 954862087519273092) (lf 131951865233436) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12282388627) (lf 9371972912422530613306) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 855758702970912776) (lf 123709622509781) (lf 123709622509781)) (lf 17114579134)) (node (node (lf 1286285) (lf 8412526040109193527340) (lf 1286285) (lf 1286285)) (node (lf 102266662387868) (lf 136355548954736) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332287299617) (lf 7969687076654419230742) (lf 53332287299617) (lf 53332287299617)) (lf 3309867)) (node (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8634058123372137234508) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 7969786161343779700768) (lf 66528037642343) (lf 66528037642343)) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 125356405981236) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531337228) (lf 9150566961834990714964) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15772237994) (lf 765702103586127908) (lf 15772237994) (lf 15772237994))) (node (node (lf 5435957261) (lf 131951596797976) (lf 5435957261) (lf 5435957261)) (node (lf 11879686315) (lf 8486529194683838267446) (lf 11879686315) (lf 11879686315)) (node (lf 12544308436063486623812) (lf 909820591069544490) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 972874283515314224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910025) (lf 98967321215016) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 117661435084876) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 7453160222693544607756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260685)) (node (node (lf 10625756950164884652048) (lf 136350985551916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 8191210135125922136086) (lf 15369789635) (lf 15369789635)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 8043744285419708792884) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 8412697199984778100822) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 7453250308979743342630) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027202705) (lf 92369446043676) (lf 14027202705) (lf 14027202705)) (node (lf 26941055115281) (lf 117660227125306) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881991) (lf 7969624018563054534664) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 972881980499361854) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307817394313) (lf 125355600674856) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120606761) (lf 119861129461846) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701903) (lf 7453250294686092181516) (lf 69825498701903) (lf 69825498701903)) (lf 3244315)) (node (node (lf 6644129827) (lf 9371864818334892130348) (lf 6644129827) (lf 6644129827)) (node (lf 117111747289221) (lf 139652607492186) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304280612) (lf 7969759136447480545306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833))) (node (node (node (lf 83572548509828) (lf 92369177608216) (lf 83572548509828) (lf 83572548509828)) (node (lf 92919873962120) (lf 7822257256844736544822) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396716465226540220432) (lf 9150593986731289870426) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16174940336) (lf 999890383721447462) (lf 16174940336) (lf 16174940336))) (node (node (lf 14295670931) (lf 123155772080156) (lf 14295670931) (lf 14295670931)) (node (lf 1080961229026328720) (lf 9150539925943575281722) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798001593970114710) (lf 7010510420318724866056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007725) (lf 118754638626904) (lf 1007725) (lf 1007725))) (node (node (lf 119859250946194) (lf 9150539916047970631720) (lf 119859250946194) (lf 119859250946194)) (node (lf 12550824107) (lf 139653010145376) (lf 12550824107) (lf 12550824107)) (node (lf 140202699612375) (lf 7969903243938975268876) (lf 140202699612375) (lf 140202699612375)) (lf 3260709)) (node (node (lf 88255274378863047984037892) (lf 9371954890327439704108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 131957099724906) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 972862188887408666) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490139))) (node (node (node (lf 918820095555379332) (lf 116558433779736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 837765199746654370) (lf 112162400469046) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5839167571) (lf 9372063010803357253738) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 909820590599782442) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777031044749778962) (lf 8634040082585348653084) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1482805) (lf 8855491099955487916090) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 7453376393276635529224) (lf 123709622509721) (lf 123709622509721)) (lf 3252619)) (node (node (lf 6375612447) (lf 100067101294636) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705567) (lf 117661435084876) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401054597152) (lf 7969714098252183502870) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178801)) (node (node (lf 8412490009117514285188) (lf 9150422829054728552500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 129207314768067) (lf 9150611993433217990732) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454227497) (lf 855771897110446112) (lf 62129454227497) (lf 62129454227497)) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999074) (lf 136351522422836) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912724033677) (lf 9150611997831264501844) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 792723701350400036) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 9150539907251877609496) (lf 3288604689) (lf 3288604689)) (node (lf 11879686309) (lf 112162668904506) (lf 11879686309) (lf 11879686309)) (node (lf 14564368595) (lf 972881980969123902) (lf 14564368595) (lf 14564368595)) (node (lf 7986798679) (lf 882809987549134910) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 8264961092519480180776) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161190) (lf 131955086458956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066955) (lf 7969687071156861091852) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 123705863938193) (lf 125355869110316) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 125358687682646) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7674755344256643710998) (lf 15504007331) (lf 15504007331)) (lf 3211583))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 9150566944242804670516) (lf 7046766629) (lf 7046766629)) (node (lf 14027448523) (lf 8412724221582542372950) (lf 14027448523) (lf 14027448523)) (node (lf 13503584177088541573198) (lf 792724800862027814) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 5570256915) (lf 8633850931400998748188) (lf 5570256915) (lf 5570256915)) (node (lf 1369121227708629008) (lf 126456320278586) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976631495) (lf 7010438362724686807048) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147497) (lf 909835983359918150) (lf 8121147497) (lf 8121147497))) (node (node (lf 32437539397651) (lf 136350717116456) (lf 32437539397651) (lf 32437539397651)) (node (lf 1405189058061467672) (lf 128657222615126) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 69825364451359) (lf 7453277316283856453644) (lf 69825364451359) (lf 69825364451359)) (lf 3391773)) (node (node (lf 15235063971) (lf 8634031084182186917932) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 131956428636256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369781444) (lf 7969849208440028119066) (lf 15369781444) (lf 15369781444)) (lf 3391829))) (node (node (node (lf 42333143932933) (lf 94568200896536) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831877675) (lf 1490998) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595533) (lf 9150639022727563657306) (lf 132505178595533) (lf 132505178595533)) (node (lf 958563) (lf 792726999885283370) (lf 958563) (lf 958563))) (node (node (lf 14295441541) (lf 136349911810076) (lf 14295441541) (lf 14295441541)) (node (lf 3959857203) (lf 8412697184591615311930) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 747672312316477448) (lf 48934106603545) (lf 48934106603545)) (lf 69826438225983)) (node (node (lf 1279039888305635340) (lf 8486529186987256873000) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479638) (lf 7969930265536739541004) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227943)) (node (node (lf 125905424130211) (lf 9150611975841031946284) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200121538) (lf 139654083887216) (lf 126458200121538) (lf 126458200121538)) (node (lf 135255434215590) (lf 7453223284083444187168) (lf 135255434215590) (lf 135255434215590)) (lf 3318163))) (node (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6107619411) (lf 720658412006014998) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7453340386469849055280) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 8412724189696705167388) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170917) (lf 1671244) (lf 12148170917) (lf 12148170917)) (node (lf 136903762026649) (lf 8191264170624869285896) (lf 136903762026649) (lf 136903762026649)) (lf 3350935)) (node (node (lf 4228112407) (lf 8633895976193365557292) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070832541726) (lf 126457528238156) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709622460577) (lf 7453223278585886048278) (lf 123709622460577) (lf 123709622460577)) (lf 3309873)) (node (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995074) (lf 9150621000632472748108) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030211084331) (lf 7969885240535582031904) (lf 61030211084331) (lf 61030211084331)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 1324114369164140578) (lf 128654940913716) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 42336231399437) (lf 9372026965513663807564) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 909815093041643552) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 139648178307096) (lf 1695889) (lf 1695889)) (node (lf 59926403964941) (lf 8486421108292781178934) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698602707) (lf 855771897982861344) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 7674755358550294872112) (lf 958565) (lf 958565))) (node (node (lf 963870386017198226) (lf 9371972895929856196636) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309031) (lf 1867876) (lf 4228309031) (lf 4228309031)) (node (lf 1117012018962530456) (lf 972852293282758664) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3227913)) (node (node (lf 53328528793629) (lf 117659287601196) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015844192430) (lf 117661971955796) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709555343520) (lf 7453250300183650320406) (lf 123709555343520) (lf 123709555343520)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 8855355988668131672116) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 9371981933915436531796) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 855774096536354852) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 8265123213309972791320) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (node (lf 48934106587159) (lf 118755511042136) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 7969903271426765963326) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877015) (lf 9371783751342576058408) (lf 14563877015) (lf 14563877015)) (node (lf 3691421737) (lf 123159530176596) (lf 3691421737) (lf 3691421737)) (node (lf 122060489179290) (lf 7453223273088327909388) (lf 122060489179290) (lf 122060489179290)) (lf 3211543)) (node (node (lf 123156108116112) (lf 7822338316140471222316) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235375299) (lf 139652339056726) (lf 15235375299) (lf 15235375299)) (node (lf 59930430972003) (lf 7453205266386399789082) (lf 59930430972003) (lf 59930430972003)) (lf 3547567))) (node (node (node (lf 1188972292932182020) (lf 3408255) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 97318121824421) (lf 9150611980239078457396) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 9371972927815693402198) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7453376409769309945894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 8043699252721969889338) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068439) (lf 7010483398720960593928) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712122584) (lf 972888577166475338) (lf 16712122584) (lf 16712122584))) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 32439015923739) (lf 128657491050586) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195735) (lf 7969849200743446724620) (lf 123710025195735) (lf 123710025195735)) (lf 3211553)) (node (node (lf 15235113123) (lf 8412679162496524402732) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 131956697071716) (lf 1630279) (lf 1630279)) (node (lf 65428391796839) (lf 7969903251635556663322) (lf 65428391796839) (lf 65428391796839)) (lf 3408215))) (node (node (node (lf 9887797121271134814221) (lf 100065759117336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 96218878664867) (lf 123157516910646) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353681) (lf 9150639028225121796196) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 7453367404769078444074) (lf 974899) (lf 974899))) (node (node (lf 954862087519273106) (lf 123155772080156) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12148170899) (lf 8486529196882861523002) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 792708308187611144) (lf 53332287332377) (lf 53332287332377)) (lf 17114775774)) (node (node (lf 10805813389) (lf 9371999924124690235432) (lf 10805813389) (lf 10805813389)) (node (lf 1482925) (lf 131957099724906) (lf 1482925) (lf 1482925)) (node (lf 53332690018385) (lf 76973196771340) (lf 53332690018385) (lf 53332690018385)) (lf 3195179)) (node (node (lf 99517145063557) (lf 9371999926323713490988) (lf 99517145063557) (lf 99517145063557)) (node (lf 113813212455107) (lf 9150539935839179931724) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454243941) (lf 7453250305681208459296) (lf 62129454243941) (lf 62129454243941)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 112162266251316) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531386436) (lf 8486466160781729382484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129207851638955) (lf 8191102056431446442020) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (node (lf 11068532859376786292748) (lf 8486457137089800208438) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 909818392448942118) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 909823889134665776) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 94569274638376) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 2031736) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 6272568601973985820684) (lf 52232909905947) (lf 52232909905947)) (lf 3178765)) (node (node (lf 53328528744465) (lf 126455380754476) (lf 53328528744465) (lf 53328528744465)) (node (lf 1597507) (lf 126458065109076) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7453340372176197894166) (lf 7181492323) (lf 7181492323)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 8486457135990288580660) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 972867686445547556) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 9150611964845915668504) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 139650460008506) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 7231754255613330292744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 936853183480332350) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780617) (lf 117659019165736) (lf 10805780617) (lf 10805780617)) (node (lf 8120623145) (lf 131955623329876) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034767) (lf 7453232280287582666764) (lf 53332690034767) (lf 53332690034767)) (lf 3326231)) (node (node (lf 2885984291) (lf 8633995055385167888428) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 128657491050586) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 7453232287984164061210) (lf 59930430971973) (lf 59930430971973)) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 85772107743256) (lf 92919001325701) (lf 92919001325701)) (node (lf 792726454291169416) (lf 9372062981116543303732) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192783) (lf 8855491115348650704982) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 909818391173873702) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147957907) (lf 116558702215196) (lf 12147957907) (lf 12147957907)) (node (lf 132503030800529) (lf 8265096210403906191418) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571222) (lf 7453223270889304653832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007723) (lf 972891876104011856) (lf 1007723) (lf 1007723))) (node (node (lf 102265051635858) (lf 139649252048936) (lf 102265051635858) (lf 102265051635858)) (node (lf 11585104749883086422042) (lf 126458870415456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862871) (lf 7453376395475658784780) (lf 140202833862871) (lf 140202833862871)) (lf 3178789)) (node (node (lf 55528357437477) (lf 9150548925446248644652) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468229558850871362) (lf 131956831289446) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61029808136231) (lf 7969930273233320935450) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 112710479093893) (lf 9150422813661565763608) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670224) (lf 9372063008604333998182) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811091) (lf 7969903260431649685546) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 8634112156672061128762) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043093) (lf 855758703373565960) (lf 136903762043093) (lf 136903762043093)) (lf 140204243140798)) (node (node (lf 2214846491) (lf 8633886968994110799916) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 8191048005539336503318) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326251)) (node (node (lf 125906229436549) (lf 9150404814656219037748) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206375243971) (lf 8486529206778466173004) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243881) (lf 7453340377673756033056) (lf 62129454243881) (lf 62129454243881)) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 126455917625396) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 9150593983432754987092) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 7010555471708161441828) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731785) (lf 136349643374616) (lf 2214731785) (lf 2214731785)) (node (lf 11611234469) (lf 8855473083357955145782) (lf 11611234469) (lf 11611234469)) (node (lf 1531287650886656082) (lf 909820591472197674) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 8523800679) (lf 999895881279586352) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346057) (lf 6863008542915004121128) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322647) (lf 125358016593996) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844702937114) (lf 7674521151578461880332) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293453)) (node (node (lf 10625756950164884619280) (lf 139649520484396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 139652204838996) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 855766399954960406) (lf 15369789603) (lf 15369789603)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 3288670245) (lf 8265105214304626065460) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 8486484176279750525014) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 765703203097755686) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7674638256168252833928) (lf 9150341751067296202780) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 630578721601978376) (lf 135804653084887) (lf 135804653084887)) (node (lf 9372063017957162926262) (lf 104460987465790) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 972865490711134344) (lf 126455112319016) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120606745) (lf 123159664394326) (lf 8120606745) (lf 8120606745)) (node (lf 52232909938767) (lf 7969759128750899150860) (lf 52232909938767) (lf 52232909938767)) (lf 3277083)) (node (node (lf 11208532131) (lf 7896161321232462676012) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 125359358771296) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 7453277323980437848090) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369))) (node (node (node (lf 92368641532036) (lf 7895963151853741735960) (lf 92368641532036) (lf 92368641532036)) (node (lf 96768366002312) (lf 8264979114614571089974) (lf 96768366002312) (lf 96768366002312)) (node (lf 101553901350691461298487312) (lf 9150612001129799385178) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174940336) (lf 91266847932454) (lf 16174940336) (lf 16174940336))) (node (node (lf 12147990681) (lf 125354795368476) (lf 12147990681) (lf 12147990681)) (node (lf 1080961228892078224) (lf 9371900854828492554298) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (lf 208915397509228)) (node (node (lf 1286173) (lf 9371900844932887904296) (lf 1286173) (lf 1286173)) (node (lf 12550824091) (lf 126459138850916) (lf 12550824091) (lf 12550824091)) (node (lf 140202699612367) (lf 8191264172823892541452) (lf 140202699612367) (lf 140202699612367)) (lf 3309861)) (node (node (lf 88255274414891845003001860) (lf 8486529189186280128556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 136355146301546) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 972862189290061850) (lf 127008828350631) (lf 127008828350631)) (lf 3539291))) (node (node (node (lf 918828891648401540) (lf 117657945423896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053937981860438178) (lf 116560447045686) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6107603027) (lf 9372063014101892137072) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 8191327239711350259754) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044239291973655) (lf 9150548916650155622428) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1387172460461703204) (lf 9150639005135377612858) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136903762043033) (lf 7969885227341442498568) (lf 136903762043033) (lf 136903762043033)) (lf 3260675)) (node (node (lf 2080595991) (lf 7527091331768779194412) (lf 2080595991) (lf 2080595991)) (node (lf 1432179320012849182) (lf 119860458373196) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123710025179345) (lf 8191075027137100775446) (lf 123710025179345) (lf 123710025179345)) (lf 3211569)) (node (node (lf 8412526037914533249156) (lf 1474612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 981897982156300482) (lf 9371972922318135263308) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500738601) (lf 855771897513099296) (lf 66527500738601) (lf 66527500738601)) (lf 3424615)))) (node (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 1035927981531660455) (lf 7822338320538517733428) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114362968260804) (lf 9371972926716181774420) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315742797) (lf 7231979450987862016036) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436088337) (lf 8043744270026546003992) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 116560715481146) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916741) (lf 972881981371777086) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 882809987951788094) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 8486322021404397453352) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974220161174) (lf 136353133035596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245066907) (lf 693631315408535564) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 123705863905425) (lf 126455380754476) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 126458199326806) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 7969903249436533407766) (lf 15772442819) (lf 15772442819)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 9371927873127721943092) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 8486529212276024311894) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 7453340380972290916390) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 98966515908636) (lf 1237139) (lf 1237139)) (node (lf 11216124826914660876304) (lf 128655343566906) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631447) (lf 7453160220494521352200) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147481) (lf 909835983762571334) (lf 8121147481) (lf 8121147481))) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (node (lf 1405189057927249944) (lf 131955757547606) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 69825364418639) (lf 7969786150348663422988) (lf 69825364418639) (lf 69825364418639)) (lf 3440925)) (node (node (lf 11476983971) (lf 8855392013067104190508) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 136354475212896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369781412) (lf 8191210137324945391642) (lf 15369781412) (lf 15369781412)) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 1342104577746755618) (lf 112162400469046) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 132506252353743) (lf 9371999951612480929882) (lf 132506252353743) (lf 132506252353743)) (node (lf 958547) (lf 7231979454286396899370) (lf 958547) (lf 958547))) (node (node (lf 14295670937) (lf 139648446742556) (lf 14295670937) (lf 14295670937)) (node (lf 3959873587) (lf 8634058113476532584506) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 7453250292487068925960) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529118)) (node (node (lf 156132597514252) (lf 8855464068462118993960) (lf 156132597514252) (lf 156132597514252)) (node (lf 855786745484361882) (lf 139653278580836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621479630) (lf 936825695689637900) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260711)) (node (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178887) (lf 139654620758136) (lf 126458200178887) (lf 126458200178887)) (node (lf 127008761233574) (lf 7969732118148251156512) (lf 127008761233574) (lf 127008761233574)) (lf 3342687))) (node (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 972859990736568342) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763))) (node (node (lf 118209782161559) (lf 8634085118581622439964) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482917) (lf 1736788) (lf 1482917) (lf 1482917)) (node (lf 136904298930329) (lf 909801898499457032) (lf 136904298930329) (lf 136904298930329)) (lf 3482023)) (node (node (lf 6375596055) (lf 102266124582956) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 128656551526476) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958062288) (lf 7969732112650693017622) (lf 123709958062288) (lf 123709958062288)) (lf 3375413)) (node (node (lf 56628540153895) (lf 119858847760436) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173398212802) (lf 8855491109851092566092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 59930565173291) (lf 7674755349754201849888) (lf 59930565173291) (lf 59930565173291)) (lf 3441003))))) (node (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 131953475846196) (lf 100616656707747) (lf 100616656707747)) (node (lf 59928551710733) (lf 9372062994310682837068) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261609002) (lf 972865487422292000) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 8633995060882726027318) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 972865488697360416) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 7969903263730184568880) (lf 958549) (lf 958549))) (node (node (lf 117659959230615) (lf 9371999917527620468764) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309015) (lf 1884262) (lf 4228309015) (lf 4228309015)) (node (lf 1117015867454570648) (lf 999873891047030792) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260681)) (node (node (lf 18143888220177) (lf 119858310889516) (lf 18143888220177) (lf 18143888220177)) (node (lf 139650796044470) (lf 119860995244116) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859683) (lf 7969759134248457289750) (lf 1859683) (lf 1859683)) (lf 3178809))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 9150503893848021368884) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 8855491114249139077204) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 7969903257133114802212) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 9150566928849641881624) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 118755511091288) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 8191264200311683235902) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929289) (lf 1376296) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421721) (lf 125358553464916) (lf 3691421721) (lf 3691421721)) (node (lf 120410617757850) (lf 7969732107153134878732) (lf 120410617757850) (lf 120410617757850)) (lf 3227927)) (node (node (lf 123156108083344) (lf 8043699245025388494892) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 7969714100451206758426) (lf 57731139264581) (lf 57731139264581)) (lf 3162439))) (node (node (node (lf 1188972293469052932) (lf 3441023) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 92919941079177) (lf 8634112153373526245428) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8855473100950141190230) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 7674755353052736733222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 9371864826031473524794) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804116066455) (lf 7453205256490795139080) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712122584) (lf 972888577569128522) (lf 16712122584) (lf 16712122584))) (node (node (lf 120407060603027) (lf 128654135607336) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957909034) (lf 136354072559706) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 855760901994168332) (lf 123710025195727) (lf 123710025195727)) (lf 3244321)) (node (node (lf 8338730055520019054755) (lf 8486466138791496826924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834057990211) (lf 136354743648356) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616135) (lf 8191264180520473935898) (lf 61029942616135) (lf 61029942616135)) (lf 3424599))) (node (node (node (lf 112709673787525) (lf 9150404799263056248856) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670284) (lf 9150666049822886068324) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007715) (lf 882798992432857130) (lf 1007715) (lf 1007715))) (node (node (lf 954862087250788484) (lf 125354795368476) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12550856883) (lf 8855464078357723643962) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 7453340364479616499720) (lf 66526426865689) (lf 66526426865689)) (lf 17114775742)) (node (node (lf 1319069) (lf 7527082324569524437036) (lf 1319069) (lf 1319069)) (node (lf 1482909) (lf 136355146301546) (lf 1482909) (lf 1482909)) (node (lf 53332690018337) (lf 7010456384819777716246) (lf 53332690018337) (lf 53332690018337)) (lf 3244331)) (node (node (lf 125906229469349) (lf 9150666019036560490540) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416455883) (lf 9371900864724097204300) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 7969759139746015428640) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 116560312827956) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 9150548947436481200212) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15772434634) (lf 7453250307880231714852) (lf 15772434634) (lf 15772434634))) (node (node (lf 2214731789) (lf 126454038577176) (lf 2214731789) (lf 2214731789)) (node (lf 11068532859376786243596) (lf 9150539923744552026166) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8043744303020015894674) (lf 972868787232243750) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 7969930285327948841008) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 7822194198753371848744) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 2080894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909840411) (lf 6493929530858903093260) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 10625473221738958618640) (lf 128654404042796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 128657088397396) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 7674701301061115166742) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 9150539922645040398388) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 9372026969911710318676) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 999889284209819684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 9150638986443679940632) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 112162668904506) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 7453115184498247565320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 8191327250706466537534) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 119858042454056) (lf 14563942553) (lf 14563942553)) (node (lf 8120623129) (lf 136353669906516) (lf 8120623129) (lf 8120623129)) (node (lf 69825498701915) (lf 7969741114352389636108) (lf 69825498701915) (lf 69825498701915)) (lf 3162395)) (node (node (lf 2886000675) (lf 8855355984270085161004) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 131956025983066) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 7969741122048971030554) (lf 57731139018789) (lf 57731139018789)) (lf 3457357))) (node (node (node (lf 92919001391241) (lf 9150287705672744402968) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768366002340) (lf 102266795671606) (lf 96768366002340) (lf 96768366002340)) (node (lf 62128917192781) (lf 9150666042126304673878) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974480) (lf 909818391576526886) (lf 1974480) (lf 1974480))) (node (node (lf 14295441555) (lf 117658213859356) (lf 14295441555) (lf 14295441555)) (node (lf 797232803100295312) (lf 8412670162993851039802) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 6272640657369000624136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 999917871512141912) (lf 1007707) (lf 1007707))) (node (node (lf 119857237680274) (lf 9150503887250951602216) (lf 119857237680274) (lf 119857237680274)) (node (lf 12819325099) (lf 128657893703776) (lf 12819325099) (lf 12819325099)) (node (lf 140202833862863) (lf 7969885229540465754124) (lf 140202833862863) (lf 140202833862863)) (lf 3195173)) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387799623) (lf 136354877866086) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 108203214782563847118798918) (lf 936833391868379162) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987))) (node (node (node (lf 112711552835717) (lf 1245208) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898653840) (lf 9150666053121420951658) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811059) (lf 8191264189316566958122) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 8634031075386093895708) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 8855473085556978401338) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 7453367386077380771848) (lf 119311441764505) (lf 119311441764505)) (lf 3187075)) (node (node (lf 2214846487) (lf 8855247897879028072492) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 139654620758136) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315872) (lf 7010483406417541988374) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129207314784459) (lf 8634103159368411021388) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500754985) (lf 7674701306558673305632) (lf 66527500754985) (lf 66527500754985)) (lf 3506533)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 819750800968704162) (lf 128654940913716) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 114912724082829) (lf 8634103163766457532500) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207784521898) (lf 7453277329477995986980) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 9150620988537844842550) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304900) (lf 909823889604427824) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8523800663) (lf 7453367415764194721854) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 100066832859176) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 126457528238156) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388194831515674) (lf 7969669056758351577100) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162383)) (node (node (lf 10625756950164750401552) (lf 112161729380396) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 119861129461846) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 7453367393773962166294) (lf 15772475619) (lf 15772475619)) (lf 3522875))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 9371909858729212428340) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 8855419057754612645974) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 7453277330577507614758) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 123157785346106) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 5682272789415183171592) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 891820485338775620) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 128654135607336) (lf 1269787) (lf 1269787)) (node (lf 8120508441) (lf 125358687682646) (lf 8120508441) (lf 8120508441)) (node (lf 69825364451415) (lf 765688909446594572) (lf 69825364451415) (lf 69825364451415)) (lf 3293467)) (node (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 126458870415456) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 7969786158045244817434) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342673))) (node (node (node (lf 92369178402948) (lf 8264898033328603856920) (lf 92369178402948) (lf 92369178402948)) (node (lf 96768365985928) (lf 8412553067204515938358) (lf 96768365985928) (lf 96768365985928)) (node (lf 12396716473473078771728) (lf 9371981937213971415130) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16174940336) (lf 7453277332776530870314) (lf 16174940336) (lf 16174940336))) (node (node (lf 14295474329) (lf 126454307012636) (lf 14295474329) (lf 14295474329)) (node (lf 1466419) (lf 8265105217603160948794) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 8191102041038283653128) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 18143888236557) (lf 8265105207707556298792) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550758555) (lf 128658162139236) (lf 12550758555) (lf 12550758555)) (node (lf 140202699579599) (lf 909804097522712588) (lf 140202699579599) (lf 140202699579599)) (lf 3162407)) (node (node (lf 95119098552483) (lf 8634103141776224976940) (lf 95119098552483) (lf 95119098552483)) (node (lf 117661570228418) (lf 139653681234026) (lf 117661570228418) (lf 117661570228418)) (node (lf 135805189808295) (lf 84669778165786) (lf 135805189808295) (lf 135805189808295)) (lf 3244383))) (node (node (node (lf 918828892453732493) (lf 119856968712216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064430763) (lf 117659958689846) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5704933443) (lf 909801899371872264) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 972870984980430890) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965458) (lf 8412697168098940895260) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12148170917) (lf 9371999934020294885434) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930389) (lf 7674755336560062316552) (lf 136904298930389) (lf 136904298930389)) (lf 3293443)) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 1432213954964701214) (lf 123158993305676) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123710025179297) (lf 6272631657866327261206) (lf 123710025179297) (lf 123710025179297)) (lf 3244337)) (node (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053955576194228418) (lf 8634112166567665778764) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66528037642281) (lf 7969876233336327274528) (lf 66528037642281) (lf 66528037642281)) (lf 3457383)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 8412634130898297126964) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114362968260748) (lf 8634112170965712289876) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315742765) (lf 7305766427282834440228) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 8265105198911463276568) (lf 5436219409) (lf 5436219409)) (node (lf 11879686285) (lf 119859250413626) (lf 11879686285) (lf 11879686285)) (node (lf 14564368581) (lf 104461457276990) (lf 14564368581) (lf 14564368581)) (node (lf 7986667575) (lf 7453376422963449479230) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893705) (lf 8633895973994342301736) (lf 5972893705) (lf 5972893705)) (node (lf 1107986125593821334) (lf 139651667968076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 7453205258689818394636) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 88521156264080) (lf 128654404042796) (lf 88521156264080) (lf 88521156264080)) (node (lf 14161600707) (lf 128657222615126) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 909809595483504662) (lf 15772442787) (lf 15772442787)) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046832169) (lf 9371954894725486215220) (lf 7046832169) (lf 7046832169)) (node (lf 14966989007) (lf 8634103164865969160278) (lf 14966989007) (lf 14966989007)) (node (lf 62129856946281) (lf 8191210143922015158310) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 98966515908636) (lf 1269907) (lf 1269907)) (node (lf 1369155862660448272) (lf 131953878499386) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 118211661586583) (lf 7969669054559328321544) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032793) (lf 8191327255104513048646) (lf 8121032793) (lf 8121032793))) (node (node (lf 10404224882845128286226) (lf 112161460944936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 792710507210866700) (lf 69825364418591) (lf 69825364418591)) (lf 3490077)) (node (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 139653010145376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909249589412) (lf 882790196339834906) (lf 125909249589412) (lf 125909249589412)) (lf 3490133))) (node (node (node (lf 9887652997286160605188) (lf 9150359763266782461976) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1342130966025822242) (lf 116560447045686) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 132506252353741) (lf 9372026973210245202010) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007735) (lf 7453340383171314171946) (lf 1007735) (lf 1007735))) (node (node (lf 14295670917) (lf 112160655638556) (lf 14295670917) (lf 14295670917)) (node (lf 12282405043) (lf 9150566947541339553850) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 765686710423339016) (lf 53332287348761) (lf 53332287348761)) (lf 14093884496544902529086)) (node (node (lf 156132798865420) (lf 9150611973642008690728) (lf 156132798865420) (lf 156132798865420)) (node (lf 1532085) (lf 128658296356966) (lf 1532085) (lf 1532085)) (node (lf 1144037465621446862) (lf 8191327223218675843084) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3309863)) (node (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865442498) (lf 8412670172889455689804) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1108012517094375590) (lf 7453232291282698944544) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408225))) (node (node (node (lf 647199) (lf 128653061865496) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 131953610063926) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 972859991139221526) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 7453367408067613327408) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 9150593952646429409308) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1753174) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 909801898902110216) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3514795)) (node (node (lf 6375858207) (lf 1409068) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 131955086458956) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958062240) (lf 7453232285785140805654) (lf 123709958062240) (lf 123709958062240)) (lf 3424565)) (node (node (lf 1324087979945549858) (lf 123157382692916) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 7969903254934091546656) (lf 59930564976683) (lf 59930564976683)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p28881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41861149060a0cf38f473d8ce71b1a025c115811320cb05d41848faaa0c71d6c410879ca0c308bc670505f860a0c1c6bf505d9b5a36e46608db51ad208ac1868097022605ec7d54f47805a3d1a826c02b2099416e417872e9e2b00b478a5059836a07ca77fc02f1dfd415e05480528e3b1c7404050558166414e21e8088a0a302cc21f80888e371c6c031504f84420152826c12300a1412e3d38700a09305540cf5047a0260652390c72101010b2e16580889f8b02047e280f2a08b0a9c044504380923fbc0ca5041860a3e5281fc43f0ac140f61318007027d40ee3168bd68f673fb43b34005812e10d42e5800488a71ecc22950399fda011281bc10d01e51ed67f687b4800b090400250358e2e02027cbcf97040140ce0898faaa05740ac0404817906e205c3394227844e007c020503186860dd2817cfed0eed3e367c68048a05b043404a822b1f573f4c3ed875f03fe001c0018faa9fa71c243958fd28e431c84101502b8e3a1e7e401879e9f6315a40408fb1032940a613e82ce9f6f02e40ba8343061a04fc80e8fc70e651bc600580811f6e1bc2813c7db0ed5409625b8102a04705dc81147ad8f461eb2811c375027e1e843ed87368e371c6c04050218e320202788c08108ae3c4438b501f9fde063a80ec0b901e1406e1a1825ca03311ec2958512a02f0aa41c45015908a1e3e41b878ea0273f1c3a3501190061da2807c25f201b017c3b587db0e29402e052829d059d4026052829d1fc11bce37987b6a00f1b54412883710691bfe37f87be9f130a9c7c447cd906e1f32802cfc70ecd209e4148826a0071c7c0404f3f8f921f9442447bb906e1eea3b1c7631e7e0aea800c20b06353ffe107831a8dc31a5c29886e09ffb0b741b883489ff7028c7c54841908621047984ff9824e015a7fbc0a10df53fd641787629fe706bc2e682049fe320843ad4fef8e8e3fb641087049fd702047e280f68f1b210c3c64fe98af6069a387c8310e1d3e3e7c782bc9ddf19cc36a8eef10293f9e7f186e09fcb1a0c7988fe38daa3bbc4204fa58ce63e943f34fe1806601c23d4c1af1fb6097c3ac877b90621d92390c77b0eb51c6e38b882f0e191bee01480708de7020437d87208ddf1c6c040400581021c5c38d86ef0de61c043d4800500893f7e41087a89fbb1d5c7ed47ab8ebe1f6c3d54fdb835e08027ecc165033d3f5e08580529fab007404681131f813cee0158f3a9fa7010400080f09fa3017c15d870f1f9f20c43ba4fcd805601427e5c43b01113f267e280809f8f20843934fc58e4e1dee410871a8df31be43bd4005800a0f327c5c1651f153f0e41787229f8301047c6c0811f1a1c027dfc8030e693e9e7d387569f7b05d40784fbb905e1d5a7dcc8310e611e9e41787a69f6f20c438c4fb381363eca7dac22903fe063c3ab882f0e853ece0c780811f633e343a14faf817a04027d6c72910061d727d5c0f100823ea63918fa7905e1c027d2c84310293e8e0148fa1824e014a7cfc6f90ebd3e761c48f9b855e0c7a7ccc8450ff720dc3fd4f978ebe020437c871e83f30ab413b41f183e2003c0fc4f95835e07fa7c9c0c502a53e4615d8f8f81021dcc7c6c82f0e2d3e2e01880709f1306d410b4f87855e3e160da8218901f192c37ec6fd101d3e0e34686df1dcb3b943604f818022005c0f74f7f805e3c127bec44708393dee22285609ef313b436241bf837e070434046ff8dfe20b27bbc1890add3dd607e831e80d301a42114f6f827a0562798c68d1e6115c636a85711ede20d27b9c1b900313dc634c86e09edf20dc3ef4f318d961b823bfc6d51e621dfa7b6c4470c9d206640c86729ed7118c32a4f698e7a1ef641487bc8f971f2c42187389ecf1a843734f658d461b0a7b1c7d30fca1e527b0c7b91ebf210c3e54f5d815e0b3a7adc7b90f87210c3e14f599eaa1a027abc8290efd3d5600980150b413d4e34f84df01de12ba7a8c2ad04e53d3e15582749e9b0ec420e4f4b87de10723f0c56d08df209c41487e088cf119c042846e9e93003400a83ba9e8f02ac125805085f70bec06080e09e1f0e747874f4588820e741fe4f4382423d0605e80e09e7f20bc3b94f3d888a130c2ac4f3b815204b40294f3990061ca279bc5590d56157279ac6850b6e3cce36a87eb1e6320a441c41b9837206ec34044cb8d5e132c22083d89e5f11041eb4f2d88860ff2099c0b102653cae0548127033d3ca6061848e9e4f19d433d84cc9e4b10fc2ac4f23802a0e641cd80e91e430bec3404f1f815204ce09980529e3b048405e80e29e37264c1b08aaa9e331a843624f178d461b1278ac0ab04960152789c0af05a53c4641787b29e1f11041fa44d189a219dc2654f0d83ce1702785c4cd09961abc7844efd872e3bf2784c43d1e0f0e541ec4f05815a0152781c579087e1572780c43d07b13bfe05680529dfb105477dc43b07e93be621e83d69def07b40ef80189deb1b3c1f1861d1de71444778c6d50f963bbe42188329ddb06f41394eeb904a1fa641b87e88edf1b3c315828b85161b543b7881110753ba633f8677041e0c7a28cc6cf0a72146421986dc9dcf1b3c1f185169dcb208c771c84310813b8627e86c49dbf120424180189dbb06f4155821e9db71b3c295847b0a213b66311840c9daf2bfc26e8b029dab3b541968a6109ba299276ac92d09ba24c2360c6830d81) (ReplayFast.packedGroup 6 0x1bd40054fe1812a3f827dec34302ee0dd27d1c0b91f793de636790188dc31b2c3704f2f8d4a3de217dc03705f51dae1ce8f2e8e0b05940968fd28c87190c727408180a2020471e8e7b1cbe06bc7d58ded01361c146a182810ebf08a43b147059cf63eac6f6809b1b7205b472f81af0ebe339c11580311f5e042c0928ea50ec609f47e78ea3014e3d34038870502aa20843a3818e8ebf14d40958ea51d521b2435f8b0c8a6b00a405080528897028c7d1408180a2112c040875f1f5614d46d68cc11a3236c46d2822b05021c660d7825f0e321dd229ac1770a6a1dac66e8d331bca025c115801d02ae04647f0d01f00811dae1a181af04c61dac11587868ed7331c3b58cae8a6b38cc66a8ddf1a5a0d0c04b8157003a0a0429a479985021d8e3b1825e8103112c040875f9b6a38dc1bbc3771cad02062258051010236c47198cdd02ee025c1158fab1bca00c405e8faf024a042c7368305122e29ac126875f0f32029c7358fcf8ad6410a3ccc07102aa3ed430a81a90eb51d7e0eb86150eb7167400c472f82d201c2040c44b00a23f3c7d7810b01020ddc660809704563f8438bc75f0fb61c240244377835e0d0c131876710421d6a040c10b19aa36b46ef823d012e05dc1a1903304c6001c00180410e021c1441788210e2e1cbc3cc8747010205141bb8195084a142c36b85390ac615747255033847a025c818c767203b20843828048a0271c9c0c7500d82423f723adc75b1fc30c148308f949fbb05a47e9c0a3033d3f3e0288fab82423eba74fc0a3054201c2225c44b1b6a3a7c71b4f1f824e040274fce57035e1d961a182630eca20c43cd8177060a40c2225c0511d3e112a111c01b005a383c11182871fa13a7e1828a5a8ed7024414081570e2b0d0c131876b0fb61c54394800100bd1e1e3b388210eb641023bac09b05751d5e12f876b0fb61c54824805e8e6f0c148314731850209fc692472982ee0d0c391cfd3027d112e7198dad02ee0d0c2258ddf01361bec696828102ae09843b587db0e2a1cdc81946fb81360d0c0bb80a100521c8c13e86fb02aa1c9c7eb818e8e4f1d243a2880310621da4398903c8e470d0c04d80a104c21d94418877505761c7e110904c8e333f3c3b2444b824e0404006844a8a6b4034130444b824e415a028c53500a238f473d8db91cbe36340ba81af089637b404d87191a86055c184810f1f691c666dc844b1bda026c0d780b902ea02841848229021e3ed480e81af04be1ea43b387650b86208441887270e3203cc04084a3079210941ee8e9e889706bc2258d430502097c3b388210eb60c247d5444b835e0c241148133a0da3e5207bc27d1ff501460288db51c6e395c6c48177068606bc186905c80a3014478f8fdd1b623614699817701720c3404880f71c1e04cc6f28157021e0f1e0bb8f252026063a099c02d01523f5c1868f250e461ca441788030ee61e1c3ae813281ef02440d58223050e008c0ff875f0eae1f6c417871f0dee1c5439587730102002c03180f7057a0e341e3844b094639a477c8e6a9fbb06bc7f08fdd1ad140ce02f8001027d3f860d7830d1fd60c340d783431fc2098a7f5cd190502097c7f0d0330ecd3c7e7198dad1afe34b40bb834301720a04130876b0fb61cdc09f81571e76377a028c73300a236c46c28fe11e3e043c6f24f1f8052045c78f8e6c9fc30c340bb802901423c943918729105e200c3a187730f0e1d740998de50136063c0aa86fb04fa413c15d413384520cec1018f8b013e39ac0998e6d0d7e39c27c5c2bf0bd639c2028cfe11ad20c340288feb20ce026c6d24051835e00a4050810b00a208847ca875b10421d9c12f827d021e3e2c6d25067861a05ec0d78feb1b4a40ac819c8210eb63eaa815c0a10e8e1d9c0c7825f203b055413e86fa9fd706bc05082291f2a1d6c410876704be09f47c54fe1835e3f761a182630ece20843ad905f1f5708a47ca4f2582ee0c3480e4733805202847198dad1afe0d0c0bb8733013e026c7238ddf026639247d58fd71e493eae6bf80b9068602847ee81a09e4b02e43b3876b10421f6c393873701e6051425184a90a16392c2bc8f248e6735fc05c8e3306861ccc0858fab1fbb055482f90229f5700a4050805104421bec0d0827d0ec51cce6bf81771c660d0c050873302aa06847d587668e6735fc05c8177068604fc3998fab90421c9c82f901c8a6b14d48338db89e9b025c02447a18e02170c4178fdc8e6b005c00a81f71e9a03a229acfab206638dc7198cd51b5a35fc82f81148343098c13081ad04fa3f847054115817205dc04b83430e6a051409f81550a6a392c0d0810d1bbe028c08a41a182ee407439388210f3a40c208ac10b022a068472445358a6a3fac07b85390e561e841bd45358a6e14d4815837a8e6b1ccc39a882110061c9c3b4901d04c2043413e8ffb1bbd40ce7d5905f206633046da8db11ad208ac0d7817b205a3e546d2906d8eb620843b3906b9ff641a613e825ea06705dc8198343035e4176131876510621e6c8185033a066395a0d0c577034140ce0bb8d8519ba08ac8194fd39fa6098a808c4850a4d3f4e80887349f574174833817720be3eac71b8e3319aa35fc11e8097022640c47e987a18fb61e827d5c17720c241a46708d891a76044c0468faaa0d305dc8318d8519ba40ce04b9032a0c705dc81890631f29)) (q (ReplayFast.packedGroup 6 0x14c74fc123193139ee0518165033e04b40908843197932664218d70992f184c5954c8d82f2322e21a900290870c243d9cf951f5a3e8a0c9c02900a503c60c980f08ee73d7c288444d8142015215ec2ff067e0e120d9cf5f0a5a1442078c2bd1bbe026c0788cd50366026c0b681190a66382c019877304fa1ecc0aa8071014e391c02487010e0e1c243d287490df2065422682be8f67046404d818f0efb40743a3477385761d8c3bb80030c873fb402044a5872a0ef219ec1ad003e0c2e12f87b3008103c615e8ddf013603c40d9cd2d02ae0a047e880030ec506c601181ad201d03c66ef809b02da32346458535021604c40918e491afe03c413e8ff702aa190a078c0b9013614cc0b682bb0ec61ddc3bc81b103663f1c3c4874901e203cc0ca830b094a137437b833d0efa0bd2321c18f0e961be415f86431c9914ce13f8c96857b014429982bd10860bee1108222857b34b40488281191a322c79d8cd5003a0bec0858121025e01046bf8e490e021c0c384817501721dcc7e18ff50e1e1be4181830b01e6097c03182bd094a06cc3118eee85f7007464c8e0b01220a0474f80b11c8e3b646bf80bd1f56040c18a8e7b017a00dc17d81a31e3a11f427581b90d0212841cd80189db305d47ea842d1c9d3a7e00e819f1cf7055402f90390e2132660488281192f06b43b14843847a335241ec39b07321a023cdc17908561bba3b9c0411f523e8a299c70519aa08f43828cd50a661ccc7054533812e007c13f81ad04be1d9c7ee8fed0216010218cc6ab0a9a1b920c9c23f1c9904560e880818ea21d9a028c08105fe045402881931cf636d472b8c97193234ec1a18177035e098c3b387690ef63fc47df879f040a0dec34a83191bd2055c04781430e2a408429c82850c6e0dde7f186dc863339ec0d7834305fe098c3b38ff103fe08848308223815204b47e6419380a2045404082ff0a660ddc6d88e5f1a6637940bb81570452064c66e801d02323f820c9cd331bca36c40ab809102ee324c64a822306321e6c0ab82290122000c7e88289000e05dc10187210eb21d747dd870f1f721d243b980610282064c0c782bf0a5a113c08e88390fc615b23cdce710b9239ca18cc22903fe20f43ae8f9f1f76042c029874920061dcc056819306320afa299c1150452020408a837700a234cc130809105fe1e6c66e801d0a66098417f81ff0356383c09080bd02061acc18d816705f51cd60aa81210e6920fe20688218f6220e23cdc0a9024e1e6c707879d805a014a3cdc091004606ac14381ff0eb21c3c02f81551e550dde08a805101020bfc0d78feb035e0ddc3b38ff1045207fa1bccff11f290dde131825f06860a046a14051822a01441bc8e7b06ee36d21bcc051022a020417f83791b62397c66e81770456025c3cd8de510423614018879d021604947368fcf1cd6029c41f80031fc201040aa87091d3e01c241fc1ff107a3eec0aa8773108601c23cec11905fe20846c2822b107e07fc00181ab0f3a3f8274fc6f9108709f43ba483f85fe20846c280970eba3e7c3a48709031e089c3cec1550e6a383a3cdd00d04c11cce01981691d3d14ce7cf870900890de608a805101020bfc399837919ce37b41158f951f3e1c2408c8f4c86f306bc17f8379045633041a18fbd04c61dec3cd4379835e0bfc7ca87590eba3e7c3bd87490f3e1c24131825f068609fc6608da51b52025c410817106f235a4801853302160122299c0bd0e6a05540c78193023614cc6e290251b8d1cd605e82fb02061acc18d473385fe41840d781328df71dec835405180a20dd609185348643080c7c5833a863311347354261863219e4190411581020bfc6d68e3d1c6638dc1a181151a5a0a0413087690f3e3ef208acdad1c7a05dc71983431c6e020417f86fb19aa04546bf87331bbe0dd43ce879b0f121dec01880bd04c609840d48007035a09f400c90231c1605540d08079014e1cd41798119047a0ce2399cdad022a40346bf46fb9b5a38f47198e370e661bec3828dde907b026c7da473580221cd241dc6cb1fcd20de01c8f22906b00ac02944cb89961332418c6cb1fc920be76b8b0c905305bc81b482182de40b240cc6d11ff920463658f82900f1b2c7b846098d9a1822305c6cd0c15181e36686068c0b1b3430245158d9e1452288c6cf0a2116d634285b4900b113c76c42f58d120bd224cc6870931125e3438496892b1a1c24a46dd8d961b721a3c6d1068d145e36785168a271b3c289434d8da20d321a5c6d106950d26368834889271a1c24946df8d961b7a371c6cb0dc516de34285b68b631a142d845b38d0a16ca401c82910311fd641487f48f8f20a43e347eb90521faa3f2c83710691cee41b873a8f1320843c4475190421d423d2c82f20691e5e3d287968f071e943c147718f4a1dc23a0c7a50e811f8e3f287e28fa71f943e947c98fca1f223dfc7e50f7d1ec63f287b08e7f1f9439f47ff90221ffa3fbc8110fed1ebe40887ae8fdb20443f646f790861bda3fcc8430ff11fc642187f08f471e8c40347dd8f461f723dbc7a30f6d1f6e3ed88048eab1f6c3aa47d990061f623c5c8030f151d2640187488e9f20c43a746d5907e1b5241cc83d0da920d641a86d4906720cc36a481f90761b5240ec8390da919ce40f8672903720743394815903619ca37bc8150ce5002e37b800a8deb) (ReplayFast.packedGroup 6 0x47c0898e6d1b0a02f40819025097239bc7348179000a39c2144c83d077d080e08582291b623cec6f2809b02da04740878e6d1b0a02f40818101204a12e417f8e6f1cd210d43ab8720801303c400582291b6201440048de502da080c66e82891a6600740ab8fe0851308a404d816d20ca36141808e6b00620a22180c0bd1f9e39b409290251cde10ac7d842898136029c1448155031e3f843a580210df2399415d841b06150a26053807100e609f420d82bb1cca1ddc0108642840737946d8816d013608a41b6837502ae063c3a3874b1fe21e2437c83211b62379404d822904063e846c2816d02ae063c3a28fb90e961be415d828902460bfc1808db11bca055c0b68c93192a040405b813f08a340741a343759a6608a41018fa106ea3612101c16d01361cac7e186f90e860aec0c7827d02aa055c7fb8d328013002c0048091012e34cc3828cdc801303c400582291b623cec66e90651b0a1144699820300fe05e473781210452337400e80410e023eec3d390651b0a1c640ff8009017a040c25184c3079639a2101c22919ba41946c281210452337400e80410e021e947dd90651b0a1c64101875f0ec702f4081475f8ebe39bc21c8e728ebf130c73487578b9639c238cc2ff1f55114600580f11b623cec2288cdc8ad7111438c45338b221852228c22920ca40346c242bf8f560f3a0cbc3091f4602867d68202801703c40d7800b050202443af400b81e2028468c8229032e042c73d800b023214d4660419781e202841148d19035e01443ab809b0a661d8c6d4827d00660afc03f816f02e635a46e3879919823f340538dc3032e05540c2807907fe01243da8450832f02f464681251b8a15ac3be8196991b040481282ff1b8a3e542b5875d0e92065a3cdc12300a51e663b1827d1fee14cc6d4803306ce323443f8dc9025637143648f8a857f026c11481af0ec609f415f8cc11ffa40b215fc229035e026c3b1827d1fee40ac0aa8ff11f66063c7ed874b0df20afc3198dca8eaf028468c8da501e208a43828cc10f321ccc6d4471989860f72050c0f10f36026c0b680a104521c64085811d021e354c68980bd0202040c81282ff097235547ca8fe71a991c66114809b02da1d5c65780490e021c247dd87190f491d5e1148f23035e026c76c816d005a1d5c0aa81231e991d5e114809b1f66063c3a3874b1fe21c6637c8fdb057e18cc6ac40a18f3603c402880a10e320464115809b035e1d8c13e8757205b00c47e64fef824a40927ebc56b00923fbc0c84f1d888a0f5a38cc16d013608a438c810b023a043c67c8cbd017a0404081902505fe12e467d8f951fce33ca38cc09b045214cc6668033035e1d8c13e816d108632f438c815500e2029c67b8f4d024a33e42b58f1d03293d3605e810101c20bfc1798f4d1f291c66114809b1f66063c3a3874b1fe21be47ed82bf0c6633fa050c0a100523f5c38c4d9f9d8e10e476147198f3603c438c902d045202840b6809b035e064c0918fb32056063c7f8874b1fb61be415f86331b3d40b60788229108603c238cc79b01e205547fb827d04521c627d0c3091f4506c614181b09cff0b6c1a340f19b5a03c47194075814e06bc00d80211cfe106c03a827d1f41407e79c86f4a03b1e344195019872a0eea807c01707793ff6045875781061d5c024400b801636927eac1b903e53ed62168e8c88a71e942294f8b8d7e2d9a78ec0830e2e1d0a74fc2ff0709323630a85910b3e07da3cdc0f10452002a185c27d00e9002e07881af0016025c78e830b1a3e0a0400e825f0ece3fb47f5804086173c74005809701e20144185808301621e6c08587170e02010400e81211e451e6e04b81af191a3e2c3cd8281003a097c81c87668f37047c0898d531a263eac05e82ff204a3e546aa8ff10f35323604b81af00921c047dd8ff503fe097c17f82811d3d1d5e3808717835e3f52185cf1d0016025c07881af0e2e042c0908f23050200741854717812e06bc3ab8717023e044c6a98d131f5602f417f8103204a3e5425c8d551f3e32346a64717835e1d5c04b8f230e2e3eaa3abc097050200743ab4f1d8016025c0788f1d1f6a3fae085811f022637fc6b880bd0202040c81282ff097238047ca8df902f23f9e7cf8c8a9fcb0d147774fb59e3a002c04b80f1035e01447da808300921c047eacfbb1fea0af60ff82bd04c53ed63cc8ddb00663ed47e8c27d1f9b05ac0384fb5812e06bc7d0d03104bd1c5e17f87171f293c7600580f101463c740858fd89ee306e40fb4f1d9fba1ccc3cc8843024235ea3ccc09704fe0cf2005c0f1035e002c7b887991a3e0a0404887628f331e640488f3b195d1e660d78f1d0f3232ba78ec10b01521e7478e4f8b835e1e646a84f718016042c7b88535198d0de61bc87669f070f241c34f71801639ee0858fdc8e63172c2148f96801703c4005808b012239ec68f8caf0e6200b47d08f228e6302440d7873104be1d9c7f881ff05fe3a7e7d58f2287bf18ec67f43c98d561b92005c0f1035e39ec0058d1f198e0a0412f87671fe207fc17f8e9f10863ebc6b8400b835e3cec65782810f52097c2e18767204e3f1c7f881ff05fe3eac65e8175017203cc80184a30792109467983df071a0e54005802519dd3d363ae878b06713c8e4218d129e3b06bc76cc5330ec60a046924e7b81e200c473d8cc70142))) (q (q (ReplayFast.packedGroup 6 0x92c0168ff90ebd0bee0d783430e52098c05b87671fe205a478f82ff05f63e5238cc1af02aa14b4673834304c61d9c7e38f25197a04840cf452d8a5a088c11088431e563632296c1af0686098c3b38ff11e5605a6111822120be3e52028c047035e01440b484570e32339c66383431f6e1c9c1318cbd03221da43bd85631f7e40840a1850b0a5a33ec79e8cf3086e33fa38cc7191a8603dc68f4719808e00a43cd871900521d7e3858d8c8e3306bc1a18fb704c61d9c7f8875f0e0b03dc6b8416980a2011c0b48ce7195e3edc65e84a982423f620b4c051008e06bc0b48d4306861ca47db8263016e344c3b38f1f209a3fc417f84a882d305a4382470ba09e210a254c2211f29014602381af00a21c6422b84a919ce0d0c38544a9835e1e64254475f8ebe41323ccc155035e3fdc014827d04be1d9c7e387990f361bea3ccc1551fee09f40148055035e097c3b38ff10ebf0884820471980a2055402381af0e0a339c1a181770e171c641314705808e06bc00287051a860d0c13187671f8e3c947958d128e0b06bc8048ff704fa097c3b38fc71fe23cac37d8f2520be35ec1128f948df73e846c64051808e001402886fb195d01460d780510953350c1a1802b04c61d9c7e38f250f36344a028c15500a1115e0bb816d1bd905167e38f2480a33fdc01482c100a9011e0028dad00a233540238d2d028a377c0b684a9011a007422b80b31c8e010c38087030e0e1e94387874900c211240c84457800a36b40288cd5008e34b4254808d028a377c0b6801d08ae1c0438187070f4a1c3c3a4842500c206441ff8563089211a47234457811a00740214145800a38cc02880471a5a05146d68cd502ce02bc0d284a90552023400e81b11c161d7c381870b0e1e1edc02f827d05a618f472684571c8e15ec72486c90d7e23b222bc1a50ac6023438284568ebf02bc02082210e2512a6046801d02aa055c6ef80af034a067c09781211c9235fc0ba80b90ebe1c047f68fc301e612a472585791c9e391c3bec42d0ddd1d7e02082431c9905160288cd5008e34b4046801d1c6636b471e8145027e1c0402141459b5a38cc0288cd5008e34b4046801d028a010a389c29b059d05160ab8ddf1c7a05dc1a1808d0e02416c7fa87a504c6001c0a2850b0e251cce2bc81a48e271094727842d0872391c72585791e063cdc373404780a23354002804704421c4c15482392016382a389cdad1c661ccc6ef8e3d0e26014466a809501ed1cce0b487328e27011c002805119aa0554389473380a2335402380050e27402411c8e0a808f0014052805119aa36b471980471bbe025438987331c7a0aa43af801f1c1605ac804475f812a05b40208fed011210943774733827e1c04020800100061ca209fc34320b63fd409f800704c51c4e05286fb82aa15ae018829f00e1011e0288cd51c661ccc0238e0a8343094c1674047803e06b402387011fea41aa09fc34302ee04fa07bc3430ad501466d68e331e76377c0288d2d000a03dc047815702da008c141805f0e261d240c74051800a36b47198f3b1bbe068471e816d00a21c8470581ad0df6027472387311c96048c0988d7f1c9202e425480f30e4a1dec12f827d0e8705ac7fb47318552414237dc7210df6382a390c2a900e91bee39082a9015606b40918d7f0e0a1bea390c2a902da02ac0aa8ff7201209f470581ad04be1c663bd90210e0b10940444081835a097c04081d28df705b405c871d0e463ce419f8e9f1f4506861a181a11a5a055c047856a83430d0c05580510342048c6bf905f0172408a0d0c34302aa06843b481230f3e190e82f8fbc8ad705b480943018156014a095c38f079503de78a8e0a80eb092c80540518156064a005c24b0445002614f8ffa800b001471b8db51cae0024085800b19c2418408c811f022637a47438d891fba3eac05e8d3b05fe4094081808d1f2a3a2425c8f9f02f2322c741400b9c6e002c0858051011620d2028c10b1c6e395c0d780511bd205b408e810f1d0e362405e902502063a2425c8e8b1d06172c21a8f9680a300ac0859056801300146da8e571c6e01440048ce120c2210c6c480f71bd205b404a80751a7600740ab80410e021c0c38387a50e1e1d2438b842500c2064404183ff0ac611242348e8480eb02540b680751d060c047c64075812a05b42b58e8500ea0104746870102561e922b5c09502da3ed47c6430b817a042207bce57108636241858099011a3a1469d8e8d0ad63a0c2e680f68ad7395c2b585c301ed15ae21e83d907ba0e841cf84c70d020c447d5430b861634ec00e80410e023eec1bac7191f290c8601d83ba861706bc07b85c306163a242b58e8d0b9a3a0a185c179061610e4746430b8df6408207bc0f70f5104ae21c80751d1201043d0856a8013001471b8009001708c47454009800a002c6f48e371cae36d44218d890012022c0478d3b0052014c0958e871d161afc30986c917a9002671b8db5108636240918008860310dc74640099c6e36d44218d891bd205b40d785351a76055c0158053010a02b47428e8b00121cc474140098406002426184b90f4a3a2474387430ace0642101c103002a0f5a005c0051c6e02a40058221044a385c078c02d00a9002e0028e571c6e36d44218d89024e02a441a4009885210ac74184c31d110016078800b1b620024085820319ba) (ReplayFast.packedGroup 6 0x37b202fc1af0005006e110900900360894666401b80523fe2005c1af19ce32f41a18f25200a098a003c1af19ce000e1a1830506f2098a000c047000a0ac40008c951926002c117801b000e34cc00e80410e061c3c02f80610c56000c0e4828a8007000400280470016000c6d8822f000e34cc00e80410e023f0c7d08d85017a006c381870f00be09f43838749007a01d46f2816d032204cc0598e6b1fae15a47368fef1cdd04ce15481a080eb0aa405781a0800f05ac003401b845e36c40aa80071a6600740ab80411bca1c04057819f1f8604840d84007814a15aa001c00b000236c402380051cbe08bc182801b1c1e41946c2817719260ac40018d33003a0104380870320b63eec38781ff000e01d402f81410ede018203ac1571bca1cd47d54003845e0c1400d8e0f053a40247fd81551bca3f840c780030e8e3fc40ff401b8356089c7d381fe80170004023800519ba002c00d82a919ba02ac6d881331a6601d4167813f02cd06c67d08d8482cf0da4458413f82ae088c6f24075815601d41868d8480eb092c70781ab00e904ce6d88cdd005202ac3cd8cdd0e42383c0d58d8500eb0c247d0872b1f3e07fa005c00500023374023800b0037089409f400b8002397c0028cdd015636c4023800b003601d4707824b0e2501d618281ab03fe1d7479c8f251b0a02ac186401b800234cc72f8047000a0c140558db1010e39cc00d8e0f049601d46f28157078e41346c24075805a092c7fc82610c26247a005ccdd1cbe02ac6d88133001601d4707413399ba04cc09fcf151c1d04ce739808719ba0c1400dc177035607fc3ae8f9f1e72400c7928439086e36147378e690986048c101400b80520c140d581ff0eba3ce4792879b1b09000602380050002006c00540bb885a3562024c77f05e9006e117801b0e0206bc7fa8263067e3eec7ca82ff05520e1200dc22f0091002e000800b000a011c00d8db9045e346400e80410e023eec820401b9b72006c11781711b4a02ec38082271b52059480440bb835e3eec7fa8f9506de098a00dcdb90176369411780a5035e0c147ca87590eba3e7c3bd87490e12097c0c7804104fa055400d8070817736e40d7822f060a04ca03fc6ab0a9a1ba2005c001008e001400580a5015e02cc22b807f1a8637b4751801d02ae08bc4218fd7008236347528701017a049481287a508563a9a03fc1af0686098c117903080170004023822f008e00040d7800b2062098c1a18d43003a01043808fbb1fb63aac2e48ea880170014023800100fe002c816407f835e0d0c8188262801709f414e833d1c41000602380050002002c6608167017601fc05581af1b9204fc7ed85c91b95059e1128f151b5104fe15487590ec21dec3d1826304be0cfc13e838905a61b5c31e863b1b9502ee055828480170aa400580ab015e02cc6638cf700a205b409f842d19fd002e0058051001602ec1bd8cc68177002c05d8cbd024203de0b3819e8177210c028c23119f9002e07b800b00a202ec0d8871f03660dec6ed41b38496413205dc2a9035e05540ab802b017a41340918221049603846ed82f300460a0c38b874d03a101460058051036202ec11081b3055206bc044842506710af62c885ba81773c544218d7a80a3055c6b8802b0e15002e154800b024e3cac0d38155028606c4028822106d20b3a028cf4705520224212854f027e05e4714400b817606c4028800b1af502ee0aa80ba81ef03dc15e82fb01ee0af468f837b82da0a12186c02b0f350af615481af011210941868221057a05b419cd003204e40a412f430d85520224212828502da05e47008731088a38146fe8df90b9a3f6c3b087a30c72190470142fb844a3c5469242bd8e4208946ed428585520224212813e836705b40ba8d7081ef0aa407b81271e563d1c0d3844b1a4a050c1128089084a153c09f81791aa9050e1b18388827f06bc37790031fe2409c15e40f78176055402881651a25014615481af02ea02e4391833f070a0bfc3d980511f4502ee096819e80a3088439282cf0ef641a2000c047035e001402880ab014a02bc0598cc119ce331c657845719ee0d0c0ab87270e46098c09f819100021dec386902108920182028c047000a01446dc8cc1017636940b881b31a3203dc6b48285060a063c0a18746850b06bc0aa802b017a41340918221049603846d482f3060a008c14181d106721e2c3a940f7861a06cc68c80bb1b4a05c401582851b523d1c0988dc501ee3e543ae8f390e921e2c07a819509ba0cea142c1af0506097c3b38ff1209e3e520d9c0bb1b4a05c40d783052056050e7f881b2817702ec0aa81651a32050c0d88d691b52049c7a341b39f2a03de1188dc8817706bc07b8d19028635a40938f471b520a0c05d4143835e0c34111822104963e546d4875905061dec12f40f7835e40247fb8da904fa02ee112878704bd014602381af000a014417d845706f603dc63b8c7919ce331c1a187290e2a1c9c13180bb050a06443b4877b1f7e408441981b3028503de0d880f71e2a388207bc1b11f6e1c140918f4701ee376a1bdc1af02aa055c6638ded00560d0c13187671f8e1d447928d71017a048c8268f4701c208846ed82f300460a0c0e842fb835e1c6417d8ce7068605dc7db8263197a1d9c3b4877b1f563fc43cf902105fe08141bd863719fd0bee0d882fb1c42)) (q (ReplayFast.packedGroup 6 0x1023cdc5290dd11e662238793903e1bf4324478b8ffe1e4a3c3c80f103d1dfe40f87ed0b611dbe2c786808ed33f8c36f476589e61d4a3afc6d108a11d7609e901d06911d6e37f84948eb31bf440f47578596124a3a9c54d0afd1d3634186c1104a1fa43f286670b651d0e35284f50d891ce615581bd04311cd607e847d0942133426784451e0d1cce365861f0c6a1f94422872288a3187c12d84508387070c0e286808e5302e47e2472789720ff2391c6950dbd1c8605780888e3f06dc1394719802a1b8476f80e28e2f1c5c672822f1c751c5e11f8229047a336238ac5f117991c4e31086088e1b17ac2f38bc48e17210441147078b1616d205dc0bb1aba10cc6a840bb884e02ea382c7e310711c0615680888df7031c0a946ef8076006212ec1ad05060972370c5990db31ac434043dd888a0f72225c44108950d6e0b78fc901e90b561ad82ad07090b4616a808305a1190e27e86c88c1316242d9456b88e6135c24a45698ba21fc43f3452d88e6135c37084950f7a211a286c6a70d8512e6242852281d702fc0a640e581d6003407244b18c5e1b7a254c6d50f2e0d2a22bc47f0941112e1ce83d88893128433b86c4886b16c41e1c7eb0ff90ee61dc8011078510ae40f86fd0c9910961cb83ba87bf19d42de43cf8d4a1b121e6c7bb0fd216c43368492878f187c41987f90c110e7e35984d286f70b7c18643798d660c721bac81f0ffe182a1b7c67b0b7a16ec01d839907750cf60ed801886730fbc2934315876216fa188c45f0b090c3635980fd06390bee24a82cb8f7e20e215fc5910c1d0a761f78520850b1cfc41c42638fbe15b2125c6b301fa13bc26642278b2a0062111c74102b9080e3e787bd092906ce156838883630e9c2d841a78b2a164c00c41a188fe14820cdc6770a41064e16182ca831b066c044417d8f1a1ce20b5c5910b7905a641982db0f1a0d320b0d0070d8104ce16d834c8203209c3fe40f7887e119404440d588ea145a04cc0a3011101f600681ee80f700d4039406187f20ff41cb842280a301840ba805080c301846b3817d1b7901860bd817702fe35b202fc0b10e6501460bc81771b25010e2cb860e804300841e6904b0085011e2a884850a410116062814c807f1aac373401b837200dc06a82f100171a040dc80190b2607da004c4850a8a1482002c0bf02c20532001c14d02a203242904001800a00040018e33008e337400481191bc900260238cdd021608bc08f81131cda361405e8103204a128c25c8e6f1cd210d40048d33003a023402287010f4e1d5c1e74009815e3f62001c00102160014099805f011601f4001803f012a026404680091b4a37f4089800b1ae237b405e82a90112381421e8101020637e417f84a30b9a0afc7ca40098036042c004811f1fd2354a00dc10b1fb23542001c05f011600040858061000633046d2808f03263462001c06100be01f403d8133035e00040858005000603dc63b8c79198e006c0c682a9023a043c0288cf9197a02f439881010206415467f8cfb05fe0c4418a84a3096233cc7ca86810b9a1d643ae87610b0e1ea43bd87d90f46098c2a085430c720d1428686d90c4a3bba07bc05f011605a2001c06100be000408580050006331c04e8cf680c3017c04580f680bf000402f806102d604646d2416b80c2017c099816b0001063e2cf875a82d708bc08c8fea80bf04cc000810b00c2017c6608cc702da04740878cf9197a02f48128101020633ec17f84b919e610d48018f9f1fe633fa0b4c001021620d20b3c2a905a503de000810b01ed006e0d7801a828315342be413f815e067a099c00100be335403081191bbd01d61d0839f0d010186000810b000a02bc07b405f800a0004023c10b0005001e1b380e2800702ac41a4001800a0004001800719ba02540468de5001234ca003c0030002001479d8de5011e04cc6994003800200140038095011a000c6d280091a31000e0008007011a026404a807d00f6022c02380050006347c6a8805f1a860aa41178f23017a3eac090810305fe067c0d384a31f2a050c2b185790eba1b5c6aa87d90a85017e0d7834304c61d9c7e38ff11e4a344c7d582ff045e3e52005c22f00bd000e0008007013202540458047000a00c41178003055200246fe90551c0a04fc6fc40038002001c04a8047035e002c0018dec801706bc7fd827d04be1d9c7e38ff11f2a0bfc7d5905f0df5001e0008005000e33040998d19011e3cec6d240078002011c002800702820184028814100c2022c657808f198e0aa40d78843197a3eac09082ff033e3e540a18ff10dae002a030c0610442088c03a40618056022c0b3879b00c1059e045812d01ed059623e84a0828304cc02880310552022c4218cbd0952331c04e8cf720aa33fc679813f8b9a3f443d44133853e1d0a03ac075011e08c46ab40758462380a030cf23011e3262005c07d01161d9c400825f04fa0b4c31e83de800f0004023800700ea01840058caf011e331a03ac047035e000400d80310116002c82788430f363632005c1af01160d0c13187670ed23fc43cf9041044241343214007800a011c0d78001000e002c00dc76519cd002e09682231e8e08840058d431c423aa404980230506020475185af1dfe3a5a005c223044206bc1a182630ece3fc41ba8168800f0594296800b0036001a030cd43011e) (ReplayFast.packedGroup 6 0x275c3158beea04f187c30e89a8a04b10ec327502380ba20e43d88410a0430eec2df5013965e3e5c4fc500d91b639ce73988bca017179c6925009866624c2802c61d0c36287a801c1c90b813ff631a8a029ff31efc24c4ff58d222d02510ca1f14423fce31a8d389fdf0e942d04feb888e15f27f4c32d12253f9e1cf8ce101fa14227f0c13709713f7619989289fb310ec32a4fd7891a052c2914fd188760fda3c0c7810f061efc36a8669092d3f3e26c8b9e85970b2c24c4fcd87520e3a7e4c6af0bb13f0e17386e09f830e7422083f69f7f1b342c5861b0b673ccc2d94d398d9a162c30d8d389f7b105421d84a1090211fc1fe4fbb8d561a027dcc43b08d9040638981011e993ede34b853710753ed61fe843b084538ee71d88d48adf13a4446446f8ade11bc3604fb38be22f527d8c011072e3eb625084fb017e03827d4c0050afd3d8e7b1834c9f4f118c21142638f9a098a7d1c33312793e8619a88729f2f0ca452f4f95866a2202531c32914c53e3619a887e9f17121c00c4f89841e17727bdc3a507f93d861bf8f6089931a942644f618d5a1bb27adc2250ba119b624b865d8f7e1fba32dc66d0cb6197430587d10a2d19b641983751ebe19b27a7c3a5072e16ea5dfc4e3177d3d362f58d249e8f138c5dd4f3d8cf619d426448118c6217ac40840c5818a053a79bcedb1ec215aa792c5f10c950ae615c83fc9e4716242f286210efd3c7e0f185c09e230b2c24b4f079de23a9a776c7fb10161922613c6950c621b7260fcc1f184d3b9635185d8983f18c460f4ed98c5e18d45e64eab8c5e18d46104c098a5e14c46044e0f89ca383a524c62f0c6a2922754c4dd17093a9e23a88209d473ca43404e9f89121a0274bc6a10dc939ee73d8b4e9d1b117c0304e8b861604d2744c62d1849370e6e18bd29d0b0f5c2f14e83888e195273dcb3b0a5a2da2739c329118539c61da8e6f83d616fa517c6830d0e28ba735c57d0b0213f40cf4e69876a108a732c5cb1b190dd636683749cbf1b2c3f2882519fd395e32f87e49c97138c5e34e4792660ccc5ad4e3f866624da71ec8250d8138ee0c4887a9c6f1a146ac4e338652299a714c4d715fd38860de82ab04f5385e05f80e89c2b138c26b8ba29c1f135c4444d598d9a186c2c5837482d31b440b442238d0e088a521c32914d529066ac8a410c32290a6acc6210c36292a2b4c5e50ad1210634a8d58901f2104407473589de1cd241ac0ad1069379630d8de480c7008c03147158bce1c5266cc2a90e411ece23987b28e0f186c38347138c323362226c5e50e2500a6014844c9c170aac776466d8cda145a702c6cb103d05260a48da89c070b9c18d4e018bd207343148608843b0a9c10e472f81461cba6fec67f063d08161228f8880ef029c03b41af835e08126fcc6ab090a154c2644ded8aa612e26f4c03701d12b962f885eb15c937961d487069bbf377c6f286230c422fba6f2cddf18c6189c5fe4ddf8c32187430d8bf09bb726ec3128c269b971a6c348869718d9371e6e1903b17a1370e318862f179536f6358858f0bb136e66dc85eb0bee25126dcc94b0bda2f3a6dac9f5066a21ba6d8c6b309860c7a386c5e50be22f3a28ecbc70e1a2f0225dc4bb1ef507fe064851c835706ac0ff4dad805602f409180e29b5311fc2914da5812610b438d4d998d0220f46c9c59b003136363468ee50db936260de8f4e9b0b046404a80409aff16741f6860e862f17742ec83170d5e04222b4c5890e2618c42b44d7b813e191c7884d71806a01c23a8c4db09be138460a47118c4e16c20e9c7110ea2074a6b6c475092535a624786809acf13e40cf4063850e018a6aec58f0b751bce2a087dd0e59115637984549ab318c42e74cf78cea134a39ac6b30e6932c6011871a880b33dc2028cb09aaf162c30d85b29aab163c2de4d518cf619d42674d4d8b1e16fa2f0c5890b6117762f086750bb9351e00e8fc09a871a3436e4d3b87de183a394c1750e5132e635286c2871f11cc2494021871e00823edc11719711ea635086c283e707d41b281f28f473ea407a4057805e015a3b6c39707e91d8635686e68a3b14740a9463986c601c215cc487056f0e9434042b380720ef212fc3e7008d08062e68601035e097c7cb82010f521d8415b87a30c71097e159825f0eda1dec3d19021057218e2159c2b505661f6c31c4d39903e1ffc30247d18ffe1f42699c061083d1f2e22f83bc82b7144c3e5815a9a5b1aa43724d258d1e1b02691c47d1a3f1acc3404d198b1616c268ac0fd0d66344624285210896134a67fc68d0d8133ee1f7842099e71ec43f744258b7a16ec01d842499cf1644672c2670c21104e315805d103e1ebc2094ce18d66132221ac6210c5e162c21a860499bb006406880cf033d20862978510900b20844024cd98c5a16343024ccd806a01e2663c08d003a1c6a660c4fb0d8932f635486e699331a1c16e83710ebd1e9630e87a4992b16243428eee9927324c68a84011a21324e20184051b3132366c983091c7d1c16382856e99170b2c2b54c7989e20f3a63bc6ab0999206e40d891f8f7e124a423c7bf10351f6e3ed90029087351c1418e228447088c36a4841850609fc69c480f9a460a0470a47b78b1616ca3dac47509291ece34f80ef09b612bc7ad84948f4f1b4416547a58b16096c1f1860a8f431e0c3e0479f803a)))) (q (q (q (ReplayFast.packedGroup 6 0x272602489b88e5f004439749b9a04a0fe24d5cf4f204a0ff24bdc4730ded25e67fc87ee92eb14c436e404992d601221a8c3510dd125ae37586e50cee0d4429148cb859a195a113c61b0c3e25aa094c5c10b7a0ed411340af8ff2287c594405b936e3fcc4dc404995fa0d8c464804900b6117c2c0857d02aa0f9c057897506c239ac2828129030213544fa897b11962d9c0448333148625e449b497b93260224194833312e2242c4bcc37d041609824bac4f3033d02be05786568edf1ac418f405b86c2016c34383e10ede2c3c365897513122d3c5a8861f1072207c3df87ff143e2d3478b8d5d09aa0e9c24c497580b61dbc4fa8b0f12e62c344ba84d5079e38a24bac3e119721b2c286897505b21a644bc8e7b167611cc298856b0f721f0c18384ae92f31b2c343861f0daa20e440f87830f7e1ffc17a856b143e07246aa8b3892eb1a1c5358a610c3e322a4b9c36112fd232e34386cd0c3e1b5441c87410f7e05644d584948edf0d8402d89f50ede25fc58184e3119625a630f8b0891971b2c34386d510721e0c3df8495093219c41d3900305e91dbe35b868716d226545a986cd0c3e20e419487bf14e215ac1738b4111961dba19ec1e906791dbe2428ce10d661dbc22548cb8a1213fc2428d150d661dba3abc6870ead016e02d836311911ebe052865280b7016c5844781890a104635980fd0999016e366836113ea1a1c1f0805b08221e0430d881d103e3d5c3de87ff0f5e073c17a867105b2125426a86c915011ebe30d89a3132a287c7b2898c8f031b3434383e11316187c40f87ff16b62d7450f8f6516a91dc622f858088231b3434384110c3620747ab87bd0ee2073c17a8671092a13543648b0c8ee314344c944118a1a2d6a02dc6cd06c227d4343805b1c66186c40e8f570f7a0ca44bc897280b70d844fa86cd0d0e103c17383e106c201244fa86cd0d0e016c4c5845f0b0215f430f818109aa207436a87bd0e8212640af83a700b2108a207c61b103a3d5c3de897912fd016e366868716ba262c5a5861f103a207c19983350f7a1ffc499887b0ad6287c59b805b16a90cfe22f857c84bb117c3274223859a0b1404441159ffa282a02dc0fd041e1acc18f40498092300402d81151ec2297c19487a9165d045660089f900b70d841b1805b11b20f841b18e8311aa0974465405b80920d8402d811504450a3e2088cf30b69088e81483e116321e044c7411586c2012402d8f6107c204547418b0504ba1b943508b1c822b3a0c36686870daa20e43c187bf065225d44bc8e3280b7285c19f83e100b63a0c08a825d1d2e291208ace97144d016e74189f700b62802024c363009223340248b2b180201241b083e1022a0a3c34487af0d120f8474186cd103e1ffc50f840f10721ec436a8771164e073c4b4805d044525a67e08be1200a2f92207cfc1137e40144dc428f9d061b344b48a1d1456017434288390f623db420741159d06283c4c186cd0d0620e43d886d50ee22c4402e840f088e2c9c0e78115051d1ebe3668e8310721ec436a877117ce270460e805d039e088e2078a87051d0456158865280930d8c02488d906c20d8c0248fc1022a3d3c1fb843b04461b3434383e1116e187c40f87ff11ba287c46b411586c201241f083630f5e1b34465811511a91ebe1b188b6822b0ea430e8687107220746ac87b10fd610441418de4809330041b08115142e3f041f0897b20521a1c7e083e1139201243c0c05d17861a1c0e783a90f02104417a87af0cd6207a024d02917de2ffc02482e70d4e40941fb82b787460ada4e4d0290d0e26b44eb89e513c60ea436588390f7e126424b84d508e211cc26489c892f740a4343897b163201745b486cb10721ec420883a916ad25ee8148687135a275c4f283a90d9620e419487bf12f6126424b84d509b211c467089c8822b300408a49d5903e1ffc50f42239aaa17743298dbd0409045608a8361044526ae23881370a45088e61d89ab0d9a3a0c4ea805d044604dc29183a31441275634386cd1d06207c3ff88390f7e1b543c18fc107c2275450f89dd039e0bd433882d90c9e125421d84d507ee1b241d28bfb15121ac42ec49dd97e63d945f649d58d9a3a0c36a8783180e2fd42868a8a93571a1c3668e83103e1ffc1f089ab04ba27744ed8a1f1eca275212ec68704b926ae3668e83103e1ffc7e083e1136626c450f89ab200b3b9432783a51fa125d6741868712e930ee74183e1200a1a1c36686d50f0620e43df89790f621d041f08b1500ba088c207815f026e111c0c0852309721604238849509b2138c61d49798d0e073c7df82f50ce21afc24a497592f209744ba50058d0e3a0c4c0825d13153a0e30d902684bb0ea412e4115822a30067a78a21a04a0fda50fc58d0c6a1812146c61f0c3a259a12ec6cd10721ec41464115822a0f8450990050d9a1a1c41c87b104ba0ea4146cf6d081909765148a271eca288202dc68700b6356208ac36107c20a34802833f1402287c02dc3a90b161b343438839103a1ec43f584111bca1c4402e805b035a09742fa8114943f0f847e086871452288432785dd0ca210ec0599044851b401436686871ab21b5441c8a1f12d61dc43d8805d051a103c543c2b11d0501264d68c01150e073c36582d900912a2e4d98a8b039e40b616c82f4a0571ac47015029a05218a431389aca053) (ReplayFast.packedGroup 6 0x3aa45c9475197da38545a6889b0ea2303a5f6cb89177a13645cc4be78d061f92131cf790a56098a5f2c4431d2d28f62c6862d0c0d28de3498160946728cc51e852b146d28ce298852f1465288e3158a22969b13a45a2c4dd11112a2623e8fba94c3222c2708b9894570bb41778018919f233c5158a6e948b0db43744a2d8d9e1b345a24a2b864e220a510cfb50841285e152827493cb20cc7af8ee693c30e5c1fb49d785da165434049b989f61b221aac3550c3a187c30c89ae8cd719ac30f861913cd26b64d6861d0c3e26c24d6c9e30c562ffa4d5c6b112d7083c46bc58f0bb5234e4e8862b17d522ee2988b3290831ac47ff48218c6217ac324473d8a6213746c646a38d961b3c62e466f8d9e2a22335cc6f0c4a278a2b9c01905da36621f3c5311eed0ece2c4844d0fce1fb477187f11056309c42084a71e990d561aa8bfd0c5627821aac6230c4a26b21a8cbd30be22f0a159c2b30c4a18844eb42b398c618a44f041498e7a1d047ab86d50cd60bd208ac43b1e9e0fda005c00b1611016e108837d04c1002e024800b00b613dc2be843b1f7a2a1c1fb847f072e128202dc05b0092002c1b1902507fa005400883a3072e038427d84a080b7002c024847f0a46016c350835080b701240a4800b08fe148c7d88a2100920524005847f0a460d8402d82b3009211fc291800b06aa0f9c7eb8149022a3c5c35184ed0ed619bc2b983b31b3113267998d18822b0124005847f09920524291805b07c2280434281151a7115ce7d680311f4e0222264c04900160f9c2648f1709da1dac2ee864f0ca2118c82244c98092002c0a4847f0a46112c264882107c21a2423f86cd103e1ffc3f287df1f5a128401880db09aa108c2238b030ada15cc50f8531167115ce34487e50fbe15cc46e81891109132627684c88cdf17742dac2a70ca1016e23f83b10b8200dc7d6400b8092002c2da805a860719bc17a405b801626e402d8a09001622ec1b1830291a31ac4383c59b0d010c0e024805b00160c0c1b087070902285c1fe47078d121b3430d88331ebe1f943ef870710431054327470787c212845a38b511db6279426a844708760ff400a801101c213bc2b6852f18a10e9601880a500e10c0e02d800b13562d6a02dc9f5001601241d2882107f21c1c02d8f610dca1aac3458d2d0606035c467c329066a218a181c6830d9a0f8446988d111ae230c467858d0605016e1b1805a9043002c45d870792d6002c1d283630e0d1f1e77586c08e0f0d8430d80490b6a1a0c36683e1103a20cc7af88d311ba234445b8821039e19c438345b586c616d21d2c00b074a26e2397c4d502c31a0c0b045b586c21cba1d2c04912d6002c1b086830d9a186c40e87eb0b1605541d289e5074e1f1c2da49e588461ebe01887af00e10e9630d843b1f7a0ff400a83a3074925ae005836112d63d844d58e3292d73d141f089ab16ba0acc34186cd103e1ffc50f8b55066638cc7c489328e5f2a1c2c0805b0e5d1c1e7ab82f4844f11fc113400b8e0e30040058a090092002c383836107c20ec43448d5d13262d8430f896b0d9a27545b749dd8b2a076c2de400b8e0e01244ee89e506c227d41d88d5d08fe3f5c194800b12d62c3a005c6cd0d0620cc3fc83e1143e29a419985bb0b820b9c49a867503d2002a4f2c61f12e5277660087078e0e2c324e4c33510f5241635786808e0f0d8402489f505662c143418fd708fe1b3440e87eb074a12841d387070f8f073c4bf43a58d061b3440e88271eae1354805897f039e27942fa8927160e0bd41948db505ae296c09880db0d62083c00582528567186c4ee422789420e5c15940af865e27a202dc085087616046b3857c8093089c595804913560e941b089c9120a089c0248f65204a1f1c34486cd07c22e5402d861f015e20ca1d2c90500923d1481283fd074a3b9411389c9009240945158a2d0f8e1a141f08ff3146126d623d89b4920b089c53089051ec23e5c5974905809226ac482822714c201241f08b4d0c362c8c5988b2f164a14bc5228be516511f863f08cfe97cb089c0248f4506520ccc52f8f8912552f86173835c969b089c593430388f613741814a61844e27e2522ca1f1f322a2a50ec7ed1c01247e31487e4920f3464480c91f0fdd23f623a88f988e630e2113c049044e272445dca170f8f0ff41cb86eb070202242318655014a108a181c52b1db61f3c3e38803060612ba113c049169a01244d58049044e28741f08361120e0d8c365868711fa23e445d89011d4e18a4778490786c6241a482c049169923ee7b6856c8b4f169c77748f78c52263a45cc62707521d5a113c227143a01241b089ab11722a1c53048b99e8a0f841b188b90c9e10ec1fe83a511ba3b943438d390c6a235a45cc6cd0d0e23ec48288f7148a22e2113c049044e2d36543836114c12a1e21d8a868e5f0ff43978060844f01244d58226951718d434a86dc951311d43ab48c187520f32207c20f2055089e1b086cd143a1a1c02483e1161e089c460840f132629145a8440f881e1b343438b4b148a262a460cb47081e2d0a113c9fd044e1b34544836311812a263438f06950f117c1fc4a61a04a29841fc4a6b87523c42530c581204a0ff43978e8c948b187c7834a1d939201240aa8a1707fa005400880e8942f116c32749e5839e3efa207c6cd0d0e103a4eec61f1315)) (q (ReplayFast.packedGroup 6 0x42ce4fa90b18652296a857d0af066a0a344fc866f13f942be439887710b241dc33750ada11600e462e497795fa2bfc4bb90ab960e18d458450a9876e3172818c5c10b76091481850a784c209142de90a58cfa19d418e50a3840e071a850c05304a5427e1058388a13314a42bf418d858a426484d818ca13b0b1484b509b88ba193a84cc58520a215fa84bc1990b0a03dc2bf508f811211742a38580a03335542c7820f211e07a480c509587120de2849c047011142461ca8ecea11f1ac42ef41dd8b2a07742de50318cfa19d4818497788e625da0a3c1470031222e445864ea11b308c31a8c2898b7165462d4dcb85ce3c1a6ccc6b31b3130ee6e58c3aa1170d9c82d5089892a11d45804fdd9fba27da843c1ef036a3c1a81ed03d13e942162988afea1070b7c3705081a0e6195283fc5ef160d41f657e84d915fd41ee2a284b8878f1b2c5b38a0916c22aac58e8b4704b61a2431a83e3078d3f668358fd895ef1b443668af695c31b3c3688ae0a0ef18ac30f8b18a09f382c83b4e1184b21842486d04f1219349e6938e591a7a0a0c70c4d279a4e09fc1438d349a4f349c1408e10a0f33b3c68f443f887e157a83bc5dd1ff21daa83ac2a504ed347e2428d1ea0d7021c8355073854a1842838c2a504e541be52d832f10dd41b615482cea0d7021416750698b22109415f407d802601f2831c3970031408655b84e31561316e0078017204111463658a2f134630242288a3b15be418c62d46658b221842228c9ad134614bc560883b0cca1a542288c68a0cf0e8c1fa506582060c7a831c2db08a138ce82f82e51c6528be3448a2e9893372c6244bfd81fa3c1c1bc8913855e0862198c33117fa218419b891297df2fbc2935061888a0f6282fc2df1a3d3eb61f5841c828f12340a38fad20bb288c2934fad8a46051c00c48f99f5a23e4609505b93ea40f4586505794ea29e42718a80a09f17bc4ce504d8d623b3c3404b4d97a217bc4a64a61969a2982825c9fb066624b25facbf513f1412604183889d3f1a1c16542e58d663a7a171c2e305ca0062767c2e920913ac67698eb10db63b3a824c2eb0031222e21f8468910f222c44384e91711222e27384e31115410e45d8b0298132aac1b88a6e96a706cc18d489f9812227a272c4e517252d065a98b410a562d22804d00913fd400e80290029f47282c7d18b6ea0831acc24482eb0d0103460688018a07b0ccc4934bbf97ba2efc5ca503b81fa1044268848707b140e607e82609d1b19fc18d4e0f910a2dbc19a8a0a82d31a240b44c11961a302e57e84e3160522960cc8582913f302c29b8c10913b22744528537113d22a67078e8c914722a429588a281cf00e41dd80e705be20f2198ca0912760cc4441503794de24ec1958882a06b2a741b88a5e99a32b2429b8aca8e2f1c5c121823f04623342819c0c101861a02818c389063540ae6dc8949179a17bc5ec502986e232325fec33517f940268048b50a04f1234291502593fa14dc4fd4c4b8c46058261dc68f18952ffe48b8bff1411245e48b8c3aa00b401426c900509ce21d2802cb2109c221ca801cb93167e136c44143e5883e01841f28f2c9f9f3f3c5c74fff970e13645cb4ffd88ea36327fcc6af0bb53fce67f8ff50d812fee2f88b0a815f1adc0578bfa98931a5462443db872a0f6a7f4c58b0c091e7612a879d049d30de23a8473186d0e2e154838a9f7f1a440b04b3388ea11cc599475389e606643a94d8d9b1a20ca4bbc69712ee1b727dec0850ac13ed642286de9f630ea45ba438187021b9a4dac47513693eb623a847b181d3b9e2f2862d1cd11166230845901111f463e88ee693cb1b344f24fa78d5e1a046c9c5991b253cfe468801892ef3cfc257485d8ce2144a229c85d065e25da04ec09d08a53e6604f8f909f2f233c5044f8f8a521b923dbc61b0f6d3e260ec81e500313df6505832914e125ee4bd87e685b30b6434c88029e0f1acc7ba4a6394c627f2775cd2d0ca21cc43274e698c521a143f288331f7e202c3fc864b04fe3c1a679c7cd0f36144a322c09f0c8a3e3a131c52b04c639a467947b78d823bac3db4f6d87522dfa3b9c7730fcd3d4e38e87d90a813c463e6851285670acc30c861f0c36276244ec52f0a62227245dc52f11753c1e2c5860689931b342644ef18b1a1a7431681fd0ba13b9619588609db71f44302448f802e123a6acc4970cba3462679cd5919e53aa62398afe9d073a0c8144ea78d0a3efa483c3a9120d3a365c284df110d39ee5cc84db111539ae042855e9cd30e9c7be4e33890e3bda70ac32d12e1204e409856c9bcb0f847be48fb8fbe23ea1fcc44307f1376e15a864a9b33121c3404d8d9ebe144a6b3c6c30d921a942804d598f9e1ef46b648fb8a6223ea68ac531184d204e3f1881297c711ec2958f528e270f8c3894a2388860fda50bc1b7142d26ee2948d2c92db25b4315861d137525b65f1861f13490a361468a2312d933ce23a851299c311d47734c8b801e005c1dd4c638cc61d5a36cc58f0db11a8e36686a291a7234c30e861f134d31760f485c089cb139444a4c519bb6186430f89bc98773fa44f44c1d8c4a0582546c6930d1e2a32036c06d1cd113962728bbc980f3eac7854c019b6a2c325ffca6f064a24ea48bc3330652245a5fec33310a12fee467886097eb0ccc4954bef8886157a5f6cbed1c2a) (ReplayFast.packedGroup 6 0x2cc45568b49189223726bcc2dd0ebd34ae533837115451f6e3ed8cc9022635ca3edc11f0fb5343e6048b6e9a17302481a84e314ca0dc455045d38b12174a65accb5050609fc6874cb59a160a046bc4cab9d9e0de256ec6cf0da22b7237acf390de932a62a786e487f71c943bd901a8093288c1fd80491fd1323601880e8860b00e40744233872e0efa116c305191908ae1158233195608b4654423384660904695422b9a7e08ac65a420388ea080c28840c7818e0532880d0730ca143fe3138996a1fb0c9c43749e58c3a2792482c47d120943ee23984d909293b6e1f1861d1db6144269cc6851a710956107825499b707241514ccf999e180466d50f988fa13ac267419182ae064287bc49f077d43d63c68e648bb31aa42cb85d8a1e71b3430e87e48e0f1aa438350f1802a122c877c14d0a4d1f1e3e38d18886b108c20f83a707c210d2737c3b71cdd43b626a8f18a1d7154c1e4476b8bc61dac30750e98e2a2d62873c3a91a313c963108f249f4b3e942d8407b883601ea872c21f0499438e310877f8b121dfa264c61b099143862ab86e49147119445150df971617c45c848ab858a082c12a48a3833a161244ec89d114622aa3b4c6990d960dc43b44ebb8c9e3aec32850dd843a19426abc1cd1aad436e1bf840ea1b311fc86bc0eb0a4d0f361e68e3ca01f003c80750d5806201e2817c1e30b79409e1d884a0831b063400c4d758886010a65bc17502da05e46ba471d812e1c7211bccb7046e40ba764c47d1d7b1acc07e84ce9d773a5c3988f66849711f4125477388ea162c1d4871107c61dca746c4eb00721282727c37105ba0d1a722c5970c2134c605f902698c3117c20e4aa58cee3a324b0cb63154a0dc4534465b8d9a196a4aec57d016215fa4adc6870fc9172e2f884c88b9317247268ebb0b9a3b222e4c5c91c8a171c72745c98b96172475e41d383a631844b0895d0bd6256a4b0c5e70be22582630c5ef0bea17dc63041d39b722f62031c023050e074c031422b845634c265bc01f196d434e3a48778a1a3043c08c811d197d02e605c80f2a19f40cc07050cd85020aea865c1c31ea14326020902fa05e0aea08dc11b198604346b54cb7846e010208dc11b022232da444c6250c42266a255c4ab1111278621d89e0a18f0b741a450c5802e0054178883c855706f415582169e8300ac7a050c3887210b42b645d38bce174a2d5c5fd0b5543062a48522a17f02f40824a5d94ba0ca44fb50bd81fa04d285dc5df1d9e3c1a85cc03b03ed42de10981eea16b079c84650af85c21a02856c1e71aa9177e2cc83d30bbd1d36342874d0cc2197c2d950a783ce277478685bd073600e40668018a1431a3c31a86dca13b110c1fa50978cfe19e426650938b2e176a1d9c5eb07650fa6211846d07d21082847cde5020142361ef86c2a11718bc36686830f0e1a34317858d0d9a1a0c11485d10fca1fca844c78d06913bb67768604a08700ec83146418fbe21142b686410db91bd61c880270de9105e155808884ef10bc1c983ca838b09dc13981c50c1d01ce053843b082e01cc00883f48f370db43cd45ab8b560202402c62310093fa60a685229ef304f47bc4e6585b60d226c0c5cd1cc90c1618383051b013cce79987108eb71d6c36045698d2a15a2770c61b1fd1346630d8d1880c702440314ae18d962b8257bc6cb15ed1a9e3538ee08e33005c38c41ab860a06aa818c685123d409601c8f4901c540662ee85db0b320f5a7f3c365015d3e5e34884e10d813bae7758cbc9efb00e41dd4f698d423b82788c04f01113346412813d1e21312e2f58c4a989311d424a8f691edd1c2e3858cfe935b14bc403401b86ce006a4bbc44b1e021072469c38906390b961728083058a222e02982568d6b03fc267906109990b9610f90a1059a093a0c6cecf05c9006e00d8c0081a31acc057401ba11606342dd859313ba034400d46a39efa2f72228c0f9063d0f1e07e84110cfe0de20c6d08b00360eb44ee80d181a2032c00c4163858a1942068c3b518b9006e1b4908b13ba006c854814301a1051e7678d228287164c1d785ba8037422c00d8d5d203203b68598b0c8037422c076801b09aa0634328401ba11603b400d90ad028619441b1836f13ba0b140a3903102c63d24165d0630a4d051e16682c5211d050e328908b215a233c076836320d2006c1628245028e050c35a908b01da0d8c834801b215a233c16282452062051c0a183a7145e427409290a706da26b43518bdd0fca0b2c6248845211a1b7a0a1c1432072383c1e38992828f42b484580ed06c6006c1629031119e0e9c122906908a2051c35ac5050319051e84580ed06c641a400d90ad119e0b141229031074e114484e8125214e0db40a34451828640e485741478d4628bc587814710623cc44b688450f7642220a3d025028e234c83b85371309051e41982cb0f1a3344595898304b639fa00dc651211603b40578363215a233c1b782c50196425c27986b5003503b63288b0f2116051c162906906c60e2485380ed06de0b348188f4913ba42b483183bb072a11445f6888b0a4214a44bb488b858a2fb41c490a701da410c4bb445191163f9a0a3d08b215a0b14166906906c627742288f970b76164c0a34f979e920eec83182f1107a424c35a48cf8b8216f42c983ba815f3e5c46780ae88a32c3c85984511779))) (q (q (ReplayFast.packedGroup 6 0x75c2508f7504cb106416382a3037a0994788824c8097097c1b4836107d60d946988ee506620d841b2836907d6097c6988ee5009639bc8a78f75089602f41078fe680970d841b2836907d6097c69886b3090a12dc7f3820b041e34442a98cf7058e0224767804b006e095a7f3c3eb1dca1acc18f82eb01c200dc01582529a631acc24288d105d206fc1ec831f096e39ba25ac36106d20d9402484b51a6139be24286b31d92133c05e914e9a633cbc7f484ef21e1297652e8b1c896b12d41d78d3103ba3b92698c4b507620d9479780491fd112d61b4836508ae13bc7378675096a34c2737c36106d23cbc242845709de12dc737858f1a22154c7f34e6f86d20d9473790ce9fcf0d8433e858f1fce33de18f915906390b1e16082c701110126242836906c20ffc8aa804903ba050c772915b08ae0af42dd84b71eea3f045118cf6a2b7455402483ff02860d841b283691e5e3dd424f84cb14461644817833091b323645a751598712082c8864d319cde34c407044cb890a12e402284ca809332e402491550c4618741ff906916c901268aa861d07fe0d940248f1f20d22a52024d15507fe12141b4836506c23d2464590ef20860e5c0b580488f4312643d0913ca2af12dc68851558c4e2c1225bc4b7008a12e2695cd2b16b943c61138f74a19b41ec2a28fa8a10718843b44ee5819e036c00c419182da0642460c627118125d61928ee48d2f1a5c4ba43eb87d643c22e9c091219910a634785d285b31b2c16c412b885204aa189c31321053d060918f409d9313bc76445df8d5e177a0d5c225035530ee35b8c3aa1c31aac8704e8d88fa3a3203dc0a700f5039e7a480e684c7135c131481b8d0e206a483c61b120d39a63668e688c8b10b4322428f8c4e0a3a72fc6831cbd3b9e3668ee685b31a2416c4201886e080261dc68d1875234617488d097672e5c5d98531174d298e5318b469ee700dc7b9515382de043c0ca4191811e06428a8c2a70e41453e07080e50072115a05cc175017137f633b8dfc8cbb16242f384d90cb945368418cbc91b321fc0c488d8879b0ea427183cca297179c5e54de598c6448a288c56d1bca1442625c68f189545261d38710a28f209c80551458bce18a40b0465d8cba0e3a88fc623223d450e10981c6818b03146c44d8d827a36328a0c68705f518e627c863893c3115c4f081a0a1ef189440e475d85ba1d7231cc24b08fa028e60384a0806b117c37286eb0caa1ab415483850ee2117c1b0800b18c2107c01a80a30c713d8627984d08cbb19742d84e3f874e35726a3c95d08d615f2165c67f05ce0ba40a682ca98eb073c304490998be04f44844a9596ce38fc5024a4b940e2926536832916d5291e6358a490c5e18c45218a469493292c524863506522a52525ca43149531ae63a8c6b0c6a31ba63ac62f0c6231a2639cc6d18ea18b463948f7811a351a385c61b11ed05ce0b981710e15155604485550a4a148400186770cf63d8437682d50c2d39ee3428687171509ee2cb859b04f5343631587e497130fbc86b848d01c600e40188cfa915322a473d8b88996b00e487b4287850e32d4686513f80fa37a2603c57d180e15fa883c1fb220d3bc62f68ef0a27b0b6c17a510d863a0c7c157910ca21f0f8c3e886049c670b7c71947818aa61e02843cf81006e3b3c84348178da20b7440b4f6d8aa6121414e45658aca309a798d1110cf60ce2738c5f117b9365e7b68b90822304340888cb29b0734a42d08f55001e038234dc2c90ca119ce2c4869b0ce50a5e738907880671644888910b19f606dc0198297221d33c63548ca890bb3cc43e6c8450f1e1f3442e834899df33c42018cee9aef324c6cb428780b232d46bb82871b0544ee437832b14b544e6007801301c544de041819ea26b004c00b8c8b02520efa899ca13141a0ea4507513180720a22897c035051144b636887e4a1070abc1c24f8b86e22c3a220c441089612fc26186810b2e442251ec25b1479356640e86670b611e2e1d48d588c0f030c7c545838a96160c21e84d0868f181c3c583469e7f0b7c8418f3ea2573b3c2778ec908fa44a62eb8f069eeb03ac8084285850a3dba0a7c0bf029d0f4e357820f1eea40e407e8dcb0cfe19f426684cf209211141e98089209a0aa402680370499273e3158627139d449e00b8d7f04f144961f78612895b171c256512389c60582890c59f2221447e2278648a23b0ea4388511b8cc6197c17d511985be0c3488bc35f0711445616f8f069a7f0b7c69bc58f1c6635523c3c6830f0d34a600a801101c10a06221808884ff0a0469f8d2904fe34da868c6770cfe0c72451cca9114602223edd0d10fb5444e23e9026a04718ac8114a3d8c3228f27e6c4d91f9909b61368614a2230fbc30a510f80e2020c0538f4b04e93ff620e84211cb7029c0384e1b8d9e384e3438ffc90c719f433a831a8e2b078c6aa470d90c622141b8886885030a0472d82831c350a0614382811c25147628e87150e1a2f623aac4dd09c62c82384c7550e1144360df8218a21716442df51098a460ff22ebc5d50bae1a026c4c3611b120d72184c6e50cea183a050c3090141441e158824e81eb17ac58340a1814203d2377c83d0ddd44160da82470431278620a89e0a2070d3c1b48f50a06b0b3432b80ad04ad2b763668adc89cb221c2724fe990e227dc19a8b1c91bb) (ReplayFast.packedGroup 6 0x25740cf857e80930da41b0804920f601142a28cb9090a0d940c284f3015e1acc132418586c201241b4806fa0f601142a28009090a13342be84d10d5e0e747804049809212441b08369030a1acc33a8cb9090a0d9405784ef09423dd406d839700de0d945ff902f077901260c286b30d5e1a2c33a8cb906c243ac024836504fa28bc35186cb17fe20cc3c6818b107614a425c81370396097c14bc9ef103227a212fc3291cca293a0e5c8330f1a097c7328f1a83170d9451783610d461b2c3f288251812342c4b0900b205e34aa0c2ccb906c243ac0248365030a062c5b78a2f21d6282c55686d116622efc40e8e9f22363d5c1d38161227a07242d785c116b9062e0c28cb921d60d94707836106ca0da465c829720221214291818521d613bc0e586a2830b121414b8523202232e41b0836900920d94165818b0309072e73784c3090a128401c83971d9e41e487580cf1b2633da0c5c6cb0a522d4446d8a090d121f943ef818b09aa13bc7bb88828317282434486cb0fca2114294848509420e5c01c818b1076201c34a8a6f16c239bc76784c30969062e1b683391811061624285230a5232e41b4804906ca09f46088f1b145e1b2c40e87bd1eae1f9442287df16a2236c5048b2f0e0a15b47bb818b05f644f488d8499030a11e423b883b0dba009c1b8877d21861bc43c481cb06750b2e3658485052e148c2a8852900920d94341868d16060b2c3f2881d0fbe3d5c3de84191cbe15b41cf8641088e193c5968a07093244f41d381c90b5e17045ac441999723044165cb03090a0a5c29185510a5240441b0836900920d9416589ef10620ca41b68a4f073e135427484a11cde21a41cb803909863b3c77281bf06450e7e34186cb06c21f943468e5f0c82457455442cb852e0d9416584d513ea1214250803920220e5c1b283690a4614a4024883106520db452d83399cde130c65542cb96061a3434186cb090a0a5c29185510a5201241b282cb0fca397c320915d140d0b2e5818485052e148c1b0836921d60cd419483330672213446188b109de03f425083d3019e036c1658cf686730ccc194868d0d061b2c2a8852919720124251827d10621f943828e5f06e61f7c422818b0c8215b46a18447085a193c1ad8a491272220407e82c709de3e446c5429786c20da407542659a22134c06384b484bf27b452689f303d7407440c406f99720d9480980af04ca2ffa025c0c71eb20532024c25f0d66121403781eb01fa133c1b0836900960e7c20c855100920a5c19c906922ba455214bc36106d2012c12f839f03d61acc242806f01fa133c20c9011096619f41ce855107ee0a5c8ae8fe71a6112ce2258485225110662a8854521d61acc242851f018e053468f8075001a41842c7859722b60a2482490170ca211b420e8dde83d70d9403783cf1801029e45e884d066a236a037c39f06c20da425b84b31f3a029c1cf855106c20da412f90eb0d6612147238cf7058e031c0379010814f3e7420c81eb073e15442a2804b090a3f2427a8365014e2a5430d8b5a9f930e7c2a2825f0d66012c36185089f3b106412f86b300921b0c58e441986c20da425b839f0aa2097c87586b3009212147ce8fc919ee0b1c063901115f601be1b0836907d60fbc767841900de07841514fc99f3a0e7c35b81eb06c20da425b855104be43ac3598049090a0d9467b80c720223f741b0836906ca0fac1f78ecf1fce2a5420c806f0c362d640c980370545029e1b4836107d60fbc877800d077e3d2c67d829f014e19442364f9d86c2097c359836921d60e7c25b84b31f9219f47ce90a49c8f083c18f867d0bc52db65948635165507ae1b08369009612140f580150b260fac21290ee83d70da41b084b704be43ac359848503d63b3c36c8cf683d70d841b484b704be43ac359848503d635542de867d19ed0e7e5b6825f090a14841b48361097201141cf839d1c8e1b646aa81eb1d9d391e242852106d20d8425c804508960e7a5b6c25f0d6612141b48361097201142908b6d04c21b0c02483651a22083c8af8e470c362a52723ce471401457e1f78e45052619448aa515b8bae0c8a8aacb15202b188458d4fe78c422d5e30c8b5696db097c1b483610972011487586b307120abc063831e84bf0d944fa836504be32e40574a478b2240ba12fc25f09ea1b1e8588b0c8997064c32b425f86ca0d8413e8a5b04be456c4f7425f94b6097c1b0836900920d948aa8b6d09960f3c80a8bff20223c7c16484150cad132e52d836106ca0da4025825f22aa0dc46f6838709961b1c7f38591079e30445238eb29fcf097c1b283cf205e2ffa363c3650d5e1c543638bfe89970fac004854509950a762a2833e84bf3f9c12f836906c2012414e915d832619428adc3cf22b30ca478d501586d20d8409b83eb090a0dc440c87971096201c2949014a2ab37b4878c3cf0d45433e2429015899614826f6c4850aa637b4355804509993f9e1b2804916d93f8640c85291fc12db61e78a5c853b0a743108619162a2d5c1f78f74853b0a745b68b1b1eda34c214ec48515522c6c5368d3106e20ce414e81371e2314a440c9015100d012e797804a9a632d6430d8b64896b175c18f441983663884130404b809612d2132c25f06d20d841f5848509de3b9425081d704c9012e12f836906c20fac2428365009602bc5ff84ef1dca)) (q (ReplayFast.packedGroup 6 0xa64150816f02ee03040c18195031639d40c88d86832b38ac6be81918a1e10c437980b88317042c25181ad20361d9c7e380b91b46143c1e783c714c5060e7368e271b3a06b41fd80b882df3abc75281790a1e10c42a087d70fb23f1c38e80b919d23cac6c8402980c213cc013857f12ba042c2b18049094600a47578179018236442688f27017202dc3968ea50fba055e28784310a81030607e8faa805301fc03084f3004e15fc085804909460d9413e802901220f3c1e380c102de3eac0ab416f81721cac37c8bff04420aea0abcda301a3143c53140c180c213cc1e7809102ee0ac4013857f12ba04dc085804909460d9413e80c101f6049c0ab80d108763f2c0b7838d17fe1a8c531822105761ddc7ef8fed0f3e340c67a8539079505be03084f3079e0d94393826705462ffc0b6c1d703c20062068c06109e6009c2bf812701f60f3c09b84c7097e034433e83a10881055e7618cf90d46298c11e810d8a7223da068c36506c21a041788bff037e06e412640c180c213cc1e7802712ba042c02484a306ca134479380b71b3a1a8c53187290a723b0a05bcfcb19ca3d12032c50f08623d4a014cd5f079e0f1c35186db1ac5009e050806109e6042c2b184a306ca09f42a6854b0af201941e7802702da00a405b8d3d013606543a3874b1f8e1be405c8d1701fa2ffc1108774816f0d941b0827d052602cc69a90171a8a0d0c05b89ef06663c6a05bc737021900a603084f3014215e403280270ac601241b4836504fa01cc14c82a1053e01ec0688029044232340b6810b094602dc07d80c10237026c15d90d30329009e085804909460da41b28d2100e60a64150807b1bfe379c6ee8df7035a009c1c880d1191a3d0405b8d73203e02e2068c13501f63232060ce591c323a1c7408d8b035a1bd405c40658af2152c2a6852901420184279856300c902667a4830480cb042c02484a306d20d941b083cf01a204d401580ad01d2005406080890222026405c872b0df20d841b28a2f15c209f48098bff14c6088416080651bd6024415d41118d663e6c65540d186ca0f3c517805900920d84570836901fa03ec8098a6308ea080c17d830507c2101c2108a5c80cb11d40ab808f03221d1417d870f0406101c03240a180c213cc024836906ca0d8413e847d0c720594067807b014203f426290c51e5e3b947b981c301770a8c82880a985822ffa050c4f302ca01ec77e86390af203ac067831908fa042c25181351efe08840548d6b1b4e371468d816f011e03442608f090b8602ec0508dae81a3042c2518ec91b820e1c2178dbb060e0d6a054c4f302ca18e418c85791dfa04d47bf82211e5e02b403d854b0a52033c23e810b094602a46908d171aa602e4395872d0df21eb40688ec91a9e0e1c351842f07260f446a28c090eea360469e810da08a34ba068c22109823c242e180bb032e34ba054c4f302ca3dfc1108f2f1dfa18e42bc80cf063211f40858563094602a42608f090b8602ec06883d30131034605c8fc70e8e06440cb8de0817706fc2eb820f05e102a679784f30c7215e418c810b0ac6128c764809901721cb47e387ad0e8e06446ff82771bf502661c38d911ae61a8c0ab88c506e2230a030c5630092128c1b4836506c209f40c1811b0dae0994746816501c234a400980b7017a02fc0308d6b01323bfc0888cc31b4e043404a882902de411a04cc1651d1a15f42c28dcd0a9644dc66e80990712022c0548d1b1b76330c0bd801d04be37143b683ff1b4a3752030c36904fa0d94024818303960994068913702361b5c74680e1017a04442be854b01320d841c48339002634a466e80a90e4203040b285631e5e193c05d824100c21db41ff9113031614747658d611a0a3b4c00e8da483170d84482827b1c8902ee04583e10672062c6ad8d611a7a02ec6bd42419d0e33e47638ec11d8a0904322418b86720b2c213818a867305dc0ba8d90831736846808ecd02ea10cc0c542cb831634046718d050806191c22a418b803a097c7478ecb04823e42088cf030315034674680e1017a02dc0b284a30afe161477e8eff00f603442608f092066163c25283ff022235cc6ff8cc91a4205d41658cc68223055c0b68d171aa6358c6598111086602547e240d19d1a038405e8f2f01a243e2132c36906ca039212fc40304c9046e0c18369030a072c0c1804906d20d941b0854d02a2097c2c28339067622145a4813d01ca11f42508e8d1dfe038405e811a86770ce40c1825f06c201241b481510a9a072c6d3813d16910ce61b0854d15590b2e2198e0884bf01241b0854d06d2072c0c18365033e02a412f8aac84cb109c38d425f8a9a06040a88b49110a04f446e8cc31d1a3d0c0898d6a8397060c1b48365014f0f3c053418b88fa3c2c25041878f761ed20c1c4eb09e201241b4836506c209f40c180a709d613c44fa81871f42383c19a86ab0a9a1ba443b886906da1ed416d813d21121ee20c3c4eb09e22d1c5978b6f1e361ed4355854d0dd204f43dc836d21e9060e1b2836906c209f44fa80a70d9628bc0c58b47165e3c6c441813d08ea1ed462482fb0f721f040c181871ebe1d043c185170a26057489e8431080e32c20c5c0a70d9628bc346833510ee21cc434813d08ea125417d87b90f823b8c7af87410f06145c28985191ede057489e853b080e008c047871a830b) (ReplayFast.packedGroup 6 0x281a048c36506d2009400084d502ca0d840248c7913fa27bc0498a090d7e1a0c45e813d0632282c1d38ae11d1a280c0488a0721c618c450081a7017e375a049c8bd027a2824746809301c2410405740938632282c74686390a5221741b889e91d9242446914091800213540b28e8d06d20d941cd80911e8602f42c281a70f95024633a800109aa059423e84cd1aa2152c78484ca80cb0d941b083690092000426a802518f228244f789fd02ca3a3423e86af00ca02366c980bd099a152c8ae40658d5e22f409e831914163a3423e903301c218e4294885d06e227a48268061872a3b22012c00109aa00941b4818506c20da40248001004a2c0426a857f030225742be80c109a210f4030841100a20222030c8c9031601fc54c8a5b00ca2c3a014ca71065a24f2012c00100920da41b2836104fa14a42a68029160200944fc887318f20cd4597402595c213540538061153211d4343813d0a261f3c3ea8f570f7a1d043cb8c79011a1a342738e1b10c20b6c0ae813305ea200c24b8025066616aa046c883023a3dba030c88509ce31e45b740298a9a2c3c0248b0100e60d940308743145e03f4359804906c215345708529000213541b4808d08e219c423a84cf165e27e4466813d012214541f080290fca05a442282591a86180464b402987c21d0c5978073005214a4049834d0f2e212c6a185f91656183c02183a11e01024e1f082590bfe325a048c36513f21d0c597854d00e628bc024836115c214a43ea87d30f2e212441c81331a8609642fd8b2b1c8a112c309408d80e60d943a18a2f00920d842a68ae10a520da40468b2f13f2233434682db027a363428987cf0faa200c3cb8587026609642fe86111655023603983650e8628bc1b0854d00520124570852906d20234585845f119204f46c685130f9e1f543de874115f605742058496811b01241b0854d15c214a41b488c91b1a188c310861915f62c145848ce708b101ce1b08a9880c301241b0854d15c214a400084d506d20d9413e90f1079e28bc5ff8a632026009c110900d08ea04f428987cf0faa3d5c3a0879710320a5c0998a6f05b6057434682f51b1a200c01185aa8053153400084d506ca00a48788029000213542c2818100920da413e806118f23c6c46d8b4714de019609e815902fa2062030c1810a5201241b4836506c209f435b8a632026009c7398475027a144c3ea874102b1010609e885c8053000426a85850a9a152c0ce8028803b3c3c83384ce8003018427980010afa16140a0854b033a0074020802880bf133c028d0d1055e37f2020c0fd033a13cc74681651d920e54044803d9d9e0442014c36106d20d940149017071206cc1578f0705d632346f482a2805303f41b48365214a40e48208417191a37a48a882a2803b0184279804906d20d941b0827d079e298c00e8027027a4032013ca4f22b227ba00ec36500c213cc1e78bff04420d84000858500920da40a8810b1b9a0074150829b052a346c6db8db30126174c3bb8fed0f3e009a00ec06109e60d84024836902a236ac0008dcd0b0a042c13e801d1a360a7c6db809f046e009e0968cc2803b01842798361031601241b481511b7636ac1b28001079e37345ff82210b0a042c2518093004604b40908cc31ad60104183817b0f4500061b0804906d201840a884f306ca09f405080011902320c00e8293053e0a6c6d98d1b1b56008c1e7802717fe298c8098221059211d452582fb0c421864040402789e603f40138765026a405c015837905d603a2013c0fd00be13441e3843d19b1007600080a106c201241b4806102a213cc2b18db7003a03f46b5836906ca09f40138cc300a200f404d8028807b00f415d4051847e374a01ec7790e92454c0144027821600f404b8237217a36ac02f8de90912104200ec06109e60d84000856303160d84024836902a236dc0858365079e00745ff82211b76042c13e8027005304b46d3402782e2046a00ec04906c20da40a88db71986025c13e801d054208dc6d5401d82a236dc68d8cc3047a024400e90c880030184279810b00920da41b280270afe00040b7807f005203f409383cf00ca01447488e7d1d0e338c0bf807317fe298c3518d3d04420432032c06109e6009c01483cf01fa0004024836500a20344748405180c213cc0138029079e03f407d816f00fe25741b2829b00a23cf4032808908ba0c5c2de851d1d621a8a032c365015101461b280a920a900a60b7800100c213cc013895d0216158c02484a304fa1344793843d016e00a4149829f053605d416082c300ca01447bf84211a8d01960c18ea480a304dc0288177032a06b40ab80b91b46345c65f808d00c9055e392872d0ef61f7480d81571d5d05d6279905309a105be000806109e6009c4ae810b0ac6012425183610322134479380b700520c6480b40299d223a1c0b78d8a8003018427980270afe257409b810b0ac601242518361005206442688f2702ea10f405b8ec31b3a1c040bc80b91cda1cac3968f9f0fba3e0c17f831907120abc72480011b3e3b1c0d786350a85064607e818b86320e1a0bac4a302ea368c0bc843102ae1f6438e812d197d05d6251810b02ea02e43968f390fba055c0c5871d025a340a0c5c4331da105de73a8d8702df05e40c8402980c213cc013857f0216158c02484a306d20d9413e802900e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c36686cb07ba0d34650863d194e0d8c1af843701ca042c14786e7193a1d8433a830b0c2218ec63f83571dba20046418145191d0d3e354828f0dcd0d3628e8ca4868719d419d42ef866a1524170c28f0dd505be1af8c00824f063c340408f82de1a84660833502de0d0c18b86d3011e127c1a682e106be00dc018834f221633ec1b0897f10de27d44648b03160a2bec02e8189039e049a170c33502de0d0c1a6808f09da0c5c350847f05c21a04177814b0a4e0d3c306828f06b90bbe0d183170d9a040c0c78891173e236463d80ef14fa0dfc85242e185de0b84070434d86c60c5a047c31706c60cd423f84a100720c5c1a6816f06861a841a8808f0a4e052c8a7818f215d023e23f84a1072e0fbc515808f044d0d460d186cd11222e7c5dc88d909be321a1a1c6a1067505be0b7834318010d362a98fd703421aac23f84a11bf200e41cb834c82df0cd41a7816f08fe0c5c1a8852706ae18521a8c317066a0d3c0b783f31dca09c4308434f8d9a2c221a6c57308950cee2a486e4851f0c5c1bf8a5b051e2c34194835f13e90a3e18b837f14b61b3458483351e320cec57d86cd16120c5c333836306c20d7c1a788c912fe27d4332861300ba0c9c58283e110de073c14784fb07522bf21a1c35f062d0cee1f7834f0c250ce61f88554866b1b3c58041498b3a427208dc14902350c5e3688a98860f15242bf43059606152458742f58d9e3bca178c3ab09410b2e6778cac8587197c334875a857711cc8a042a18c42256a14dc52b1b190476273811c8533189c1e642978b4e1d5a149c6270b123cca13ec6190c5a192213dc5890bca16c213bc6851e4509960998eb484bf38d41178cde848316540da85bc847b34641e18ee084730d3c71041f38c4228da0cac62102e304f40b4415986a231947d98c6e80ab28cc0b88a38805b00b40da824700aa05640418085220a06542ea81f3072a3b3c0c683d683e700b42dd81f2832b06d4016824702b201540418195220908de28d844320cd085e35984cf1aa219fc0c642038d0a1a1c60d418d9b3206320fcc2df063907d623d8b2283a31a040e5c48d091600620e1ca6716b60cb449941b99162230c19688da835f324c6bb8d130812366a0cbc6e70ac106560da8dbd20b20d940fa4191865a29b20c5c2391b09061e0618de88307127479441818b1a18b476d417f9bd20c142df417d8d9e438a0bdc4d9189502d6027819d016905e6232865482ef081c12641759c1607e418d40c786b2031a0b8ca3f0a6e28d20b7c59d0b3e3b920afc5e70d1e1f1a048c0911e4d056602a8083042d055e24284cc82a302cc2364149894629845de84df1129050648d892109c62462099cc6b18e5029622f8657083e029408641278d1205240af411d875225e488e411b94c22e8a088c6790cfa176a086c41f1ae2107207dcd750ab103a6311883281ab09ac2cf90a281a314a47f5840c8183409c33d831481770da446d40b984d6167c0e34001800232e458640b78d9e1b444f840a78d0a027e310912c81371a142644081874e3c8a039c475027a1b4470d82fb0ace0a12024ce4516cd008e0c388248003026c35b83650652000423e8c01013e296a000c09b0666008c000804906d202dc03986d10d6e1a0c57e8b0511922c044938c1108ea029c09e82fb0f721f04310878d0e821e0c585813302ba44f4164825900b2336a011c04916020d9435b809b065202e419980b700e6168c16d86d10d060da413e8afd1192249c23a80a7027a1c543dc87c1160e3d7c3c687410f061a3c06a813302ba44f437b86030046020205cc47d1802296c06780db0d6602a40d382e90d0102de0008b02815311f42778ec91dca0e5425040a789c61ed2050c47d013f036c764824b09de1114250839522560f6204dc36513e9025e3a781d081273bac50a408f8b221a0203dc32913e90196297804080c3098402fc38905521952013c2591c890096359805e8003000426a836906ca0d8413e80251d1a059463c807b00ca0184013406580f60d841b283690092000426a802501260d9463c8319011e0194351408f80f6000426a802502ca3a341b4836500c10196032832900021af403d836106ca0da402484d5004a31e418c8ae102ca11f413e8c07122e298c4618529027a21741b9808f0266096404b87410f063dbc0ae913d030201640e4858505460b0482840978d121f5436a85150bfe0f843078a42811f04f434487910f2a1e5c7ab873f0fa6212c36a913d1ede057428a86dd080e008c04784330e35024e63c816506323a3423e88db168e2dbc09e8061180e29bc6048f1080c3410469180e100c23b3a046c5f5160901ee03d859f011a009400084d50cea05941cd8e8d08fa024c00c407b811a009400084d50cea05941cd836506d231e4746847d012e16846c181c3037218e404d90f91d923d0c2c2807b0175026e31c81650736418204bc67508fa069c049c0bd099a02468308d50811b009400084d502ca0e6c2c3806506c20da40248c79074e0c6413e85970b1e166c048800109aa19d4746847d011902463448ae101222dac5b28b590d7e1322048c09116b63b944e440918d12188440f87ed0b6217c47728f1b11b62d1c441811d050901961b0836506d2012400084d5004a31e40b283a713fa27bc5048683012602442cb858f00ca28145208a010b96) (ReplayFast.packedGroup 6 0x392c5da41ff88ea023c5828b0d12fe2c0c314866f1066207441c83a71ebe209c3f1900b0a2226ec583419581d22a6403b83691602000458188c915fe04f413183e11e6d0606696817da0162c1a0bdc10d00e2004479640e980ee09743d480e882e30d9c4644149957217c455f40e995fa2c045868e7b160a2c2c310808f01d205220b4c36d2071057e53f85f11501054e58585f11619052623a82fa8203249c19b886e81d341f418c8c1080ef01dc57d40d1855a07140ca90ca80ef2bf403b8b0516020ea431381708193184c0a4861080ef01dc57d40bb8ca20324327407780ee39ec04780bb17522e1c5d88fb10c4e207441387bd1f9a2e5c0688bad0992179c7758baa81a30c645d384e3201605f45d540bb817601dc58280d115fa3bac73d8475011e03a40808bd5179e162c1f1862706ea34e44f283450b8a3bba080c627011e057c8a540e988ea0ea4313808f01d20f8c2c587731a3214a43f387ed0dca3d7c3fc868b19c2182c1a2881481d3023c3bf8bca81a32bf458283a900ee189c73d808f0c9e111c06883e1107d034632786510612183c39886750dcd032635687610e621b9205dcab915822ad455883a90c4e0a3a03bc7a915f62bf403b8ddf1cf6023c05d86a9019203440748baf17a62f640a9858b07c611d41d481010ead057e2c583e308ea0ea43ab84c90203279471b86b91fc903a673d8077017603441d48ddf01d239ec03b80bb020203420a9cf8f0ee504065848b0d0be226ec3b940d197522f0c23a89bb1de9032655e8ab9156a2afc56084750be208dc48340bb9bbe147405d80c9075203445e98bd9179a19740af8ba106323d1a074cbb10b962eb2068c3a902d22f2c2e58bce819314745d48bc3178e2f145e0847507c618b4080858d0302443c77684d51c96139c294813d088e2ed444688a511cd02ee55e8ab9156a2afc55d83e3075218b411e40778f5201dc05d85970d521b940ff86fb0d0102ee28e80d115fa01dc0a2851d01d202ec1d48baf179a05ec2f040bb9f260ea409b80bb0192054a0bdc7ef0f7e11d424b40bb811e05a45d58bcf08ea1d5c70984d509b214a463b8b9c80ef01dc0ca804315f62bf405d8b0504ee2c1405d817b175d09de1d4808f02f609dc5d540138026123a05dc17d01750a3e33782379562408426c8319156505f62ec8f0f008502ee28e80bb01a32e045bf8b7116f22dec347862101a102ee28e80771cf6051405d817d170e2e2c5c98b8d0d1e11c40478839192a1cfc16d8a0f06ce0d944708999027a057602e815c832b19dc11b86e482fb01dc28e8145017611c41dc8e7b01d20ea46df808f02fa1dfc5e6417d811e09dc3ab8bab179e136427384e3027a2e744478bb70ea623a205dcab915622b0455d83a90d1e197414c8ab306322ada03bc0771eca0b8457d407780ee3c3c05d8b8116fe2dc45bc85f10c42034434785d916f50346047912302c22ddc26c831916e502ee03b8f0f0bb201dc787808f032a2bf405d851d028a0ee473d808f08ea034455f8bd9179a2f146cb868f0b1236fc73383451f49034623a814507c239ec04780e9075220140b48bb7107219bc17a87b109aa034205dc60d15fa14740a28e7b011e11d405d8bd9179a2f146cb865d0b121a3c5d08fa505ae3eea05dc51d028a0ee473d80e9075236fc75b8eb90176382c72185cd157604f414740bb82fa04f405d417d875205f2170c08f032a2c1457e817b828a0ea40b8d0ed0cdd01de03b861281d314740a2808f17162f1c5e28bc10d1e05ec8918b9b06322ed203bc0e91ece01da0b4c08f04ed01de0748043011e05a428e807717022dfc5b8899716f22dec3478625228a448c26c8b7700fe2dca03bc0e902d2010c0478195028a010c28e83b91cf60bbc0b8815505c22ac44cc813d00ba36fc6e48d1d080201dc6e742e188ea0ea474d8dbf027a05f417042ef828a0ee473d808f0a3a05c41778b9111c22e344cc881f0fda11340e78367141d0bbe23a83a91d3636fc14782e1811e2afc5ec8bcd06821a3c2c48fa4851f023c13b8f35133a23a40e78367142905f60be8aba82e314740a2808f17162f1c5e28bc10d1e05ec8918b9b00fe2ed20b4c25902e20a3c5ba8aaf16fe2de409e862102d20d94506428f82e2010c0478195008609640008365051d05c60b8836911bd06565d48b87175e2eac7d8827682e3010c05dc08f017600041b488e311c223ac0bd88e881d309641b680e905c21a848658365008605c45ba8aaf16fe2de40ca8a0c82e339ec0a2817117522e1c5d783a9061505c60a28e7b05de0c5c5588171141d0c5e1d4830b157e05c450c430b811e20cc13b878d157639fc50a42ef828a2ae40b88a1285c303a412c82e1055a0712170ce7b06da0b84047800106ca010c1478ba9170e2ebc5d583a904ed0a3e0a28e7b04d60a3c0b88ab0851f0514047847514d614745e38bc10d1e0a3a170c08f16ea2abc5bf8b79027a1884254428f97362f1c138c4d90eb509ae50d8a0f142a44cc509865d142103a615681c506da096473d808f04d60d9488188c711be23ac45f8e7f0f1a03a20a2c6230c4e2f12047c08f0d962c3a019c3630b220514019408f811e0a3c7b3408f8d9a023c58440e5a1d62fb2047c33501ca164404782bf1a7610920a2d111076a09c41a981d081cb0d3c04782ef066a0b842a98bed09fe)) (q (ReplayFast.packedGroup 6 0x408426c806f1565027e73d818103e633fc412814502e2027c5c8417199fe20943c7868d011e08f413388191c9e04dc12c817116fe256c798819a828b1e3c0478b8b178a29ec40c8e4f12b604dc12c81451e620d72133c08f054229fa0f9c0fb011e2f2454181f317b5060607d8ab9157e05c4561417d86ce03ec0aa8e7b011e2c1452d8b0b15322c0446486210eb905c63108e5e82bf057c53d416f81f62f247388bda82b7024c4448bc480ef01dc470415594b63e2c54c404b84b6012a0a9cd89064503260648a5a81f71ea401a40c9a1fa27d2053c13d08f6054a025c3e308f604f47b18516806b2c340648b05006a18a44b940358192012c4378035160a1a0c047835f0fca2094076837f05ce0c3465e882f02f900d6053803509f20d7c4fa80e90d5a42c2074c3811145032602580a7006a03245828a9910de03a4314861b0c4e25fc5848afb06d2000412e826711922bfc4178b0301f62c047bc8b07228e1f3a074c9f501d22a640aa897f039e1a0c04786d50f0644f20aac683011e1f944128001105e0c22074c9f515320b6c341808f0632035c27c8aff11920d1c3488b01027a11ec0748b070b1219cc401879701da1f3c1a486ad0f36144a07dc0fb1a59034631481fe8193012c01a80dd10dd01662f78bc080972c340858c010d060344025808f160a0d944bf8b030c5240c40c484e903021c12025c10b1802042c1b2816f161a2c140688155006a0c642b180a70dae25fc1978a5b0d5a2bfc54c80c909c21a4402c847f060a4304696804a80b32c2412d86ad195205540858b01027a11ec0a9817115f61f1422f8d3300b20a1429484af021e056a142cfd30ee105c63c78cf306da0d2a0a9c7d10f49034608581711801032616a825d0dce1b9406880c8814f0a1478c8b0d014e0cd41af80a7850a3c641b98b0b160a18843428a99068223241428035011e2c340a983931606029c41c88330fe620943e9878d01ba27d41948a5b0666249c1ce8b010f0220bc1a6439d827a3de47328aff06da3b2481c83c503f707ec1078429160d0e4e5828373161618843428a99068223241428035011e0c641a38aff160211ec09e8d8d106614a43c680dd13ea03b473286ad14890dce1428f1910de2c2c58286210d0a0d044648285161a054c1b981a3160606242748e06872311f47d3437386320dcc57f4375978e15bc5da434788fe43042a48fa8850b0d0401a84d5050a2c1458588c9068e13ec27b886f160606243108685011e1c142948e96868f2c2c31084d5011e2c340a9837509de0d1a1bac35f1b690a163d484d5006a023c14284ef160a2c2c5868aff02a618847df42858722023c2838375160a2c2c54c886f16061a14310818921d60a145804391806a0c6427c8b050d0a2c2c5868aff10de054c31083739f2e0dcc412438da0de2c321bac34111910bee2a982fa86e7023c3f2435d83362d5a1acc08303490d5e042819e828b05148aa43538aae0222165c1af02260b2c2028401081232ba1a8c88d09c22e6a1a0c7a906810d3e1c18cbc869b1b043488afe868f3efc57f41a1844e0682180c2530602093a1a2c253049e00bc180414982922b021a0c03501ae0d9c60043398bea179c4a2407791da136447140358f5200d45868077066b27d41948a5b06171ab41bf86e680ff0dfc03f428f85ce0dfc186426b8c4e40520cdc61b0c422f4a049c6290c42268203bc35f0069012e0a6848d009500d63d48afd00ee00d41358077051e066c01a826704ba2a6473d8bed160a2c34049808f0e1620744138309a0163bac5834093811e0d94584858b0c36207441988272016024a133c3ef224a0c240e2826703263dac2aa403580ee2a640cd828f1cf60da41b38035038a2c148758b0d17da1c2c047881d1066209c8058b090b16024e57f808f08e61a4437b82db012507161f791251a76071433a82ad0dcd00d61b3854905aa00d20cdc19b15f90b86356833a833701dc0cd8b0521d62fb4170830b062f189c57d430b811e3aa43ab4309810e021419c42f58c5243fa135c5531a5a0bea0cdc2f5153201dc73d854905aa34b417d826b06ca3a0c185819a84d701dc16a8b0504d6189c30d8b7c84d70bd403b85491a5a0bec58282d5153239ec047826b103a0b6c3de83090b160cec3458ea91ddd0bee35591571bd9066e741854917862f044cd858d04b60dd41f0819b06750bd603b82fb160a0da48758bed05c20bd217dc2fb00ee39ec5828369062e3a0c18543178a920f22185c08f103a1ef457d8b0d1f9a2bfa184cb7d17aa3f345cf42fb80ee43ac16a8bed160a0b841b482f592fe18a40478e9e85c30ea457d42d58a920cec1a186eb0cee1ab430882d521810b5e12d83468007000c292428f8f520a3c58642978d2211cc16e82d7052e16942d6881a85af1a4423981610d8220943dd88170b520e3a147cb0b051e2c142f8862100ee39ec0478c1105ae154c17082ef9f7e2e12170c5f10c42023c0b0866305f50b5e1478b0505ae0f245f642d785ae1a2c37242d78be2188414cc08f02c10a3e03b828f06761aac83e428f80ee2c1404785f10c420584345833a84ef1a3c891426387520a64330866312021c4211ec8c11c7907fe1b2897e80ef1ea403b41958b1a211a03bc07715f906064128529030103a64dd8d8c80ef2c0403b819501d239ec60881fe846f) (ReplayFast.packedGroup 6 0x8542ed40958eaa2cd426c8b24805b02340168247012a0d764ee81e71e1a16f42c9815f1ef9025604a8db486b325fc5238b0886431acc35a4095811a091c4ee809501e7050c7724095811a1adc04a802d06de0d641908bed01e62c3a190c0fd08223af4048835d20c103ce1238095005a1a34046868306422bf45818b0701fa03cc57f435d872a16ea1acc095005a091c58786b709fe03f426a868d011a1a0c190c6cb15f62bf419085bb205e0e9c4bf862b1d3d0c862c890a521562c241b690f31f690a8e2dd83210b79091e04a8239a0fe249a0d2c67d0349077636581bb927e25144a38341128100b604681bb0d6e00b411c81dd03ce30020eec1dd011908e604681bb005a08e40f38db48473023401681bb0b8216f41a290a50416445c0168db4837700b404a8239037509160d386ef0b7508e619b892684030cdc45841dd817a01520ddc8530bde223a0d2c67506b9061e00c81a702530eb42dd40558b820eb4094402d8472069478a8657011a00b41da83ad03ba277400c80f90472069412382611e2a04b402786b7003609148538e17030e078c0dd84ff039202541ed83a717da105422d85270abe0a847a882010d6e2fb402a8b0e8403374475f8ec31ca23a4473a8ed1196e080202ac055113e22ec3d08aa0834b1adc046801b005a0ed412283ad03ba06ec27f89dd003203e409a82a3034a195a151c1dd11560d2a11cc08d005a0ed41d681dd13ba006407c86b70376091427f801b0b7a19d4852815906b209240b582450cae1adc5f684ff083608e415183739a4e25fa1acc257026a069616681a483bb023401683ad076a3b3c04a81bb0d6e091427f801b06e616e40ee80f91dee05fa191c717124d0776767837303ba033477b41dd848a44fc0ee8359026a0c8c1be435986b20864130836107110dce2de81290cf619d41b9437d9e2a195a1aec31f063a0904489402d8d6e06ec046824509fe17042dd867506ba3c7c62e81a702b203e4105802d026a3fec1a5842286bb025404685bb0cea19f433d835d034e0dce07c910c86bb023401b85c0848b050c1d885bb0b2a3b92048c593012106ee04681bb075a0ed476782451e0e0d36105834b0c9d091604681bb075a0ed4767809517fa090478341bb811a17042dd867d03763c1c10582450ca60d2e231845b011106ee04685bb0cfa17040dd8bfd012b1adc046801b1aba35541a5803b0b1e1ac404a803b0d6220dc1dd434b811a35746aa803b0b1e1ac41d685db042640cc00c40958286176c10980948693088c0bc43418c3a0f8c4ea43399eaa4102128c22304a103ce29880f2811b2c142f3808d160d0cd66d4844321b10ca62cf861080b30ce402c8942864704d40158f04861f3b7c3404309810a1572182c47f0d01025676f904c8043025401042db874e0e3a16ac38301110a861be8088852f122c24683f7029a1492142c0110e31057e06f815e84cf08dc12cc4a107563b9211bc4811dc905f62cd85991dc905c620e912f083d04465cd84d917150236088808c82df3a340be408d811a249a088c16f022236d4088820f05be05c46968db10bb905f61de81648223083c0888f0682e3083c358817c82df05bc0f981712136083c358901883e7083c35881eb9a5a06062ed85dd0b323c720b8c6b1041e424c0b8836d161e2c145818aff161214c430d8830826f11fc09b417d85be0d7c18d9049202e1e720b8c20f0d62044418d416f97f62c120afc0d3003105661758450826f00dc7b840f38d761afc239856b0f723b8c3e184ad1a8503b60e58f3e81a3081c0ec8252813f296c196892680ef01041af80ec80cb0dc44d6852f027a1f32020cb0d004f04e434180fb011e05540768b05161e009c52d8a9911922c0c0328b01008203cc1b2883300df18a44bf404191922a64581806516021a0c0478afd18220a5c57f80d10d0620cc04f8830804f03ec587838d160a03b409c8155004e296c54c88c901ba04dc26a907d008201bc58040418d06023c02080770a52189c19f8afa826f1a0c047813710321e5c36a825d062d028e23e80a282af13ac0b240a389d6028a0a4c54502ad04de09b8683011e232457e813d16020a5c83d8afe828b2ecc2978537173104ee26a909881e70dc4771878d100e14a407990c682730d9c07640f3826e36a2013c02701d901de09e81ea804f009c024c0dd0719009e0768e7b01f6009c5ee8bc717b22a04560862100ee1e5c72782590ed218c43178049179d01de04786d4804f05f41b380770a3a05240b790df0d1a009c2f880f31e8e135426c8ba10d5e41ec2a2804502ad03ce03b90df02fa05240b7868d004e17c40af8e7b011e0a5c5d080f306ca056a079c371011e20cc41d809f8f1a3f82013c16f02be0dc428e8e7b011e2f140a288450dbe12c431f815910661e340138e4e80ef0d9c0be8e7b01f6023c04f8b0f02e201dc5c58a751722188480e8e4f04b22e443b486310c5e2e347228b8e80ef05f41b3809f02e203ec587868d09aa39ec26c818103e601dc7a3806f174101de0478621203a0dc416e84d909ce138c346850b011e2064727813700ee256c3b48139027620ec3c284390c620cb42a087d71f8e3fc40798fdb061d01de03b907b11c907ce26a905700de29da0c0c4d502fa2f1453d8237028a2e6c1b888450a8a002486784b107e62f0a0b8c4d51562))) (q (q (ReplayFast.packedGroup 6 0xe3418c82dd0ebe0dc40144483891a42cc83780dd096a01dc36683c9027212a40dc818106321a0c5858dc715321da458741b98d26122209cc139096a0f0c837848d037242cc06e869300ee05ec1968c0b0d82120c41244898d6e30440b043c986be42ca0bdc4f30622117c14e833f033a05ec1f241b9a0de123424484b521660d9c27983c906321b3435b8683065a1244853892f005206e4485892907c60d048118e3f1269124625a84910d061224246906f216603741b386cd103a1fac03b832d09e60f2418c86b7097e06042528afb0d9a439c5a18b5d06822d52252cb27094a2cc45b68d38897f070c49590e712510f262a2835f079112d6000848c8913122435b84b51821122625f8491091112fe1b286cd0d2601dc35b81610c3a297220cc58f083112b61118654891b12d4837848d00f6429c83e86cd0d2601dc3608825065a0d94485861f095912e630c8160891b12e403d84b5164e2cdc26c86cd0d2601dc360882506ca123225cc4b50d2601dc25c861b0d9a2f9a25cc82520fa1b020facb3303e912d603d80dd20dd120e8538482896719f42de412982523bdc02a41398d6e04e2258c47f20ba36a2257c58f120912b64ad892a89071b34341848312150b8e1d782e282bb23544c5815d162909de5328a5f04ee29a2254c61f0c322642244c0770911129658883e31645124630f861d1301123e30e8b1a891b0f5c4ad44898d9a28da153c0fb1729087e153821e8907187c3f2447983260c52220ce3b169502462c7809084c7138c13143998c321102063c679018d09ee310827a83070e640c1418b803e062a094c5930251080e341820288ef138c6f2446d8d0a356222dc6b321751156313878a88a3196488d4447801e44d2222c2df17f911062f7908a887b00c4510443995fa139c4374433969e2cac2b58b3a885323bc87d88f285b71eec16d4335a1b20fdc075833487830b0412740c78cfe031c860430f907a00e41e0420d8d520c3a0c0d0ad030107ae340883d093a3df20c0c3c705be1ac410781811e0e07ac214418185be1ac4107831b03020d7c1c4901704190606358820f1a5a17746d8818088633b5c0b0442fa29a0602013c6b7004d00d635b8034885b41f40b0430f9b260c3a214c2df0d62083c18d831f08520d7c80b8123049910a606c86b1041e056416f8d931f1201d42f14427974a13645ca41f583ea2c821a3caf7068e2b7220dcaef0bce2b9a134c20904d1106635481d0882f120477b441388f614dc6c64191832224e2134c269038d103636682ba829b1b2c0a6400b80161492205c38d1229101e33186930d1e2a3454288b915250f7634783dc880b3f3459c44039652139c43e43d987b229a2200cf7f0b810f2624284b90a4201147e084d0865f0cbc461438d865a248a16bc03703ed08e616e82d680ef0f24200802d0d6e01dc853838c80ef01dc11c4401879200b41e343fb8da21b3457643dd8d221a4c54843d9865e21f203bc3c9005a1adc03b90ad013d0f5e385899b0c3e2f0a1eac3d514d9031e2a480c687ab0cbc44043d192122be2063c0c70dd10966277847d04b10f3e2c2903f0afd0f361e68bd30c3e26821e6c6190c4a267a1e5c6690925012e16e804a878f1adc1e343c9805a42ca106c083041a1e721e3c35f004d0f0e35b80768693364c2ed424786be0e1a05fc3d50bb9023635682cf19520d24044402d805a023405d8246811b00b405f808d0d5a25aa1ded03301c502fe05f802d1dd608e21ddd077130218744c743b18da21b3455343a18cfa44321cfc0fd1ec10e06244832086bb088c32842cf87061d82152cedf094107be241833c81eb3f8c34b402d805a03d40f789ab01190a8e58d862b132100b60168b0a854316440b582bd073a2774821860e84eb0e5410b424781ea2c2a115c58f041e177c820833d1aa90856097857c83df00b405f41dd824637f20c9c5930b2a057a0a9c6750cfa19ec3b1910c829b1b344b241438d6e36e44a485ef179902fe49385f7161501f67d089f8805b00b434d8246805b193c046814d005a1adc00d845f08ca117403e835d03ba054c2dc80bf2202022205fc08d005a1adc00d814d00fa117c1ae81432152277400c845d03de119405f819317c20daa0f7c275054a19420a9c9dd028642a400c8ecf0b7a05ac33a836b054202f405f815283bb27740a190a900323b3c22e84650b7619d405e831d03270a841b5407d805a117c35b808d0036111c0a6814303262d3436581ef074e16ec2e081dd0b2a057c03e41ef8d0607bc10a84131219085649f85ef16f507be45985ef11d107760a185bb0cf619d47b9419388ba11942c7821501110536327802d029a194422e8222829b193c328802d08ba064c04683a120d2023415185930b76005c00883a1119e07bc21286b7003601e4016839f070200541b78b4d0d060b3c32b8f7f06be053429381dd0bde08ac4ce8b7b00ba23a2167c08d0546164c2dd83a7002e00441d088cf03de109401686b700360e7c1c0836f169a1b2c34182cf04c2193c223835f008a149c0ee85ef133a2dec20988e8859f0b3c01642a38ca20234016839f07420a8c2ca838110c60b3e15482cf08ca193a1d0c25d00590e7e6ae8d5500760e7c00a83991e7e3e021cfc58f04ba0a8a1cec59120810e4e07f910c870316d410c437d9592137456642158d62) (ReplayFast.packedGroup 6 0x30dc61a8f231865046608c806506ca0d9c09a8ff7009e108c7dc8420826b0d7c1978265087a04240aa8065026a10741f084a7096234e4582413586ce0d9408c80d900ca396c210843b02a2095a08cc32f021200a421e826500ca0d7c1c3836506ce046485a81331a1e16d208cc0111152140485f81a309e2134c3ed81190a2e1b1407586770a55042621e826500ca0d7c1b283670a3a033406c818f02123fdc02783e907da00644ee84f082130194197835f06ce0d94132843d0a3a036406684c5031e093483981090a7205147898135002e13c485a84fe8a3b068c85f85011152004489c8b890a2e1f6c015805309a6020c27885910a71145e1c38554887b0994197806506be0e1c1b2836701ba11e406f80d3034642fc21e851702aa159c26345179fee20d402984d3083e021473583ab093a03ac884443d898a0c02184d0730289099619782f900ca0d941b3835f04ca145c85a86a50e8644c400891390612168434083bd090a10f2184c4d3002225dc89c8b890a3a0c22269cff7106a108a184c30909a5147633d86070a7200c404183e88a2f0994197835f070e0d942f2802915ee19ac0998d0f193e174c41985b91dc61c8c5b744c59dba143a132c32f00ca0d7c1c380dd08f23cbc06f80d306023b7428780291a1e0992197c35f037b3d942eb4145874a0b4c059842280cb145c7b2806506ca42d41af83870bb205141dc8155098a12c44bf8b05094e16cc73441458bb2145c7b28065216a0d7c1c3836506ce03740d190bf0baa129c2b684c680cb0d7c1b383650a2e42d47b285d902aa149c1c380650772023c73d8b0515fa20743de81bd028a14741978e2916050cbe0478e9905760ea45b941bd819a359a0a2c1a3217e038c015811e80cb0d7c1b383650a2e42d47b285d902aa119c1c380dd01be034c0d190bf065e14442b3859900a6020c735818f0c2203ac6d48539037a051403245d99972145e1af83870bca00a468785d90052119c09985171d59179e1af80408bcb0d7c0b580408bc7021c042861105a606f412645d986be175e6aa80408bab0d7c0aa45d3985230c46118733137d044e6ca811319d9173672e8e1d050635022e5c8350b09171661682bb189d170e15d8c3d138a30fc3998c448b732bc44ef8c6918da326454b45b58a0222a475945b1870e132415985b10b5716ac7558c1e8b673a742d78e248b632bdc3f288451662227c37145ad8b3a0fb689383ec89931a1426445ab985e3a2461545a9809e067409a43778d960dda2d3c7b521f6273c5f4455d8aba189c31489a48ae70bd45bc862b1335147604784d509ea12648a0847316e60ea45cd42658a3a09922aec9b70c562f7a264c6871922132460b4553894e25fc7128e630506352210fc257043e094a220c685103a1fac3048bd0865f068c2204189865e06245a844418d0a110464243098aba0c2404385528adb37d40878d94823f0e1c0aa8e7b0ad9029e0148387014e343c08bc1171b22044c6744117822e047c65d4119805213942b983870346343c67481191be11696272885f10da219c4578c9b1af116666c7810f1bdd15ce01488828adf0e1c0d181550ace21ba2b6c5110acf159c08c810f1975159e6b781131989158e2808cb90a11156e34285b28aaf39142cb904f008514be00a852e8aab1c342aa432f865e236a2aac55b113a3aba2a9c2d321c91546705824c814f22bc42788a1114e21b44568899014e217a2a2c8fd2281150e1f990d88a831b3c3688ade8a771b3c3688ada8a7309cc308452f87e643ba1f6c3ed0c2914b62ce86168a572fbc291404787e2011a293c5270c4a188c31089a88a4f149c4ec862b17e1149e3138629135d1496312862918cd114e1ee84530eb611cc4da89c2898b13145e9416f89d6055c41e816e872b13ac0ab839502dd134e7d784d28a3f187c0b044cf899e258a28cc58f02a5145e5ec8b81089e2ef228acef90c9d132e2ca85be828b05142ad8517045a113c53c44c789962242253c4c7094d0b2e00182cb0a2a29cc5b887b316e5145e5398b83155e145481445119126223c44b86310a2114565c18b750a6e2dca289cd07045e394a288c86b111a21944499083112d143e0c786108a1700e41de44f180720efa276c3dd02c1004600a801101c5134624c8c5083ab1c240ea42918522285a03ac0750031097e12f84d1046213b212fc243045e097c72a86011c9905160a28b4080cb2eec03288ea898f371c26344ed999e3352265c4cb1125134667e8cdf0c023422077cc0f01de2a3a267c94f07c62562265c88f10b63b9c44644c9959e096c4db44c79db22f6a032cabf17b629fc0328bae898b2f6c5c88a7f157e32644d044bf902619320cac56b08e61a1c34f82dd032912d61b2866a89632e7c5c78bd70a5a2ee2254c039196a005407144a79b862f5a0a4c6b309e603f40a44147834e051a1fecc6107fa3cb41ab8770891b0c447e9848c894b163431a8a8b094e173a248c6ad059e228a246c45f07ca0cfa244c8d5027a2d0a241c47f09620e5c293446d8dc2364c82644078d1e1a4459c43c98d2213740b0438d9ff601c42308584862b0c5406780db034d00a60148a5a86e3101c0b041b994a6295452b826314a100a60148b088273209441387e908d900a624686cd20de01dc34190b301ba12d41e48139095206e419684831216)) (q (ReplayFast.packedGroup 6 0x2b84443838101c60614294802b0a4e1a0c3f28403108a051461381bc828b22142738b30805700e401581450416094a1a2c20901d6401426a90cd110d03ae17e83c701b203340c783450a72081c129824f009e03aa1a2c20b20e6093a11ec1d1040e2d4c0e340e581ca082426a8367200a221c2a6818481cb08241e386b701ca036435682df019a0d1488a820704790d16356833b831e08f4009868086530c7c126cdad049908f60c78019056e183a072c2e101c908260c0835f078e0ca410481c9005a056c11e4209865207641e3820906ce03ec01682df068a2bdc159833b0d1605821a2c20908fe0ca40ec83670a5e057a194c3c701f600b41948af705660b2a0a2c4d302890c1e183801885970b2c0b04329878e082406980df01f600b416f818f1a460ca429383448653037406f83ed06510d1661d86c1104a1a0c3f28e5f0da22ab219dc47f060a3fbc86b432982be0c261038300860f0eac15b8ffc85f3101c0b0420986ce082211ec74d0a7605843478b54841306040ad835f04120f1c016823d15c21a0c72f881d02c21ef43478c570f6a309211ec209078e00b411e82cb9cbe1a3c5b1420983020d7c104427da11e09f2143c5890ba108f601686c1104a1a0c72f87e505961b445758ad5050e08f456342658b2e1daa104c265078e056c01686830412209469286c10cbe198c40e87bd05cb125459442098f761f94368820884cb0f1c016868305c2099436990eb05ca1efc3de882d1a4a1b0434889c721ee311a172c2e505f2189460c90fb18810be64db90fb13890b963108629137a43ec4e5426584ca0f1c01686830596209469286c107f6198c348881d0f7a43ac24a8c0c859700b434187e5054b1b4436682c315a109961e390eb005a099469286c10d2211446064265805a1a0c41287e50da2197c1528683104a1f94368802d15422a6c5518263153908e61bd909f22290016183833b0cee0014860422782b608e4113423380521b4c368865f043e08cc7b68265054b2a8c143c6c102720e9c7a58cfb0062396a132c37d09b2138c56b4239a1d217c42f58b548103087c35b868307aa056c3f2882507b23d34089808106e908ce572841a844f0584347869314d1087e36786d1153d08263678669092a2b2a0dec88109ce2cb20d4c4d509ca062611390d882cb40c442d411f831e0c1208dcbd517020f8c5d84117875219b488e40a7893e041204bc52513ce18844ed406588be108c119810c80a7152c256402186be0d9c1b281171eca42d405380530e86055403286c909aa042c1c382f304420bf406680d9025e04c481a821f04a601c400b81a9088e3b7428a8097011e39ec4bf85cd0a1e0f5c01085c3171500862d785b31c3e376466585c7086e008208bc053214e179a053c0dd00a5025e6758df31c4639840c5801f1086025c381405380a600e417e80a700ca0d9c08b8105093e1b2403280a705fa014c01c85e7022f27741724105802213c2029c2fd00ca0414015903500a5041617e8367020a44e4053821e820b0bf42e0835f020a1084020410580ca0bf481a836701be034c2e0835f00a6010479781050add044e26a81650235029e7b2806506be0d941b38557014e045c08981bd03ce07941dc83bf072e029208bc0291a1e0e1c2b181a309ca16940c48df0814f029c089cf650879043e0178eff1196014a053c36500ca0d7c2ab8f6506ce0be417e803901a6127c8569035068a014c104801920c60e441d590d9217e029a084c19f0b0903ae83982d28157037c152406586be0e1c032826502aa02ac07590b5021e31e41ed84a71d420d941b3835f05fa00e40898eb302120ee4278838d224e154a084c0d301ba096c082810909563652089c4fd09ee12a2087c2fd07d103ae055835f02aa09941b2804103ce0ca40148bd5079a129c5e789a315022b042c6823881570bf41b2843d216a0d7c0aa826500ca0e1c1b380eb0d92129c63c84fd09ee131c0558109a17e044a075c365087a42d40ad835f02aa01941b380eb0d8a19dc34584a11cf6042479d857f0a5220ec58741098d8a19d408485e30c220c24705826f0b0a3c4c12640eb80ca10f463c90b506be0554132838706ca0d9c27e84f701d602ae0838ff71cf625fc89c802b1e76014c2888083015609cc4078287021e378a075c065087a13dc27e8c79216a09941b2836706be39ec0aa8387217e03ac08f82cb022e144208fd139023e15dc89b85230cf614e2165d0bf002239ec0aa83870a22159c7fd857706ae108c1fa82ca887b0d7c02081e7221600a45864133851204cc1dc43e9a16a0d941af83e9216a0d941b3835f09ee037412d86c50cea10f489b86111e26154221ec5850c1e3bf420a8226861318441848e0b08d602cc12643098c22382c184824c884313dc22442e3876e0b8a194c16b06520d941af83e9877216b4278432984ca019406f80dd04b60c0410f8edd06510cbe0d385be84cb0d7c7b290ad0081096e06e849f1e76172a08bc1170af6159a0a2c14504ad05460f3816a80cb0bf4032413595d2096c4ed4133877e19d41f64119884610840568fca821314e430890730aa101961af8387065e099421e81090052019485a8bed09fe04cc6878eb280cb0cbc084835f15ee10f41328065070e0d941b382b302aa04641d384f107d6449c2d884c9103a1ef424b847508e6) (ReplayFast.packedGroup 6 0x59c44540258d6e007c00b81e7005602ec23c803905be0d9c07180c306be00941d38af7005a1a0482f868b20061b0441287bb09a20be200fc017003e3c32018ca210062396c038841d010a3dea00fc01703ce00ac35b802d004a02ec1af82df0d5a05d400f80cd075a00e40d390a30031007e1d681e700721ab423c83670a16038c180807503ce11e41ff85a3044214148018e2d1cee06b400f82490a6a3a4c0318d60803f079c71685a304420bcc12b8d05027e007c70340bb802e3c3400b81e70176037401c88ce81770d9c812801703ce00e406980a7834e16f203ac67b06420c642844067843e058200fc18b003e0752032c2e31511017e41e8d68808b05ac014402b805200960a8801783020d7c02283c7004a01d4032802b01ba0d9c35982df01be034c02f8835002e034400c405f81a6037c03383670d660b7c02f8017802e04ca02fc6b305be0064103805f0635019e1b386b305be0b3c87082fb06720ae404482230696107c20e8ff700ce0eac00c8f8902ed00ae01283c7008a01d403280bb06ce0b7c0bd8113014e004489c802b07f902ee1b3806500ea01141e380bb0ac6044e16f8011227204140158381144200c407140bb80ca0f1c88a820b02220f1c16f804500ea019488a820700560364359802521c20ae4144820b06961072032c02500ea01941b380bb09aa051418880dd0226067a0a2c0dd14c104ce06f80d3060d019601280750d6e02ec26a8bed062240140cc819d01b201c40324113859a05e205dc04507ae0f1c022802d01f62bdc61d816080eb01141e382df0d6e3a0c03a80fb01761acc06e816f026613540a2900f022506162c381b082df1acc0b7413395ee00b416540bb82660f1c03a84d501ba011407d835115ee3a0c01680bb0cee12841d3868302bb1dfc04d8bca81770f1c03a80d30266037416f80bb20c904ce07d8c3b008a2bdc1e38e83005a058205dc4d5078e081c16f814480eb0f1c05d804501f62bdc03a81c91d0608e4016843902c21984347855b16a901d607d83c705be0d9c022802d0d6e02ec3598075040e082c08880110b42417c09984d509ca06141c484bd06f104ce7418af7059504461c4837a8177011407d83c7005a04cc61d8af71d061a0c05d8111084e3ffc7e78833103e3b8c3f887ed02ba12941a08b72817730ec05d4133878e0114741836701f62bdc61d802d026604442138fcf0d0620cc40f8ee30ff21fb40ae90a1143e14a41f0800282bb2dec8738b8c82670f1c07d8045005a02ee57b8e8302c1011e341883902c21efc331868f05c9011617e804502660f1c1af804701be034c18481d8808f011409983c706ce0d7c05d80252272072c1a680750cea1842022c3c705be057402280df01a6063c6914045878e0574359813305be0d9c1af80bb004a44e400881cb00ea01143098efb0c9d011689c81cb21aa011c022407586ce01d2022c6b704160e241bc8045096e41ec11181a906e505761e3818d01be04cc18483c7031a034c06f80bb031e30ec1b3835f1dbe00643078543072e128426a802d15c21b04412873b05960bd40ae418d82660f1c05d802d18761adc8018573053104ce1e382df06ce0d7c01280d901ba03340c681bd031e076410381c704de0d2c32a83a50266108a0ecc18f07da00620c6c0d905be4454103818f031906f605d835f004a0f1c16f836701b2037406681bd15c230ec10480170b3e076477d860e83b300b4307909d03b108261af83c706ce036406e80cd0396143a0ecc1e50d6e2fb436081d902c1079610a858083b3157437f85a68397382c7a89071049a09820dec18f047a19dc86b83f307e2006410381c704de0e241308dad04a102ee01280bb078d03ae2ac86ea815704c4129402583020f1c012820909aa03ac05582fd08fa034c06f82df1a4612840c7839b06121682055c2fd01d60f1c01280df06120f1c10484d5004a0d9c075835f01be034c0de80fb01562984180825b0416095c1698fbd030906f623f845721de0c24831415d954612240ae414581a6037c00c883d015503ae06e80258302009203ac2df06360d7c80b8328804b0d7c1b3802480570fac2d08d1e804b0f1c10480fb00ea4014359802b09aa0b7c89c80110b421a0468f8887030a12f425d8025212901d61af83c701b2082426a82df01d61acc88a80fd019a081c03a821681d70f1c01682090056044407581c9039503ae1e3802d041200ac07d8367028a044404a8af701b20acc26a82df0d0606f413c8fcf084e03ac1c681d9172213645d041d98c5e1e6421a40eb884e3f3c08882b300f203ac1dc81d90c5e38c475c8e791aca0a0c204899683b307642c5858916bd03ae61d8af70d061f9440e88330fe621143de8f5f01d607941a284a516790d16341881d0f7a31642148c4d08262bca0f2cc7118be30bc1e88ce11809076657b8683084e20743c987eb0b5618bc318911d17ed0516015814501f60f1c11c8209039200b408881cb9d4e3f3a0a2c3c701f608e401580d906ce082416f80cd028a06f6103824f20ea405c43181c6828b0acc0e5801921de0fac1f0811115ee00b4341881d0fd63f3c2138d191a7218bc6cb40eb97f2311c7e68c2081cb1ab41c1900080570d7c1e3820901d6401416f802b03b207940c6859d09aa0e040c7402b878e082407280eb200a13541b38011068a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc07180390b81007e00f80fa809709fc485401f800a004416f81931a4500461af82fd000a00441678017003e44e40388eeb043100c6495893310a20474494401f800a0b7c0188285003e084c0af4031800a1ab41678017003e08640df849d099603ea00fc00505be1ab4069906480230bf41b280050d5a02ec077804b023e0b7c0818011002e1d4428182b305a200c41598077003e0584331869122822c82018c93b00c6020404185c5039a01cc70c4011800a0b84002804b05be1ab405d80ef0206047c0088f290d02041401841038022165c5c48ea280e3040c002404b86ca044c07780bb002e0b4486a8e0b1c8a0d5402585030ea2349c48581330101012e00282df01de044c7058e4521aa02ec008801705c23ca436c8add06aa0b4409a893b11f201c45b58b670be6012a09ac07704fe242c099c33710b1047e2c7850b0b7d044e00280ef05be1d8c3b741038d5a0b7c09a40ef800a02ec89c86ad05be005c07789130ec60c72077c017000a1ab416f80ef018602f488640ef800a1ab416f9064817703ec00280ef01a60b7c08180bb050a3bdc069800505be03bc08180bb0db212746a64103a04e105c06040bb81be034c00286ad05be040c08f80ba8207034c00286ad05be040c34084811dee001416f86ad02061a040c185be8207040c002410f802e3f52081c01702a503be00282df0936037c0698151002e034c002810309361ab416f910c81d7244c37340979a5a146c021400586be0012040c9e3139a10344df407580e62daa02ec0cd01b20062025cb1d08aa2cba01fc953122222d44a784cf12be01741d48d4a800b0d9c02580050d56043c01f82a90ca1012e0258b0c80e70ad44c9404b8096001400b80290b2e3fe41558e4480cb11d4597404b86ca012c0148b6b009600a4335801712762d8403a8992809701945b58065012e0014099804b1eda2d4455588db168e0204597868700e50206032801701ba40da025c065002e025c49d813305a22aac5b08b51132629bc58e86d10bda07f415a844f08561a14644804b16b5019600b8191000a0bec0408097000a087c07785f7002e03ac032832d04ed03be04086251c2903ae341881d0fd60cb40e189711c0229a2040c00505f6005c04b890b0c4a102c3688683103a209c04080eb02861a4c0b0892b09c624c2075c91d02823d32040c097000a037404080658b22019415e409786320012041cc1b0576310a002c0050d52051202cc1cd0ab500161b2800480930ea4149400581f6001417b84b280430e5c0c7401f80ee0a92002c021002e0014024801f00b2080c5ad893b15562cbc368818a80b300a40e2809500b2020c0e1832d05ea06e4368837081070164499892b1262098c494401f80920014010801f008200a40318b5114de2d8459f8aab165e06545b34041838a020a00fc0170082007c0bd866b031a2d844c98b6b00eb2d9c2f681b0803f005c020801f16a22cfc5558b2f0d0e1e9c2b5404b8482086a020c0290b2234ec1ee81a9012a050c0b086d105862a72002c0050042005c07540058042005c024804103a6080c02581ad012e0012025c2030a4e01d4002809509d90106024802100820364066804b01de00a425a818081df16b419d8ef707bd012e02480210096007c0c0404b809241a401440418092008485f85030ea201044c98b6b0a8203bc312813c8083005c02480210ea2087c0a184ed07aa18942294021808205bc02582fd0006072c010845f03ca1ebc1f24021839600a40b7804b05fa000c06e84b500421702025c16f019a037406c81cb00960d0c17e832f022607aa0b7c16f03970bf40b541bd837a13a426e8854837b255c270885683630ad4316864b101620343fd87f5147a3bc452c418b8316264a0d6c01704663b5411341a98322067e31286231301012e014804a831729bc5b08b3f15560b7434e858912f63802041c5910cca0afc0c583f10105063e7ec83f6831b00a449d4083810611a4840418b8e3e316c13940eb8ca2193c83580b320da03aa0c0c541168e2cbc46d8b3f15562d440fa8687053505ee1f782be82ef25b4315861f1ada2faa00fc01f1362188c4f3416f802e00a481b41518e0e08320a2c42f1a5904f63a888390a8a1f24547889b181e30545f18c1281df1a1c63e80ef113504d63b1831e800b150440e8005107104ce3128992825f069c015c05f0b7d00163de87d3000a04d4097802b026504d647888f50ad623fa099cc390ad6314a097cc0f18263de460a400595a62b642b58ae28007033406c80050a9204bc0d385810b7e10540014021874e00842a0881d0f7a2cbc47e849680431a1c5c9401782660084286801682671ea400bc017161901d63338074822719dc33a85bf21ae322c831410f870a1b9a068ce8317e63194574890318aa034409e83e30cb5034609a8c6481770cd415b90d8810b1f6c44140758d9e1b44334853b158a045c565407180e222b2025c99311b629bc58e8b3f15562d1c0258b6680e3306c62188fd09b64502031c6d10d9a2bd2015c07316a1007e31586251805005e1b28181002e3c3400b90a7003d009661d907d15ee1a0c3608825104e1eec268881c803f005c05d81e7005600e400f847906ce0d7c07180bd004a16f408790a511560e22012c01703ce00ac05d847900720d9c07180bd003e0d7c01290a52092) (ReplayFast.packedGroup 6 0x7c01080770d6e006c1b180750106438400980df0661020e60583b107760be203ac02102d6007c02286b700361ab41dd83a700ee32a406f8bf5063241f401c404780fa011c01c40738706082c81c401f8042007c6da40478d6e3fa402386231f29007e04c804500ee1adc03a807302d603840748083080e007c1d88430803f1ab4173837f1c060c7400f80c481d301dc04184071dae038a039c075013213e40b58073012f025c1a380e10d06207c3ff8b0b16122bec5838713160101ce022830b00ea05ac0108045013201cc03b80e901d6029e36580a681d703842038683103e20cc3fb8ee3161e2bfc0758b0881d301d4022802102d6038404c8073080e01dc071c1611cbe029e3668b6880eb0264022802100ee020c20380a71dae03a40b5810300ea28b4071869b07760582071c6b7152a412c80480e3079101d635680970222127c03a41039dae2bdc08140e9804202640228083014e3b5c03b816b01d228b408140e98d6e011404c8083014e0f7c00f40a7808a0264041802100ee13e4053816b068e04442488683020603a440f88330fee3b8c08241118d360daa081c40702c203a635b83bb0d36040c54a40a7813213e402280a70d5a03a2053c021008a026404185c1014e0d841d7816b077628b420380770d06058440f88330fee3b8c08289dd1dc9041620386b7152a412c7d180eb894a2c1a053c16b014d007e173847f019e0c144eb801f0b260edc07740a7876e03ac05341038c3a2bea077c4571dca141a075c14b0905020e277808280e71cd403940e38c3a3f72070c0e1091e2d92070c6230c322c6201cc68300722094360865f18c500e63dd8038818700846da4013808a0b3c356802100ee1adc07e90e10026037c8048bf5152a030c36685bf074e11da06fc22300c5004e010828d0666022481a801281a315ec32740998b82008404c40c38cf60e8205dc47d075e0c840204097a1b2115c1cb8334810711f41258ec920c20ebc250408185d2450a03ac5bf0cf619f4092910c80e73a3423e84eb1a520c84070406384ae233c01785c080c306942de404b81fa13cc0484047808e25bc3158a24808f188c312896680730f2c3f2402186ca0d9c6aa8020804b084c8a181b3154900861af80710b82011c21c8039004e05ac01f80250d1a011c35b807719fe20943dd8021075a0ed407180c30642097428440218d6e000c57b83a7002e3d24010804b090a43ba025c16102ee25b46b689a70c3a274201cc16b007e009434686b700062bdc00b8057008e01dc2829003204a0ed407180bd002e012c0d187db00722162012c0750049012e22f8311021244dc7ae8178804b00942df804b0b2a164c02e404b808e10e403b80252216012a012c35f004a05ac1d380270d6e000c0238077010601cc06c809709aa02ec1d680d117da117c18880810242018c03040d181b203f41bd803d807a0e2205dc077004e011c1d3816b002e020c03980971916111483e4097802e1adc001814d0d0633fc41287bb0fca1264487861f12a101ce03b80470d6e05ac0129025009613548018887053a1232025c6b70006005c041868d029a01cc0b0402586be011c00b86b7088e05ac1d38027000601dc13c804b075a025c2228024812f011c04186b70b7a19ec0138077012e1354801832100a9025e00b86b7000605343418cff104a004c3f240838d6e000c00b894c80970b44666804a8103000c26a808102222fb2040c1e506220e340ce8281083d01d619b887f10fa0e644404047808e037c069832e808f0d7c02380270d62163c23c82df03d5011e1d780470d96037423c868302d60cd403a833710ee21c443f834110f901d636580170d0606ea039c0170025011e06e803f8d6e000c00b803f127901061db83af028d00fe35b8003066e2212013c35f008a009a015c4df07cd0046787860e801f25540e689c0800b01d449d400386ce0d7c0158eeb00220014001802b21c203f488a80dd059e0b7c3568017088a1ce4044910d0382121430882b90482003c2318170801f005c00280110006037488a90e1088a0b7c07e86ad221a0d9439c81c10c22121415c8319048211c40078079061e3044741820315ba010401f80d12282207c6118a1d137d010656e8077008d004e485861f126d000e0158eeb06ca03ec00282df0006077c0f686ad0022005c1678f8502b20912001c02b000a004416780170006004c120821880731b040b088250c3e1eec2194013800a033406e80d90d5a0b7c009804102ea069c0e381d08027001435682df025d000e008800501ba0b3c00b80390432004c0018c5a8073001400882df00561ab418f8125092100ae07d800505be00e469b82fd002200e400280dd05be0364066836501f61ab436c858f0056025c0ba9143083100e601c8005002e00442229115048203ea01cc03901f5004e06e86ad00260c4c373401385be005c0fc910d0026244a01cc039000a0b7c00886ad002e01cc7c38f8503da07e404380f90dda3bdc0d3819709161a02039c01100e3036406680a680c7084402e4039802e0014008836505a21ab416f831f02460c8a00fc1a703a10046008801f000a03ec35682df0b1e12bc1de850b03da16fa00fc0050072007c3568017227203aa01cc017003e004400286ad05be348c0e080ea803f0bf407d801f000a004435682df063e)) (q (ReplayFast.packedGroup 6 0x2072095c6850b460624089881e812f003c35681eb05ce025c14a86148173000405c41199e0e0574129410584160f0205cd03d0d3602e42038095005a1adc36088250f7604ac34287e509fe329205cc369017103e608987e481731a6c76b8407005a1b0441287e9027a03e4174820703ae02e4127825316120b0468c83a7053e046207cc02d01da04f435b83611dae101c36088231dc6036c0a083eb01de0e9c3e380f9169e2da45b2819b020a2d7a07ccd3b0cea03e20a0c02d01da04f476b8113029a35fc77240f981f20504105815882d706f419b8b4510f105a63468ff482bf1acc27980fd1dd213342a683d282a700b472f413ba0fa3fcc41286850336395c07140b599e20d3c035c45901120b1c03580b4810f00b400781c920fa04ea041c4f901be083c358815902fa05b40a9808707120b9c04182370d01021e0438e8482bb0134767415390820ba4772414b805a3b5c1b0814b076205363428ff30336401a0a5c6b104c9051623f83eb02872344772411d805a09ac076814309f2003c0f081d70392083c3588159005a168c0b68edf09423f0c1d381890239050e00781c904d63b5c3a640f982820bac07c88d2828335fc00c413d9dae003c0e4813b862e1d3209ac38921a1041668a810482571884021cb3d21f62cb2013c017001e072401685a3004e04ac3658042825709ac013855b1e6a16241d48b28823b3cd4089c6cb0d9e2d2203ac0750225041667f882b0dfa1fdc41287e90d1a162430485e11042204431885d10b9e06ac3d5812a81db168c07d405388be014c19f40598c520162062c2290ad102961f780a48103168c1e1407da01e42e203bc2071e0d003e009800f1609012629b8076806b1fa44058f24804f101c7ee82210d0627dc5898b1f162e2c6c36586210c620ecc1bb87930f0e073c29e853f1f31008e5888b1303ea09c2007c00f15f500460118cfe801f0044013802d0d6e012401a8017000603741b2807d012a189c08e8e5f001e1d3203ec35f0d6e000c1bd8143222900d601a80110c4e009c0168e5f00fa3b5a03fc9ff079227ea03ec627004e012403e824b0a5220c41b69039207a3b241e286830c4e1b2c3f287f303f501f600880270c4e00b46058e5e809300443138027005a36d400b82df007e1b2c72f86270d0620743f584d5005a221c03e81bd066e012443c407d88fa348c2508587229101261e488748023004401ac013006a2c3a023c6ad0dca1d842a782d4808700b415386270d06047426c8105167100c60a480310c4e011c0ae40318d9e087c03f8b48803f08044264011804e00b4313801105be007c3658683103a1fac0188e5f09aa0d7c00981528063055c0c28d22803f009c00886cb0c4e1a0c40e87eb008600c406c80cd018a1b2c3138683103a1ef43f5802d06ca0d7c16f801700921ac40ba808101da07d403e801f1306355c595407d926e439c4954031802e009c0168031066e21fc87388728063009c0168013126e162c01840438022009c1af82df0dae01f406c80cd026a165c236802500320e8c0214135804e004403e80c5005a0d9400b80498d96189c341881d0fd601244c1892b1c022ca2062c37b018a0abc88a407d8c4e04d4013401f8752125a008d03d0c4e1a0c013802d1cbe13540088013003e36d403e840f02be0db4418852903422bfc7db8b0080fb00b431386cb0d0620743f5836102a1007e3138683004e00b472f84d502d200460138627002200b43658683103a1fac00f813b00fa397c173814102960b9c0168e5f061a0db4418852909aa1044243839f1e0215f209dc6b717ea439c54a407d804e00b400886cb0c4e1a0c40e87eb003e00b472f84d50dae41f407e81450b52425c294854b029a022200fc07d21ce007a008d03d004e04ec00883611b6a04f400986b1041e057c132413d8d96189c341881d0fd600b40a8413ba07a009c008836105ce189c013802d1cbe04ec0a0813c8023189c3418027005a397c26a801102d3004c6da815302bf0e54764415383121b2c4648a9915fe104c5804151960e27d463a897e8023009c09d8627005a397c26a86d7029605240a2867f0cfa004475e40498d96189c341881d0f7a0124202414d9062082c0b4414b8c4e051e83e8e5e828b3c1c1868143855e0e2209ec6cb0d0604f44c18049131905061078f0720f904f636586270d0620747ab813d039e0c0c2ad413d93f20124501413b8c4e04d601684391cbd04ce356820f04c9009e0998027122d04ce00b90b2825f21144058565104104962c487eb0fea3d6c30441238fda381208fc1cf0e9904162c48105009104761d48038822f397c0238039054d01d63a68e5f039e01d2089ca3f1462098c5144111904e43da087c4e71cbd04163348116820702b423540eb906204ec72f40c5818a4462023c5a3008d020e2cd808281d300541c040e1802e1112040c59b0101037e24082f0818b3da400140c38d9a0d0204cc10f1ee1020e176826880ef11ec76d407593a626cc13189c0808f0ea415340139aaa004a022c19f1321007e7c68a048027030c00980d7003d00be1b183b102c1004e2e0801f06d200840b583bb074e007c0228077002600bc1b18c0b076205843478039165100be023907d1b6a0664017404786c60ec41dd83a7008e066417c802f991613cc07e90bd005e09d47be401382d6) (ReplayFast.packedGroup 6 0x6640bf404d809a061a023c2e106c61ab402385910b5a118403680691d9e032c02f40778a1a300201ac03500e7143482d40359606016c016850d012a01cc167807721c200d4111808901f60a8432b808f180225fc5838b09016202b4347861f0e5e42f203bc09500e600f4049805b1dd6101c016808f1dae25fc28f8b0880e7016c04b803d00fa143404a8b070d1e2c2c4bf8625180201cc07e810b00ee023c251802d0d060bfc3f2816110161354605878100ea092c06b80db01760fe42338afb00f214a41a9844f223e06bc04585710c660d6a04bc0950d5a00f44b5805b080e00b40478b0b1dae30744bf409580b600f404a822b054200b42868c0112fe2c1c050868f181625a40714095961e016c01e80970d1a1b2c31e802d0d063b5c01d897f15fe2c1c7f985310e7a209423787e10c6e343404a4097961e026c01e86cb00b600b403e8b0b12fe2c1c31280968137016c0168683011e2c2c76b897f02223fca04bc683012d0266360882b0dfa09f204bce5f0fca04ba04ac173013901f6286807d1801024e35686e70cca1b9415f837f2196110c28d855880ef01ac147807304e616441ce853308963b2403b8424810f24cc1998a0080771ac44b586b11aba355446b803b216d020e1d382bc80fb355410781e908b501de2d68019067a0ed4885407581be03040f79026807b007458240158c4a1d646ed400d801a005407f803d195501be1148e9480b71434586405381f62c3a01fc6210be61a543188125101a192c11a80c480571a14310802a806b083c05f8d2d059e088c1a98653015a0952018c6a7161900ae365863101e9009e09681030b090076286801c803f13ec78b401d961a009c016801d0062005c01f802b066e242c314801f021e24aa00fc031002e00ac19b801f05be00b401a86b308fa3a340ab80d3074e049c04d8936806b009c018801700560cdc4858629003a00fc34686cb005a24b4270816080570074437401f803a00c401f86cb002e009c016801f0056209467f8035110e2164428847d0c5207342ad858720bd00d619b84e9126100ae3428165066e247c485401f803a00c401f86cb002e009c016868502d633fc412882d0fc600d400f891f130a26240158858806b0d9c018cdb5003b00d435b801d00060dec88a82af222d007681e801d004e00d40168685006205240af83190226013c049881f0fda0542027c4f300a500c6013806f006a168c013805b005a302c07d804e803b40f401385a3006a01ac00e82d7001d007601a806b004e0bd42d1805b01fa1acc016868500ea13cc0a4815f0b52066407483190b0642f481d801d009a14a400c8089041640e46e5836d036620c42968031163d01d601382f50b4600d402d802d181601dc076807480ef009c17a815280d70ba403b405b80b61cd412c82e904263c1a02dc47d01ae1acc0078037013100d601a808306ce1adc001807d004e00b42d1805b010e01ac314870b02b6260c4c28995116e02941af847309b2261c4be86c10a6e3342035c03500b6020c83e806a810f020c013802d012a1b0441287bb00d618a44c189890ad62612035c02d004e01ac4bf81cd0e9901ae35b8003002e058472f86d106be249202dc0dd006b00d42d180fb004e00b483e8ff3010e2092027ce5f161d00d681e804f01ae01f4013803509f2117c1338311067e0674086828106d6048402d4035804e01bc01a8407005a3b5c3608825004e035c3428139074e01ac07c807f86160daa035ced7006a101c027807d004e00b435b85a301b601fc03581c903ee1edc0db9121161101fe105820701de0d2c7d6406b8156115a01ac02701ae01f401686850d62083c0f99093006a029c26a8ff3104a1c2c07c404fa07a009c06b807d00fe13e4133820700d6013c0e480b509f2099c10382e90d5a039418f8459012d02d65878aff16160ecc583404f849e094c7a0804f02ce098204bc4f90242161203fc02d00fe009c04b407f9dae009c06b807d005a168c053815b016e047c01680b500fd02de4c28989130e1b3c1e440b58226436c05b40a788fe05147e18142812f01bc76b84070d8220943f48150810f25fc047903080fb01f4016802705ea168c83e811715f501f606e8027010e035c00784f90b4601f425084811dca06d40db8dfd0242035c27c85a3004e003c03e845703920dac17a802d012e053c5f0836d06fe044c0758440812f009c06b836b05ce168c00781f109f21ac4107876f21b604dc09083ce810f00b406b813c81071adc0018168804f0d9401340358d6200d2013c0271b6901ae35884f9006b05f42ed821304cd009e81e8027006a0b24358820f02b2093c0f08348806b009c358820f02b200d42ef816d023100d61b48035004e083c358802d00d6020c05a82650275020e03580ed010501ae08e8086806b009c10780ed0295009e000903d0d360da481e8027080e00b401a907d01da3fcc412882b0fd21fdc37e806b03922c2c5878b070c620a1c8838f2480d72c2c2268b06806b036c05c806b09f2037c7728ecf040e075c06a824f04a60ac404b83a716162c1c253803504f5025e0ee84a080d713e406f86ad0dca153c03580e5020a07847674027801e075c0f080970b4603ec0134097801e072413580b9005a1a1427c8edf1dca128406783a720c60e6c2db87ed0fd6025c095826d014e))) (q (q (ReplayFast.packedGroup 6 0x153c111401180221944001854b0445004681f864e8007193c3288011002611742329045000609742a68575005a0fe482d80190976130426180911e4216f200cc5dd16c2046c2e4400388ba000c2b0401398f2193c75d903e802300b4007400b81a2002c2bc864e80170004016833f0afa11740088013001600a432882911e2a081411180191295004e327857b0d91002e846800b00e20072005c64f0af2002c1ef86e4801700b422f801d0af215ec22e819d0112002c4f0905b058a018a005c01d0332053c016801d08be004c6aa8b610332002c543802f144e293451d8a0501860f8c31a8ca2801715e422e845f00160a5c291402f88ba117c5b78b670af22d842bd858d0c6a2d1c58e811b005e1874302903b0ffa29bc051806505b100be5b38b47167e012458e402d84ba00b200fc01f129500b600882be8057005450440278002296a012c0012276249c00b80c8803b00746004023a1ba1c5a010c017003f000404f400d80022c2c00689f5002a296c193886f00422c143a18aff0c4200540008a5b064e21bc3218b03011e007c57e84d70575007e3218b030f522c3c00f802b160d00864fa80150002296c193886f0c862c0c19289270f522c3c34c86890e862bfc2988021160e18c41bb86250c320d62010c9f51eca005600086c6801b000452d80171616023c493801501f62c140298685007e17cc34c8b0706ca25fc0e682b5004218bc58485970019005658581ff0002005c04f8b0d124e44ec01284d509f613d457e8aff0d0e1a7c00a8f65160d005600b8927056a18940118b030002027c58685ed004e2c3c35080150c5a3d9c74b8b090a520afc33284bf17ca0ab42278559070a00cc57d4015802e249c0478014804f005c49385ed0dae18c401040258002005c04f8b0d124e3c6458786991e2e2c1c31885ed00432c3c00b8927000200844048ee30baa1b7a011c001002e027c58689270c8644ea010c6251bb5006e118824319a5004632781150b22004423291011f95004621d846901661942001c00100062ffa007c001005100363128e110515001681b8017015d00060068005000234fc01e400d800a1acc000800d01c2445407e835f0e8606fc001801a801b0004002803d001a005c01b800e801b0004002803d06be143400186b30b82003402a804101cd003e0ef800f1c6500160008007000a000416f803d0db200442c782df03be0d7c012401180020014358803d00220b7c02e883d05fa1702008c0050d621b0c01140078f52000a002c00106ce000417e8001007a00142868017000e004406c88ce8023146481285be800f005c06e8010800b000401e850d000a0334094400588f200841b280170a3216fc02b83b50a0a001400380bd004e117c1888109027e05e2013c1a30109008e000801d802e0042002d00305a200148158e928033097c5b3401182022c32000c00100e5003e33d85930d663b3c1c980188003003c00080108037014409a4011801e1a6c00d8077001e00f40f1801100260c5483e8715080e00b400e8b3b004e2cf200ec00f007a078c38a80770022004c18a801b003a41f42038b0b03c6004c18a802d0e2a1b0441287bb00460c2c1d881610c3243ec59540238d8220943dd8b3116c60e3c1d3809916d1007683e8407005a1b5c00e8b3b167a1864071401d961600b467f88250f76004c00e90fb165100760168cff10561bf441287bb15fa0e3c1d3827d16110046008803100ed004600e8b3d004600b400e850d00222fb4007803d0e2a291c59d8407004f1b3425c4023803a143459f401d961614340088bed003a003c01e8a47005a1a4404784b9161100762868011001e00f45238bed011e2e4c5ea86190575006e0078a4700790046286800f007a01dc0f1831500262c32007c01d00b601dc008800f010e421c6aa8060801f01dc008803509e6016c35b801d02be008c18c80e9001e006c582400f80d6013c007802f05ad008e01a801100ee03f42798023004e008c01a8077002213cc02d800f00d60b5c0af8068805f012c02f4023806a004403b815f09e603a401e804b0099004602d903d006a004403b805b007a023401d89dd04ba03cc01190690775008e83e8407005a397c59880390106038a008c0230022067c1514011806a00bc170803d1356016c03b801101ae41f40168363080e019a017c03d00b6008c00980770022035c83e802d008626ac203802f0b22183c1f980cb0679010e83e8ff3104a1a0c07c402380b600d403b803d0022035c01689ab00460b8402383cd145a101c2164023807a008c021817b0799010e011805b00ee00f400880d720fa00b47f988250f762bf41e68b330106124a011c05b00ee00f400880d720fa26ac0168407004605ec0714023805a101c0898160802300f403b805b005a00d4008800f03d2076c07980430d5a01b403a83bb0266101c022862b004501d683e802d00ea2ccc58086cf228101d659186cf05dd01b61a180c703a1010e83e8ff3104a1eec036819f008501b63418e5f0fca0b0c5984011807a01dc02d802d006a26ac203806d20fa01fc7f988250f762bf4008899500ea1894021407581c605840bd8112802341f40a38b0b0c4a0f340bd8011130d01b627c807480c303f40304069809603a402f4027833242f42c1802680bf02a40bf404d80d602a4279804d217a) (ReplayFast.packedGroup 4 0x2e01080098006007c00b802a800b001400b800913e9001e00589ea800b249c001c00d004e0cb45868005000e000c013832b1eca003c43d888510fa1a141b288590c52048c700400f8d9204c41108f650002008c00280070442000410e801506be05540074015800e091a002c01913e9000e00c89f50006009c1968b0c8007001c00280030e8600545879085160500160018027065a0cac1108001000a25d443c8f650d861ea486e83650cea1a9444285bb10ea015c298802320d6041c1c5855f0459005611080011eca437400a843f0c9d00661928026802b00641188225002a38ba00cce530476090c11f8e0d19ae3c5471c40158a26394c78a806e8027000404040118b1217a402c400580020012007c01b19d608bc720400b960a00260048015001a0094001800114f21b0c36487a913721d0c33a84d5150629d457f88fb05b616ea004c00d0006002400a86c30d921ea433a86a509aa16ec57f83a7071e1eec58788fb1605002600a832710de26e457e400380060974008800f0a42151c1ae800b0006003c004825d00221484000864f0aea11940098e8b0049004e0788400801f3d3c007401188fe0dba007c25d001600b45118fd10b01000e012802d001e000c27e8b0c8007000c005857e8007000c0b1801101ee195a008c0030022)) (q (ReplayFast.packedGroup 1 0x1a14314800913ea1b540e787830a1a40b452d4009800a2c144bf808f002e004449340079eca00060008b0500260022000c0010012002c2d1807b000d) (ReplayFast.packedGroup 0 0xe2c1c006800100061a6c49340018002023c4bf8005160a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28881 : (runProg 6 (evenMask 217) (s28881,get4 s28881 0) p28881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h32 h36 h46 h64 h74 h79 h94 h96 h100 h116 h119
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s28881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z5346 u32 32) u96 96),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1925,Z5749,Z1925,Z1925⟩,⟨Z2735,Z7476,Z2735,Z2735⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R Z4835 u32 32) u96 96),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z1079,(R (R Z5452 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6277,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7708,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5043,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1343 28),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2290 u100 100),Z6874,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3351⟩,⟨⟨Z758,(R (R Z5236 u32 32) u96 96),Z758,Z758⟩,⟨Z1594,(R (R Z5661 u36 36) u100 100),Z1594,Z1594⟩,⟨(R (R Z2504 u110 110) u128 128),Z7224,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5368,Z970,Z970⟩,⟨(R (R Z1975 u110 110) u118 118),Z5780,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),Z7533,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4874,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1119 94),(R (R Z5514 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6639,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3045 121),(R Z7781 u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u74 Z573 74),Z5100,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1392 u92 92),(R (R Z5608 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6942,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R Z806 u79 79),(R (R Z5255 u36 36) u100 100),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5677 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z7283,Z2556,Z2556⟩,Z3611⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3880,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z989,Z5404,Z989,Z989⟩,⟨(R u71 Z2016 71),Z5804,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,(R Z7603 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4945,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1209,(R (R Z5530 u36 36) u100 100),Z1209,Z1209⟩,⟨Z2232,Z6773,Z2232,Z2232⟩,⟨(R Z3092 u64 64),Z7833,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5130 u36 36) u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1459,(R (R Z5624 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2423,Z7001,Z2423,Z2423⟩,Z3458⟩,⟨⟨(R u65 Z853 65),Z5276,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R (R Z5693 u36 36) u100 100),Z1763,Z1763⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7379,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3715⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4786 u32 32) u96 96),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R Z5434 u32 32) u96 96),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2071,Z5854,Z2071,Z2071⟩,⟨(R u57 Z2939 57),(R Z7658 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z487 74),(R (R Z4992 u36 36) u100 100),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u121 Z1268 121),Z5565,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z6833,Z2252,Z2252⟩,(R Z3234 u64 64)⟩,⟨⟨(R u74 Z679 74),Z5184,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5645 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2453 u79 79),(R Z7032 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3506⟩,⟨⟨Z902,Z5307,Z902,Z902⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R (R Z2664 u116 116) u119 119),Z7419,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,(R (R Z5350 u32 32) u96 96),Z947,Z947⟩,⟨Z1937,Z5753,Z1937,Z1937⟩,⟨Z2743,(R Z7485 u119 119),Z2743,Z2743⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z4840 u36 36) u100 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1092,Z5462,Z1092,Z1092⟩,⟨(R u121 Z2125 121),Z6405,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7720,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5055,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1349 28),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2294 u100 100),(R (R Z6883 u116 116) u119 119),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3357⟩,⟨⟨Z771,(R (R Z5240 u32 32) u96 96),Z771,Z771⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5665 u36 36) u100 100),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 Z2509 57),Z7242,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z975 28),Z5372,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),Z7554,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4882,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z6718,Z2196,Z2196⟩,⟨(R u121 Z3055 121),(R Z7785 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z579,(R (R Z5116 u32 32) u96 96),Z579,Z579⟩,⟨(R u28 Z1398 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,(R Z6957 u116 116),Z2401,Z2401⟩,Z3427⟩,⟨⟨Z811,Z5262,Z811,Z811⟩,⟨Z1729,(R (R Z5681 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2566,Z7314,Z2566,Z2566⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3885,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1002,Z5409,Z1002,Z1002⟩,⟨Z2032,Z5809,Z2032,Z2032⟩,⟨(R Z2899 u64 64),Z7619,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,Z5542,Z1221,Z1221⟩,⟨Z2236,Z6789,Z2236,Z2236⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R Z7842 u116 116) u119 119),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z635,(R (R Z5135 u36 36) u100 100),Z635,Z635⟩,⟨(R Z1470 u30 30),(R (R Z5631 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,(R Z7008 u119 119),Z2430,Z2430⟩,Z3472⟩,⟨⟨Z864,Z5281,Z864,Z864⟩,⟨Z1782,(R (R Z5697 u36 36) u100 100),Z1782,Z1782⟩,⟨Z2620,(R Z7386 u116 116),Z2620,Z2620⟩,Z3722⟩⟩,⟨⟨⟨Z288,(R (R Z4813 u32 32) u96 96),Z288,Z288⟩,⟨Z1054,(R (R Z5438 u32 32) u96 96),Z1054,Z1054⟩,⟨(R Z2078 u100 100),Z5864,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2943 57),Z7667,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4997 u36 36) u100 100),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1276 121),Z5575,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6852,Z2261,Z2261⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u94 Z692 94),Z5198,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5649 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2463,Z7182,Z2463,Z2463⟩,Z3522⟩,⟨⟨Z906,(R (R Z5314 u32 32) u96 96),Z906,Z906⟩,⟨Z1900,Z5717,Z1900,Z1900⟩,⟨Z2670,Z7438,Z2670,Z2670⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R Z5354 u36 36) u100 100),Z954,Z954⟩,⟨(R Z1949 u46 46),Z5761,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7508,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4845 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5476,Z1103,Z1103⟩,⟨Z2136,Z6457,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7727,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z553,Z5071,Z553,Z553⟩,⟨Z1379,(R (R Z5598 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2316 u46 46),Z6909,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3375⟩,⟨⟨Z780,(R (R Z5244 u32 32) u96 96),Z780,Z780⟩,⟨(R u1 Z1666 1),(R (R Z5669 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z7261,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3868,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u28 Z979 28),Z5381,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,(R (R Z7566 u116 116) u119 119),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4908 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5522 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2219,Z6726,Z2219,Z2219⟩,⟨(R u121 Z3059 121),(R Z7792 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z587 74),(R (R Z5120 u32 32) u96 96),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u28 Z1408 28),(R (R Z5616 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2407,(R Z6969 u116 116),Z2407,Z2407⟩,Z3443⟩,⟨⟨(R u1 Z828 1),Z5266,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1755,(R (R Z5685 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2581,Z7337,Z2581,Z2581⟩,Z3677⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4755 u32 32) u96 96),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1019 u116 116),Z5420,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z2052 u36 36),Z5816,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),Z7627,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4983 u32 32) u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1230 u96 96),Z5547,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2240,Z6807,Z2240,Z2240⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7850 u119 119),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5153,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u94 Z1476 94),(R (R Z5636 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2438,Z7022,Z2438,Z2438⟩,Z3491⟩,⟨⟨Z885,Z5288,Z885,Z885⟩,⟨(R Z1791 u3 3),(R (R Z5701 u36 36) u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2635,Z7392,Z2635,Z2635⟩,Z3738⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4827 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1067,(R (R Z5442 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7676 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u3 3),Z5019,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1282,Z5579,Z1282,Z1282⟩,⟨Z2274,Z6858,Z2274,Z2274⟩,Z3319⟩,⟨⟨(R u7 Z713 7),(R (R Z5209 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R (R Z5653 u36 36) u100 100),Z1566,Z1566⟩,⟨(R (R Z2478 u46 46) u64 64),Z7196,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3534⟩,⟨⟨Z912,Z5332,Z912,Z912⟩,⟨Z1911,Z5740,Z1911,Z1911⟩,⟨Z2677,Z7457,Z2677,Z2677⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3837,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z966 u67 67),(R (R Z5360 u36 36) u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨(R u62 Z2774 62),Z7518,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4857,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1110 94),(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6511,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u57 Z3031 57),Z7772,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z563 28),Z5092,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1388 u92 92),(R (R Z5604 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2321,Z6926,Z2321,Z2321⟩,Z3384⟩,⟨⟨Z797,(R (R Z5248 u36 36) u100 100),Z797,Z797⟩,⟨(R u65 Z1694 65),(R (R Z5673 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z7267,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3876,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u28 Z984 28),Z5390,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),Z5794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u23 23),Z7585,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1201,(R (R Z5526 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2224,Z6749,Z2224,Z2224⟩,⟨Z3079,(R (R Z7817 u116 116) u119 119),Z3079,Z3079⟩⟩,⟨⟨Z602,(R (R Z5124 u32 32) u96 96),Z602,Z602⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5620 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2415,Z6983,Z2415,Z2415⟩,Z3451⟩,⟨⟨(R u65 Z845 65),Z5272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u100 100),(R (R Z5689 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2596,Z7364,Z2596,Z2596⟩,Z3707⟩⟩,⟨⟨⟨Z247,(R (R Z4771 u32 32) u96 96),Z247,Z247⟩,⟨Z1023,Z5429,Z1023,Z1023⟩,⟨Z2058,Z5832,Z2058,Z2058⟩,⟨(R u57 Z2933 57),Z7639,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z4987 u32 32) u96 96),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u57 Z1239 57),Z5557,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z6816 u116 116),Z2245,Z2245⟩,Z3228⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5170,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1485,(R (R Z5640 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2449 u79 79),(R Z7026 u119 119),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3500⟩,⟨⟨Z892,Z5300,Z892,Z892⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5705 u36 36) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R Z2660 u116 116) u119 119),Z7402,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3754⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4831 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1074 u69 69),(R (R Z5447 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2093 57),Z6007,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R (R Z7687 u116 116) u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,Z5032,Z522,Z522⟩,⟨(R u94 (R u74 Z1320 74) 94),Z5585,(R u94 (R u74 Z1320 74) 94),(R u94 (R u74 Z1320 74) 94)⟩,⟨Z2281,Z6870,Z2281,Z2281⟩,Z3326⟩,⟨⟨(R u7 Z720 7),Z5216,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5657 u36 36) u100 100),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2489,Z7204,Z2489,Z2489⟩,Z3548⟩,⟨⟨Z916,(R (R Z5342 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1921 u69 69),Z5744,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2722,Z7468,Z2722,Z2722⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z942 u3 3) u23 23),(R (R Z5347 u32 32) u96 96),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1928,Z5750,Z1928,Z1928⟩,⟨Z2738,(R Z7477 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4836 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5453 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6279,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7712,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5045,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u28 Z1344 28),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2291,Z6878,Z2291,Z2291⟩,Z3352⟩,⟨⟨Z759,(R (R Z5237 u32 32) u96 96),Z759,Z759⟩,⟨Z1597,(R (R Z5662 u36 36) u100 100),Z1597,Z1597⟩,⟨(R Z2505 u128 128),Z7227,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5369,Z971,Z971⟩,⟨(R (R Z1976 u110 110) u118 118),Z5781,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),(R Z7537 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4875,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),(R (R Z5515 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2189,(R Z6669 u119 119),Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z7782,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z574 74),(R (R Z5102 u32 32) u96 96),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1393,(R (R Z5609 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z6950,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3422⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z5256 u36 36) u100 100),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1703 65),(R (R Z5678 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z7287,Z2560,Z2560⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3881,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u28 Z990 28),Z5405,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),Z5805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,(R Z7610 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4953 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1212,(R (R Z5531 u36 36) u100 100),Z1212,Z1212⟩,⟨Z2233,Z6775,Z2233,Z2233⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7837,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5132 u36 36) u100 100),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1461,(R (R Z5626 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2426,Z7003,Z2426,Z2426⟩,Z3469⟩,⟨⟨(R u65 Z854 65),Z5277,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u100 100),(R (R Z5694 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,Z7383,Z2613,Z2613⟩,Z3716⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4800 u32 32) u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5435 u32 32) u96 96),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2072,Z5857,Z2072,Z2072⟩,⟨(R u57 Z2940 57),(R Z7659 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4993 u36 36) u100 100),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 Z1270 121),Z5570,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6835,Z2254,Z2254⟩,(R Z3235 u64 64)⟩,⟨⟨(R u94 Z681 94),Z5188,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5646 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2454,(R Z7033 u119 119),Z2454,Z2454⟩,Z3517⟩,⟨⟨Z903,Z5308,Z903,Z903⟩,⟨Z1879,Z5713,Z1879,Z1879⟩,⟨(R Z2665 u119 119),Z7425,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3827,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z948,(R (R Z5351 u32 32) u96 96),Z948,Z948⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨Z2744,Z7495,Z2744,Z2744⟩⟩,⟨⟨Z334,(R (R Z4842 u36 36) u100 100),Z334,Z334⟩,⟨(R Z1098 u30 30),Z5463,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6425,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z7721 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z546,(R (R Z5060 u32 32) u96 96),Z546,Z546⟩,⟨(R u28 Z1351 28),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2295,Z6903,Z2295,Z2295⟩,Z3359⟩,⟨⟨Z773,(R (R Z5241 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5666 u36 36) u100 100),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 Z2512 57),Z7244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3862,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z976,Z5376,Z976,Z976⟩,⟨(R u7 Z1986 7),Z5785,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),Z7561,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4888,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,⟨(R u121 Z3056 121),(R Z7786 u119 119),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z581,(R (R Z5117 u32 32) u96 96),Z581,Z581⟩,⟨(R u28 Z1402 28),(R (R Z5613 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2402,Z6960,Z2402,Z2402⟩,Z3428⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R (R Z5682 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2567,Z7316,Z2567,Z2567⟩,Z3649⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨Z1008,Z5412,Z1008,Z1008⟩,⟨Z2033,Z5810,Z2033,Z2033⟩,⟨(R Z2900 u64 64),Z7620,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u74 Z467 74),(R (R Z4980 u32 32) u96 96),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1224,Z5543,Z1224,Z1224⟩,⟨Z2237,Z6797,Z2237,Z2237⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7844 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z644,(R (R Z5136 u36 36) u100 100),Z644,Z644⟩,⟨(R Z1471 u30 30),(R (R Z5632 u32 32) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2432,Z7010,Z2432,Z2432⟩,Z3473⟩,⟨⟨Z866,Z5282,Z866,Z866⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5698 u36 36) u100 100),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2623,(R Z7387 u119 119),Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨Z289,(R (R Z4814 u36 36) u100 100),Z289,Z289⟩,⟨Z1056,(R (R Z5439 u32 32) u96 96),Z1056,Z1056⟩,⟨(R Z2079 u100 100),Z5866,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2944 57),Z7673,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4999 u36 36) u100 100),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 Z1277 121),Z5576,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,(R Z6854 u116 116),Z2269,Z2269⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z5202,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5650 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2472,Z7184,Z2472,Z2472⟩,Z3524⟩,⟨⟨Z909,(R (R Z5315 u36 36) u100 100),Z909,Z909⟩,⟨Z1902,Z5728,Z1902,Z1902⟩,⟨Z2671,Z7440,Z2671,Z2671⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5357 u36 36) u100 100),Z958,Z958⟩,⟨(R Z1950 u46 46),Z5766,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7510 u116 116),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4846 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1104 94),Z5494,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2157 u46 46),Z6469,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3022 57),(R Z7728 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z5075 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,(R (R Z5599 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2318 u46 46),Z6911,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3376⟩,⟨⟨(R Z782 u32 32),(R (R Z5245 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1672 1),(R (R Z5670 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z7262,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5382,Z980,Z980⟩,⟨(R u7 Z1993 7),Z5790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,Z7572,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4909 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1194,(R (R Z5523 u36 36) u100 100),Z1194,Z1194⟩,⟨Z2220,Z6727,Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R Z7793 u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z590,(R (R Z5121 u32 32) u96 96),Z590,Z590⟩,⟨(R u28 Z1409 28),(R (R Z5617 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2409,Z6976,Z2409,Z2409⟩,Z3445⟩,⟨⟨(R u1 Z830 1),Z5267,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1756,(R (R Z5686 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2582,Z7339,Z2582,Z2582⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4756 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5421,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2053 u36 36),Z5821,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R Z7630 u116 116),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4984 u32 32) u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1232 u96 96),Z5549,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2241,Z6809,Z2241,Z2241⟩,⟨(R u62 Z3181 62),(R (R Z7851 u116 116) u119 119),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5155,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u94 Z1478 94),(R (R Z5637 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2439,Z7023,Z2439,Z2439⟩,Z3493⟩,⟨⟨Z887,Z5297,Z887,Z887⟩,⟨Z1805,(R (R Z5702 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2637,(R Z7393 u116 116),Z2637,Z2637⟩,Z3739⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4828 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5443 u36 36) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2086 57),Z5871,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),(R Z7677 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z515 u3 3),Z5025,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1288,Z5581,Z1288,Z1288⟩,⟨Z2275,Z6863,Z2275,Z2275⟩,Z3322⟩,⟨⟨(R u7 Z714 7),(R (R Z5210 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1569,(R (R Z5654 u36 36) u100 100),Z1569,Z1569⟩,⟨(R (R Z2480 u46 46) u64 64),Z7198,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3545⟩,⟨⟨Z913,Z5338,Z913,Z913⟩,⟨Z1914,Z5741,Z1914,Z1914⟩,⟨Z2679,(R Z7459 u116 116),Z2679,Z2679⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3839,Z35,Z35⟩,⟨(R Z967 u67 67),(R (R Z5361 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1963,Z5777,Z1963,Z1963⟩,⟨(R u62 Z2777 62),(R Z7520 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4866,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1113 94),(R (R Z5510 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u74 Z2166 74),Z6585,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z3032 57),(R Z7774 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,Z5095,Z564,Z564⟩,⟨(R Z1389 u92 92),(R (R Z5605 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2332,Z6928,Z2332,Z2332⟩,Z3385⟩,⟨⟨Z799,(R (R Z5252 u36 36) u100 100),Z799,Z799⟩,⟨(R u65 Z1695 65),(R (R Z5674 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z7278,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z985 28),Z5395,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2007 71),Z5796,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2849 u23 23),(R Z7586 u116 116),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u1 Z405 1),Z4933,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5527 u36 36) u100 100),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2226,Z6755,Z2226,Z2226⟩,⟨(R u28 Z3080 28),(R Z7821 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z605,(R (R Z5125 u32 32) u96 96),Z605,Z605⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5621 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2417,Z6986,Z2417,Z2417⟩,Z3452⟩,⟨⟨(R u65 Z847 65),Z5273,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),(R (R Z5690 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7366,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨Z265,(R (R Z4772 u36 36) u100 100),Z265,Z265⟩,⟨Z1032,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),Z1032,Z1032⟩,⟨Z2059,Z5833,Z2059,Z2059⟩,⟨(R u57 Z2935 57),(R Z7641 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4989 u32 32) u96 96),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u57 Z1242 57),Z5560,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z6817 u119 119),Z2246,Z2246⟩,Z3231⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5178,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,(R (R Z5641 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2450 u79 79),Z7027,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3501⟩,⟨⟨Z894,Z5301,Z894,Z894⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5706 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2661 u116 116) u119 119),Z7405,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4832 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),(R (R Z5448 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2095 57),Z6175,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7699,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z523,Z5036,Z523,Z523⟩,⟨(R u74 Z1322 74),(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2284,Z6871,Z2284,Z2284⟩,Z3328⟩,⟨⟨(R u7 Z722 7),Z5218,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u23 23),(R (R Z5658 u36 36) u100 100),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2498,Z7209,Z2498,Z2498⟩,Z3550⟩,⟨⟨Z917,(R (R Z5343 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1922 u69 69),Z5745,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2723,Z7470,Z2723,Z2723⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z5348 u32 32) u96 96),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1931,Z5751,Z1931,Z1931⟩,⟨Z2740,(R Z7478 u119 119),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4837 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1086,Z5459,Z1086,Z1086⟩,⟨(R u121 Z2121 121),Z6313,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7718,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z543 u67 67),Z5046,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1346 28),(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2292 u100 100),(R Z6879 u116 116),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3353⟩,⟨⟨Z762,(R (R Z5238 u32 32) u96 96),Z762,Z762⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5663 u36 36) u100 100),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7232,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),Z5370,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,Z5782,Z1977,Z1977⟩,⟨(R u62 Z2787 62),(R Z7538 u119 119),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4876,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2193,(R Z6695 u116 116),Z2193,Z2193⟩,⟨(R u121 Z3047 121),Z7783,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z576 74),Z5114,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u28 Z1396 28),(R (R Z5610 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6953,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5258,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1704 65),(R (R Z5679 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2561,Z7301,Z2561,Z2561⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3882,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z997,Z5406,Z997,Z997⟩,⟨(R u71 Z2021 71),Z5806,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z7612,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4966 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1215,Z5534,Z1215,Z1215⟩,⟨Z2234,Z6784,Z2234,Z2234⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7838 u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5133 u36 36) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1464,(R (R Z5628 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2428,Z7005,Z2428,Z2428⟩,Z3470⟩,⟨⟨(R u65 Z856 65),Z5279,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R Z5695 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2618,Z7384,Z2618,Z2618⟩,Z3718⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4801 u36 36) u100 100),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1050,(R (R Z5436 u32 32) u96 96),Z1050,Z1050⟩,⟨Z2076,Z5858,Z2076,Z2076⟩,⟨(R u57 Z2941 57),Z7661,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4995 u36 36) u100 100),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 Z1271 121),Z5572,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,(R Z6837 u116 116),Z2255,Z2255⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u74 Z689 74),Z5189,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5647 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2459,(R (R Z7036 u116 116) u119 119),Z2459,Z2459⟩,Z3519⟩,⟨⟨Z904,Z5309,Z904,Z904⟩,⟨Z1898,Z5715,Z1898,Z1898⟩,⟨Z2667,Z7428,Z2667,Z2667⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R (R Z5352 u36 36) u100 100),Z950,Z950⟩,⟨(R Z1945 u46 46),Z5756,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2764,Z7498,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4843 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1100 u30 30),Z5468,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z6427,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R Z7722 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R (R Z5061 u36 36) u100 100),Z551,Z551⟩,⟨Z1358,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1358,Z1358⟩,⟨Z2308,Z6905,Z2308,Z2308⟩,Z3372⟩,⟨⟨Z776,(R (R Z5242 u32 32) u96 96),Z776,Z776⟩,⟨Z1659,(R (R Z5667 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7259,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z977,Z5377,Z977,Z977⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,(R Z7562 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),Z4892,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5520 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z6723,Z2210,Z2210⟩,⟨(R u121 Z3057 121),(R Z7790 u119 119),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u74 Z583 74),(R (R Z5118 u32 32) u96 96),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u28 Z1403 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2403,Z6965,Z2403,Z2403⟩,Z3430⟩,⟨⟨(R u1 Z817 1),Z5264,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R Z5683 u36 36) u100 100),Z1744,Z1744⟩,⟨Z2572,Z7326,Z2572,Z2572⟩,Z3651⟩⟩,⟨⟨⟨Z181,(R (R Z4738 u32 32) u96 96),Z181,Z181⟩,⟨(R Z1017 u92 92),Z5417,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2038,Z5811,Z2038,Z2038⟩,⟨(R Z2904 u64 64),(R Z7621 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4981 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1227,Z5544,Z1227,Z1227⟩,⟨Z2238,Z6800,Z2238,Z2238⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7845 u119 119),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5137 u36 36) u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1472 u30 30),(R (R Z5633 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2433,Z7016,Z2433,Z2433⟩,Z3488⟩,⟨⟨Z877,Z5283,Z877,Z877⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5699 u36 36) u100 100),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2632,Z7388,Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨Z291,Z4824,Z291,Z291⟩,⟨Z1058,(R (R Z5440 u32 32) u96 96),Z1058,Z1058⟩,⟨(R Z2081 u100 100),Z5868,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2945 57),Z7674,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R (R Z5000 u36 36) u100 100),Z493,Z493⟩,⟨(R u121 Z1279 121),Z5577,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2271,(R Z6855 u119 119),Z2271,Z2271⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R u7 Z707 7),Z5204,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R (R Z5651 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z7185,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3525⟩,⟨⟨Z910,Z5325,Z910,Z910⟩,⟨Z1903,Z5738,Z1903,Z1903⟩,⟨Z2673,Z7455,Z2673,Z2673⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5358 u36 36) u100 100),Z961,Z961⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z7513,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4847 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1107 94),Z5500,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z2159 u10 10) u46 46),Z6471,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u57 Z3029 57),(R Z7730 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z555,Z5088,Z555,Z555⟩,⟨Z1386,(R (R Z5602 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2319 u46 46),Z6912,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3378⟩,⟨⟨(R Z783 u32 32),(R (R Z5246 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5671 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7264 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z981 28),Z5383,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1995 7),Z5791,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,(R Z7576 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z386,Z4919,Z386,Z386⟩,⟨Z1195,(R (R Z5524 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2221,(R Z6729 u116 116),Z2221,Z2221⟩,⟨Z3069,(R (R Z7796 u116 116) u119 119),Z3069,Z3069⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z5122 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1410 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2412,Z6978,Z2412,Z2412⟩,Z3446⟩,⟨⟨(R u65 Z840 65),Z5268,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z5687 u36 36) u100 100),Z1757,Z1757⟩,⟨Z2585,Z7347,Z2585,Z2585⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4759,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5424,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2054,Z5826,Z2054,Z2054⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R Z7632 u116 116) u119 119),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u74 Z478 74),(R (R Z4985 u32 32) u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1234 u96 96),Z5550,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z652,Z5156,Z652,Z652⟩,⟨(R u94 Z1479 94),(R (R Z5638 u32 32) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2441,Z7024,Z2441,Z2441⟩,Z3495⟩,⟨⟨Z888,Z5298,Z888,Z888⟩,⟨Z1808,(R (R Z5703 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2655,(R Z7394 u119 119),Z2655,Z2655⟩,Z3741⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4829 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5444 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u57 Z2089 57),Z5872,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7682,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u3 3),Z5027,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1313 u10 10) u30 30),Z5582,(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨Z2278,Z6865,Z2278,Z2278⟩,Z3323⟩,⟨⟨(R u7 Z716 7),Z5211,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5655 u36 36) u100 100),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2485,Z7199,Z2485,Z2485⟩,Z3546⟩,⟨⟨Z914,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z914,Z914⟩,⟨(R Z1919 u69 69),Z5742,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2681,(R Z7460 u119 119),Z2681,Z2681⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u67 67),Z5363,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5778,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2780 62),Z7531,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4868,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z5511 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u74 Z2171 74),Z6587,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z3033 57),(R Z7775 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z565 28),Z5097,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1390 u92 92),(R (R Z5606 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2334,(R Z6930 u116 116),Z2334,Z2334⟩,Z3386⟩,⟨⟨Z802,(R (R Z5253 u36 36) u100 100),Z802,Z802⟩,⟨(R u65 Z1698 65),(R (R Z5675 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z7279,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u28 Z987 28),Z5396,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2010 71),Z5802,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z7599,Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4939 u32 32) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1205 u23 23),(R (R Z5528 u36 36) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2228,Z6758,Z2228,Z2228⟩,⟨(R u28 Z3081 28),(R Z7822 u119 119),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z609,(R (R Z5126 u32 32) u96 96),Z609,Z609⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5622 u32 32) u96 96),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2418,Z6988,Z2418,Z2418⟩,Z3454⟩,⟨⟨(R u65 Z849 65),Z5274,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),(R (R Z5691 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7367,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3710⟩⟩,⟨⟨⟨Z267,Z4774,Z267,Z267⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5432 u32 32) u96 96),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2064,Z5834,Z2064,Z2064⟩,⟨(R u57 Z2936 57),Z7652,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4990 u32 32) u96 96),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u57 Z1248 57),Z5562,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6823,Z2248,Z2248⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5180,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R (R Z5642 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2451 u79 79),(R Z7030 u119 119),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3503⟩,⟨⟨Z897,Z5302,Z897,Z897⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5707 u36 36) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z7407,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4833 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5450 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6217,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7701,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z529,Z5038,Z529,Z529⟩,⟨(R u94 (R u74 Z1331 74) 94),(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R u94 (R u74 Z1331 74) 94),(R u94 (R u74 Z1331 74) 94)⟩,⟨Z2287,(R Z6872 u116 116),Z2287,Z2287⟩,Z3335⟩,⟨⟨(R u7 Z723 7),(R (R Z5222 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,(R (R Z5659 u36 36) u100 100),Z1590,Z1590⟩,⟨(R (R Z2501 u110 110) u128 128),Z7211,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3563⟩,⟨⟨Z926,(R (R Z5344 u32 32) u96 96),Z926,Z926⟩,⟨(R Z1923 u69 69),Z5747,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2726,Z7474,Z2726,Z2726⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,(R (R Z5349 u32 32) u96 96),Z945,Z945⟩,⟨Z1934,Z5752,Z1934,Z1934⟩,⟨Z2741,(R Z7484 u116 116),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4839 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,Z5460,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6335,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7719,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5053,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1347 28),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2293 u100 100),(R Z6881 u116 116),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3355⟩,⟨⟨Z769,(R (R Z5239 u32 32) u96 96),Z769,Z769⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5664 u36 36) u100 100),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2507,Z7234,Z2507,Z2507⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,Z5371,Z973,Z973⟩,⟨(R u7 Z1981 7),Z5783,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),Z7553,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4881,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z6699 u119 119),Z2194,Z2194⟩,⟨(R u121 Z3048 121),Z7784,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z577,(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),Z577,Z577⟩,⟨(R u28 Z1397 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6955,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5260,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1712,(R (R Z5680 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2563,Z7303,Z2563,Z2563⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3883,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z999,Z5408,Z999,Z999⟩,⟨Z2030,Z5808,Z2030,Z2030⟩,⟨Z2897,Z7618,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4967 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1220,Z5541,Z1220,Z1220⟩,⟨Z2235,Z6787,Z2235,Z2235⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7839 u119 119),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z632,(R (R Z5134 u36 36) u100 100),Z632,Z632⟩,⟨(R Z1469 u30 30),(R (R Z5630 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,(R Z7007 u116 116),Z2429,Z2429⟩,Z3471⟩,⟨⟨Z859,Z5280,Z859,Z859⟩,⟨Z1776,(R (R Z5696 u36 36) u100 100),Z1776,Z1776⟩,⟨Z2619,Z7385,Z2619,Z2619⟩,Z3719⟩⟩,⟨⟨⟨Z286,Z4811,Z286,Z286⟩,⟨Z1053,(R (R Z5437 u32 32) u96 96),Z1053,Z1053⟩,⟨(R Z2077 u100 100),Z5860,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2942 57),(R Z7665 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4996 u36 36) u100 100),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u121 Z1274 121),Z5574,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z6850,Z2258,Z2258⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z5197,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5648 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2461,Z7179,Z2461,Z2461⟩,Z3521⟩,⟨⟨Z905,Z5310,Z905,Z905⟩,⟨Z1899,Z5716,Z1899,Z1899⟩,⟨Z2668,Z7430,Z2668,Z2668⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,(R (R Z5353 u36 36) u100 100),Z952,Z952⟩,⟨(R Z1948 u46 46),Z5759,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7506,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4844 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1102 u30 30),Z5471,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2131,Z6435,Z2131,Z2131⟩,⟨(R u57 Z3020 57),Z7723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z552 28),Z5063,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1367,(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),Z1367,Z1367⟩,⟨Z2310,Z6906,Z2310,Z2310⟩,Z3373⟩,⟨⟨(R Z779 u32 32),(R (R Z5243 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5668 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z7260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),Z5380,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),Z5787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,(R Z7564 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),Z4899,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5521 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z6725,Z2212,Z2212⟩,⟨(R u121 Z3058 121),Z7791,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z585 74),(R (R Z5119 u32 32) u96 96),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u28 Z1404 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2404,Z6967,Z2404,Z2404⟩,Z3441⟩,⟨⟨(R u1 Z823 1),Z5265,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5684 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2576,Z7328,Z2576,Z2576⟩,Z3675⟩⟩,⟨⟨⟨Z184,Z4749,Z184,Z184⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5418 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2044,Z5814,Z2044,Z2044⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R Z7622 u119 119),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4982 u32 32) u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1229 u96 96),Z5545,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,Z6806,Z2239,Z2239⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7849 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5146,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u94 Z1475 94),(R (R Z5634 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2435,Z7018,Z2435,Z2435⟩,Z3489⟩,⟨⟨Z882,Z5286,Z882,Z882⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5700 u36 36) u100 100),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2634,(R Z7390 u116 116),Z2634,Z2634⟩,Z3737⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),Z292,Z292⟩,⟨Z1062,(R (R Z5441 u32 32) u96 96),Z1062,Z1062⟩,⟨(R Z2082 u100 100),Z5869,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2946 57),Z7675,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,Z5017,Z503,Z503⟩,⟨(R u121 Z1280 121),Z5578,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,Z6857,Z2272,Z2272⟩,Z3318⟩,⟨⟨(R u7 Z710 7),Z5205,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R (R Z5652 u32 32) u96 96),Z1565,Z1565⟩,⟨(R (R Z2477 u46 46) u64 64),Z7193,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z911,(R (R Z5327 u32 32) u96 96),Z911,Z911⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨Z2675,Z7456,Z2675,Z2675⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u67 67),(R (R Z5359 u36 36) u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1954,Z5775,Z1954,Z1954⟩,⟨(R (R Z2771 u119 119) u125 125),Z7516,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4848 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5501,Z1108,Z1108⟩,⟨(R (R Z2161 u10 10) u46 46),Z6509,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u57 Z3030 57),Z7770,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z5089 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1387,(R (R Z5603 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2320 u46 46),Z6913,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3382⟩,⟨⟨(R Z784 u32 32),(R (R Z5247 u36 36) u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1692 65),(R (R Z5672 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z7266,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3875,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z982,Z5389,Z982,Z982⟩,⟨(R u7 Z1996 7),Z5793,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z7582,Z2842,Z2842⟩⟩,⟨⟨Z387,(R (R Z4924 u32 32) u96 96),Z387,Z387⟩,⟨Z1198,(R (R Z5525 u36 36) u100 100),Z1198,Z1198⟩,⟨Z2222,Z6748,Z2222,Z2222⟩,⟨Z3071,(R Z7801 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z599,(R (R Z5123 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1414 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2413,(R Z6980 u116 116),Z2413,Z2413⟩,Z3447⟩,⟨⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R Z5688 u36 36) u100 100),Z1758,Z1758⟩,⟨Z2586,Z7349,Z2586,Z2586⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4761,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5425,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2055 u36 36),Z5831,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7637,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z4986 u32 32) u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1235,Z5552,Z1235,Z1235⟩,⟨Z2243,Z6815,Z2243,Z2243⟩,Z3211⟩,⟨⟨Z654,Z5158,Z654,Z654⟩,⟨(R u94 Z1481 94),(R (R Z5639 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2444,(R Z7025 u116 116),Z2444,Z2444⟩,Z3498⟩,⟨⟨Z891,Z5299,Z891,Z891⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5704 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2659,(R (R Z7397 u116 116) u119 119),Z2659,Z2659⟩,Z3753⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4830 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5445 u36 36) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2091 57),Z6005,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),(R Z7683 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u3 3),Z5030,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u94 Z1319 94),Z5583,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2280,Z6869,Z2280,Z2280⟩,Z3325⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z5656 u36 36) u100 100),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2487,Z7203,Z2487,Z2487⟩,Z3547⟩,⟨⟨Z915,(R (R Z5341 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1920 u69 69),Z5743,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2684,Z7464,Z2684,Z2684⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u67 67),Z5367,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5779,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2781 62),Z7532,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4869,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1116 94),(R (R Z5513 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u74 Z2177 74),(R Z6597 u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3034 57),Z7776,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z566 28),Z5098,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1391 u92 92),(R (R Z5607 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,Z3388⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5254 u36 36) u100 100),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R (R Z5676 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R Z7282 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3610⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨(R u28 Z988 28),Z5402,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2012 71),Z5803,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2879,Z7602,Z2879,Z2879⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4940 u36 36) u100 100),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5529 u36 36) u100 100),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2230,Z6760,Z2230,Z2230⟩,⟨(R u28 Z3091 28),Z7827,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5127 u36 36) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1447,(R (R Z5623 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2420,(R Z6990 u116 116),Z2420,Z2420⟩,Z3456⟩,⟨⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u100 100),(R (R Z5692 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7375 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4782,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5433 u32 32) u96 96),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2070,Z5836,Z2070,Z2070⟩,⟨(R u57 Z2938 57),Z7654,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4991 u36 36) u100 100),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1265 121),Z5564,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,(R Z6827 u116 116),Z2249,Z2249⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5181,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5643 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2452 u79 79),Z7031,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3505⟩,⟨⟨Z899,Z5305,Z899,Z899⟩,⟨(R Z1817 u67 67),Z5711,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2663 u116 116),Z7417,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4834 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R (R Z5451 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6219,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7706,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z535,Z5040,Z535,Z535⟩,⟨Z1341,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z1341,Z1341⟩,⟨(R Z2289 u100 100),(R Z6873 u119 119),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3337⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,(R (R Z5660 u36 36) u100 100),Z1592,Z1592⟩,⟨(R (R Z2503 u110 110) u128 128),Z7221,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3566⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5345 u32 32) u96 96),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨Z2729,Z7475,Z2729,Z2729⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28881 ok28881)
