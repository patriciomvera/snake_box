import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053936877918584843) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 109955995041832) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 9371972912422530613306) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 8560226073697495678984) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695903) (lf 1144039658134208523) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 1144050653250650152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 1144042956669141056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708339384) (lf 6493992585651732906004) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118208171548823) (lf 981868287690801176) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819308723) (lf 9150566939844758159404) (lf 12819308723) (lf 12819308723)) (node (lf 9371954918371161194654) (lf 8486511196778003169364) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162407) (lf 7674593220167616217120) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 774704902110019612) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674953) (lf 981902372551442484) (lf 15369674953) (lf 15369674953)) (node (lf 66527500754985) (lf 6124949611188743929864) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 8560289142783976652842) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 981886979388424203) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 112155286831144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553310987325458780586000) (lf 981896874993221696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 8559955859918876213260) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456909) (lf 774702701744554008) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7379535393577343860780) (lf 3154468903) (lf 3154468903)) (node (lf 8120868889) (lf 8634040106774604464200) (lf 8120868889) (lf 8120868889)) (node (lf 2089209) (lf 8560226080294565445652) (lf 2089209) (lf 2089209))) (node (node (lf 1677893641) (lf 9371846792941266337816) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974287270054) (lf 963872580610506804) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6913040483) (lf 9150666041026793046100) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 8191291205416773091360) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 1035913683047710748) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 1035951066443415604) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 6124994647185017716744) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260783) (lf 1071978769453793374) (lf 3260783) (lf 3260783)))) (node (node (node (lf 109961364504713) (lf 136347495432203) (lf 109961364504713) (lf 109961364504713)) (node (lf 57727649128485) (lf 1053952271081603112) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353737) (lf 981902372551442496) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 6125057699778824273932) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 7822194189957278826520) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 1053936877918748716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245066907) (lf 9150620998433449492552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7674611229068567592982) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635278472) (lf 8634040080386325397528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532539) (lf 126450682822708) (lf 532539) (lf 532539)) (node (lf 15638241507) (lf 9371999949413457674326) (lf 15638241507) (lf 15638241507)) (node (lf 3457357) (lf 8191147092427720228900) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293661) (lf 1035913683047809052) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1144042956669141044) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 6272631650169745866760) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249))) (node (node (node (lf 112161730035853) (lf 1026938369496236043) (lf 112161730035853) (lf 112161730035853)) (node (lf 129205167038635) (lf 1117012562409111592) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698602707) (lf 1035951066443415616) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 936849886958714892) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 981868287690702872) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 8265096202707324796972) (lf 132503030833297) (lf 132503030833297)) (node (lf 105784551419033653416149022) (lf 9371972922318135263308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 8191120065332397817882) (lf 3227927) (lf 3227927))) (node (node (lf 837756402579759250) (lf 9371972893730832941080) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11732696719070832476190) (lf 954875276826345524) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407143526567) (lf 9372026976508780085344) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835))) (node (node (lf 1008894837821472912) (lf 94561490010152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 182524098199564) (lf 7822320309438543102010) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826438324327) (lf 7674611221371986198536) (lf 69826438324327) (lf 69826438324327)) (lf 774704900767711243)))) (node (node (node (node (lf 548869) (lf 116553870114827) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 123151745187880) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714443) (lf 954873077803057216) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017710) (lf 5534689831825006821388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140957193) (lf 702645107438092312) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 918828887084269612) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167513) (lf 7896125307828606435400) (lf 5839167513) (lf 5839167513)) (node (lf 1720444884563640382) (lf 828753600833699860) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429642899) (lf 1053925882802470936) (lf 14429642899) (lf 14429642899)) (node (lf 12819308695) (lf 8855464070661142249516) (lf 12819308695) (lf 12819308695)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 828759099197227040) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575436) (lf 8264916049926136627228) (lf 87971467575436) (lf 87971467575436)) (node (lf 15302557896) (lf 1053959967663112244) (lf 15302557896) (lf 15302557896)) (node (lf 62129454227497) (lf 5534689829625983565832) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424615) (lf 1044936280431722544) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 112155286831115) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 123151745286184) (lf 11745419427) (lf 11745419427)) (node (lf 101553901350691461164236816) (lf 1080976068271767616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074449) (lf 6272568601973985820684) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940553) (lf 900803493189976088) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 8120770585) (lf 8265123239698251857992) (lf 8120770585) (lf 8120770585)) (node (lf 2040033) (lf 828750302432985110) (lf 2040033) (lf 2040033))) (node (node (lf 101715094462613) (lf 9150503878454858579992) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107989973884518550) (lf 1035930175722176564) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15772459235) (lf 9150566962934502342742) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 8781695102167609573408) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 1144000075715215388) (lf 12819112095) (lf 12819112095)) (node (lf 7047028745) (lf 1144037459110920244) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 7010438362724686807048) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375473) (lf 8560289160376162697290) (lf 3375473) (lf 3375473)))) (node (node (node (lf 614411) (lf 1008916274136809483) (lf 614411) (lf 614411)) (node (lf 10920940892388331929608) (lf 1053954470104891432) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8265082710607389065360) (lf 1053959967663112256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1666396739890462770) (lf 8560027917512914272268) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 8412490000317058220056) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 7527172396562072010796) (lf 62125695688745) (lf 62125695688745)) (node (lf 122060489244826) (lf 9371999941716876279880) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293453) (lf 8191291199919214952470) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 8265123213309972791320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532533) (lf 139646432968756) (lf 532533) (lf 532533)) (node (lf 1892455) (lf 8412724223781565628506) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 1044936279626416164) (lf 3244369) (lf 3244369))) (node (node (lf 87046201075363972919787536) (lf 1144000075715313692) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410416455883) (lf 900822184887844922) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207851638955) (lf 8191093033839028895752) (lf 129207851638955) (lf 129207851638955)) (lf 3187075))) (node (node (node (lf 647185) (lf 1008926169741606923) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 1117015860944044072) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1744981) (lf 1144037459110920256) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 8560199054298754662412) (lf 2040055) (lf 2040055))) (node (node (lf 116558434312338) (lf 1053925882802372632) (lf 116558434312338) (lf 116558434312338)) (node (lf 1080961229026328720) (lf 8855392013067104190508) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025195735) (lf 9150666036628746534988) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 936849887898239002) (lf 3162395) (lf 3162395))) (node (node (lf 981886983952621714) (lf 9150666008041444212760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200551866543) (lf 1080976068271767604) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911015) (lf 9150666049822886068324) (lf 16040911015) (lf 16040911015)) (node (lf 3162463) (lf 1044936279760633894) (lf 3162463) (lf 3162463))) (node (node (lf 2885984291) (lf 954857684640038952) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 7896161328929044070458) (lf 13758980237) (lf 13758980237)) (node (lf 110621361574202983892762670) (lf 7674638242969750470664) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1053928081825431563)))) (node (node (node (node (lf 286731) (lf 126450682724363) (lf 286731) (lf 286731)) (node (lf 11544076450) (lf 131948911951912) (lf 11544076450) (lf 11544076450)) (node (lf 1712209) (lf 1026930672914726976) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 6124985642184786214924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214731785) (lf 7822122132363240767512) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470540) (lf 1008900880973856812) (lf 96768634470540) (lf 96768634470540)) (node (lf 8120885321) (lf 8412670170690432434248) (lf 8120885321) (lf 8120885321)) (node (lf 17114783935) (lf 7674611227969055965204) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143619768341) (lf 7527172385566955733016) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577405079) (lf 8855491092258906521644) (lf 16577405079) (lf 16577405079)) (node (lf 6510223393) (lf 9150611997831264501844) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 8781442900588476366880) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 85766202359836) (lf 2214846491) (lf 2214846491)) (node (lf 15503843529) (lf 1008926169741606964) (lf 15503843529) (lf 15503843529)) (node (lf 66528037642313) (lf 6272559592575707807752) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342697) (lf 8781695110963702595632) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605864921497911300) (lf 119852807749639) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126455515504802) (lf 131948912050216) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085573321) (lf 981901273039798336) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 8191029985643268849676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252833928) (lf 1026904284635398168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 900814488306450476) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 8486511190180933402696) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 8486457120597125791768) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 1144016568389681204) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 8855446079352376918102) (lf 15772442787) (lf 15772442787)) (node (lf 3440961) (lf 8191102056431446442020) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 9150422815860589019164) (lf 14966579355) (lf 14966579355)) (node (lf 15638077641) (lf 1117018059967332404) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 7674539163777948139528) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3482023))) (node (node (node (lf 81000834017446539126980612) (lf 1008918473160097803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8855446076609772716176) (lf 1008926169741606976) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 6494019602851450667020) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 9150359763266782461976) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 8265042159511796252716) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 7896161338824648720460) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7674566195271317061658) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 8486511163792654336024) (lf 102815008792731) (lf 102815008792731)) (node (lf 434205) (lf 981894675969933364) (lf 434205) (lf 434205)) (node (lf 131407277777123) (lf 9372063002007264231514) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 8560289139485441769508) (lf 3375445) (lf 3375445))) (node (node (lf 88521223381137) (lf 9150539909450900865052) (lf 88521223381137) (lf 88521223381137)) (node (lf 119860593524939) (lf 981886979388473402) (lf 119860593524939) (lf 119860593524939)) (node (lf 129207784521898) (lf 828753600028393480) (lf 129207784521898) (lf 129207784521898)) (lf 3383707))) (node (node (node (lf 385055) (lf 1144034160575987723) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 1144039658134208552) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 1117018059967332416) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 828744804740546580) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256524826167014998022) (lf 837753097870065688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 8265105209906579554348) (lf 1532083) (lf 1532083)) (node (lf 123710025162911) (lf 8412679184486756958292) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326235) (lf 8560226083593100328986) (lf 3326235) (lf 3326235))) (node (node (lf 2214830107) (lf 837755296490520604) (lf 2214830107) (lf 2214830107)) (node (lf 1144019321196232862) (lf 981901273039798324) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454243941) (lf 9372026979807314968678) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342687) (lf 8560289140584953397286) (lf 3342687) (lf 3342687))) (node (node (lf 12013838499) (lf 1026915279751708712) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 8486457139288823463994) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 936849886690279432) (lf 132507192090799) (lf 132507192090799)) (lf 139646432772107)))) (node (node (node (node (lf 872488965) (lf 139646432870411) (lf 872488965) (lf 872488965)) (node (lf 15302230181) (lf 954865381221548072) (lf 15302230181) (lf 15302230181)) (node (lf 62127843418185) (lf 1117002666804314176) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7010429357724455305228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 8486204919017992585240) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1080958476085526572) (lf 3288719403) (lf 3288719403)) (node (lf 8120967253) (lf 9150539933640156676168) (lf 8120967253) (lf 8120967253)) (node (lf 140204310388959) (lf 999900282278887444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214797335) (lf 8412616101106624823320) (lf 2214797335) (lf 2214797335)) (node (lf 12819161239) (lf 102258876825652) (lf 12819161239) (lf 12819161239)) (node (lf 15101321377) (lf 9371981933915436531796) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 1071957877122252832) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 963856087936040988) (lf 2080595991) (lf 2080595991)) (node (lf 15436726472) (lf 1080983764853276724) (lf 15436726472) (lf 15436726472)) (node (lf 108807751456828358694338600) (lf 8559955857719852957704) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457387) (lf 999913478834339920) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10201727113) (lf 125351036977163) (lf 10201727113) (lf 10201727113)) (node (lf 26940786663433) (lf 963880277192015912) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724066449) (lf 1053958868151468096) (lf 114912724066449) (lf 114912724066449)) (node (lf 16174948529) (lf 7453178237092054122508) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812127763) (lf 774702702281457688) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 981879282807078956) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 8855464086054305038408) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 9371900836136794882072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104466155454618) (lf 117653516058676) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727339044) (lf 8634103164865969160278) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195211) (lf 7674611236765148987428) (lf 3195211) (lf 3195211))) (node (node (lf 8191210140627843104918) (lf 963856087936139292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399305) (lf 1117019159478976564) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 828750301493461000) (lf 61030076604459) (lf 61030076604459)) (lf 3391859))) (node (node (node (lf 112711552966797) (lf 1026937269984591883) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 1008923970718318632) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 1080983764853276736) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 7674611223571009454092) (lf 8523817079) (lf 8523817079))) (node (node (lf 83417800140907063963435012) (lf 900803493190074392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91880723694654925561987088) (lf 7896125292435443646508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825498701855) (lf 8265105227498765598796) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195157) (lf 7453232287984164061210) (lf 3195157) (lf 3195157))) (node (node (lf 120409073885339) (lf 9371954879332323426328) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 1053952271081603124) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777063) (lf 9371972933313251541088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 7674611237864660615206) (lf 3178841) (lf 3178841))) (node (node (lf 725166411895472272) (lf 8855446047466539712540) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1679437) (lf 1053944574500143162) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 8781397851398063046664) (lf 69826572574827) (lf 69826572574827)) (lf 3506559))) (node (node (node (lf 1302673) (lf 1117015860944044039) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 1080992560946429992) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577716439) (lf 1117019159478976576) (lf 16577716439) (lf 16577716439)) (node (lf 206716307161192) (lf 828750302298767380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256777031044682629126) (lf 900803493190172696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 9150548925446248644652) (lf 12550824083) (lf 12550824083)) (node (lf 140202699612367) (lf 9150548947436481200212) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 7674584212968361459744) (lf 3277089) (lf 3277089))) (node (node (lf 2214830101) (lf 1035913683047612444) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 1053958868151468084) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642343) (lf 9372063014101892137072) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 999900283755282474) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 9371909862027747311674) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 7674701293364533772296) (lf 140203773485287) (lf 140203773485287)) (lf 94562295316491))))) (node (node (node (node (node (lf 90117) (lf 102258474123275) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 116553870114856) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040730831) (lf 8634112156672061128762) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 8781587002582412951560) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695919) (lf 1080992560946429963) (lf 1695919) (lf 1695919)) (node (lf 3288702989) (lf 837764092583641132) (lf 3288702989) (lf 3288702989)) (node (lf 6510272597) (lf 1117024657037197376) (lf 6510272597) (lf 6510272597)) (node (lf 2089087) (lf 828752501322055700) (lf 2089087) (lf 2089087))) (node (node (lf 14429659287) (lf 1008889885857677336) (lf 14429659287) (lf 14429659287)) (node (lf 12416606375) (lf 8412724198492798189612) (lf 12416606375) (lf 12416606375)) (node (lf 9371954918371161129118) (lf 8634085149367948017748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211559) (lf 8560036935707285307424) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 7379472334386467536924) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674957) (lf 1008923970718318644) (lf 15369674957) (lf 15369674957)) (node (lf 57731273269289) (lf 6272523563778688778248) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506533) (lf 909828291610361904) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 1026922976333217803) (lf 73735) (lf 73735)) (node (lf 10847144904496058220550) (lf 116553870213160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 101553901283135817486237712) (lf 1008918473160097856) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488242360368) (lf 8781316788803793485836) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 83566373699608) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 7822257251347178405932) (lf 4228243499) (lf 4228243499)) (node (lf 8120967241) (lf 8855401035659521736776) (lf 8120967241) (lf 8120967241)) (node (lf 2089201) (lf 6272586621870053474326) (lf 2089201) (lf 2089201))) (node (node (lf 2214797321) (lf 7896125281440327368728) (lf 2214797321) (lf 2214797321)) (node (lf 1107989974287270038) (lf 981886979388424244) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 7181475939) (lf 9372026969911710318676) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 8560226086891635212320) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 1053928081825628188) (lf 6375858207) (lf 6375858207)) (node (lf 7047094345) (lf 1053965465221333044) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 6272568599774962565128) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 1071984267011932264) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 139646432968715) (lf 106507) (lf 106507)) (node (lf 57727112224777) (lf 1080973869248479272) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085524113) (lf 1008923970718318656) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 6272631652368769122316) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 7895981166252251250712) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1080958476085624876) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 9371981927318366765128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8191120063133374562326) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635262088) (lf 8855401009271242670104) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 483381) (lf 128649974513716) (lf 483381) (lf 483381)) (node (lf 15369789605) (lf 9150666042126304673878) (lf 15369789605) (lf 15369789605)) (node (lf 3490125) (lf 8560081973902582349860) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293657) (lf 1053928081825726492) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 1117024657037197364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 6493992579054663139336) (lf 131407411962059) (lf 131407411962059)) (lf 3424633))) (node (node (node (lf 139275) (lf 1053959967663112203) (lf 139275) (lf 139275)) (node (lf 102816082649251) (lf 1026943867054456872) (lf 102816082649251) (lf 102816082649251)) (node (lf 14430134419) (lf 1053965465221333056) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1044936278015803404) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525703317) (lf 1008889885857579032) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409680) (lf 8412670155297269645356) (lf 97318457409680) (lf 97318457409680)) (node (lf 105785658228184424664121374) (lf 9371981929517390020684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 8560054946807259938842) (lf 3277079) (lf 3277079))) (node (node (lf 981871590655615122) (lf 8855473066865280729112) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 963882476215304244) (lf 12819325103) (lf 12819325103)) (node (lf 15504007335) (lf 9372063005305799114848) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987))) (node (node (lf 1008894837687255184) (lf 837764092583575592) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 182524299550732) (lf 7896107285733515526202) (lf 182524299550732) (lf 182524299550732)) (node (lf 69826438324303) (lf 8191120055436793167880) (lf 69826438324303) (lf 69826438324303)) (lf 85765396856843)))) (node (node (node (node (lf 155655) (lf 117653515960331) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 125351036878888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1827023) (lf 963880277192015936) (lf 1827023) (lf 1827023)) (node (lf 8855513644349823500462) (lf 5682263784414951669772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731789) (lf 6346382606463792283672) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 954857684640104492) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272585) (lf 8265060189303468556360) (lf 6510272585) (lf 6510272585)) (node (lf 1720444884563509310) (lf 7674593213570546450452) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429708439) (lf 1080947480969347096) (lf 14429708439) (lf 14429708439)) (node (lf 16577454265) (lf 9371972904725949218860) (lf 16577454265) (lf 16577454265)) (node (lf 6510338129) (lf 8486529211176512684116) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 7674638256163890004000) (lf 3326247) (lf 3326247))) (node (node (lf 86321998758028) (lf 9150359765465805717532) (lf 86321998758028) (lf 86321998758028)) (node (lf 15302557900) (lf 1080981565829988404) (lf 15302557900) (lf 15302557900)) (node (lf 66527500738633) (lf 5903624711100845686792) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 1071957878195994672) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926082057) (lf 116553870213127) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 125351036977192) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858317001) (lf 1117004865827602496) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074417) (lf 6493929530858903093260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879587985) (lf 954846689523728408) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 8855274919476792344620) (lf 7449600047) (lf 7449600047)) (node (lf 12691792315561036808216) (lf 8634058121173113978952) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1974497) (lf 7674566193072293806102) (lf 1974497) (lf 1974497))) (node (node (lf 88520954929289) (lf 7896161310237346398232) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 1053944574500094004) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 8412724221582542372950) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 6494001601647080685604) (lf 3309887) (lf 3309887))) (node (node (lf 14966595743) (lf 837755296893321244) (lf 14966595743) (lf 14966595743)) (node (lf 1712329) (lf 1035953265466703924) (lf 1712329) (lf 1712329)) (node (lf 132506789388489) (lf 7674521149379438624776) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408241) (lf 8560289163674697580624) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155085) (lf 1053952271081603083) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331913224) (lf 1117004865827602472) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8855378520966094717072) (lf 1080981565829988416) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 8486276976612030644248) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 7822320301741961707564) (lf 62126769446959) (lf 62126769446959)) (node (lf 122060489179290) (lf 9150666034429723279432) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 8560226081394077073430) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 8412697165899917639704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532525) (lf 918844280247222324) (lf 532525) (lf 532525)) (node (lf 61029942616103) (lf 9150593986731289870426) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260753) (lf 1071957877390688292) (lf 3260753) (lf 3260753))) (node (node (lf 88521357631641) (lf 8265042150715703230492) (lf 88521357631641) (lf 88521357631641)) (node (lf 129206509478091) (lf 918836583665762362) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139978) (lf 8560027915313891016712) (lf 130857656139978) (lf 130857656139978)) (lf 3219847))) (node (node (node (lf 253963) (lf 1026940568519524363) (lf 253963) (lf 253963)) (node (lf 1053937981860438178) (lf 1035953265466703912) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 186922681647124) (lf 1035953265466703936) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114783975) (lf 8781559983183671934988) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558702747794) (lf 1080947480969248792) (lf 116558702747794) (lf 116558702747794)) (node (lf 131953275027600) (lf 9150539918246993887276) (lf 131953275027600) (lf 131953275027600)) (node (lf 123710025195727) (lf 9372026965513663807564) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 1044936278955327514) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 1117004865827602484) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577781927) (lf 9150639029324633423974) (lf 16577781927) (lf 16577781927)) (node (lf 3211615) (lf 1071957877524906022) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 963864884028997672) (lf 2886000675) (lf 2886000675)) (node (lf 14027432077) (lf 8043735281518988918842) (lf 14027432077) (lf 14027432077)) (node (lf 132507192090855) (lf 8560081958509419560968) (lf 132507192090855) (lf 132507192090855)) (lf 4295294983)))) (node (node (node (node (lf 286739) (lf 128649974415371) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 136347495333928) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750412365) (lf 1035937872303685696) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 6272559594774731063308) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 7895909108658213191704) (lf 3288473609) (lf 3288473609)) (node (lf 95119165653132) (lf 1026915279751774252) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839069209) (lf 8486457146985404858440) (lf 5839069209) (lf 5839069209)) (node (lf 17114718431) (lf 7674638249566820237332) (lf 17114718431) (lf 17114718431))) (node (node (lf 13745439023113) (lf 7822320290746845429784) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819259559) (lf 9150666019036560490540) (lf 12819259559) (lf 12819259559)) (node (lf 1585320401457250336) (lf 9371972926716181774420) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 909828290536620064) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 900805692213329948) (lf 2214846487) (lf 2214846487)) (node (lf 15503909065) (lf 1026940568519524404) (lf 15503909065) (lf 15503909065)) (node (lf 66528037642281) (lf 6493920521460625080328) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359083) (lf 909831590682116158) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605869319544422404) (lf 119852807749643) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 136347495432232) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178595529) (lf 1008922871206674496) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175145169) (lf 6051225687487578062860) (lf 16175145169) (lf 16175145169))) (node (node (lf 1204243) (lf 1035911484024356888) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 918828887084367916) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 8634085142770878251080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 8634031073187070640152) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 109955995140148) (lf 105015911276715) (lf 105015911276715)) (node (lf 1053968771944571042) (lf 9150593984532266614870) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3522881) (lf 8560036937906308562980) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 900805692213428252) (lf 12819095703) (lf 12819095703)) (node (lf 14027399305) (lf 1144039658134208564) (lf 14027399305) (lf 14027399305)) (node (lf 1117024664621465800) (lf 6051252706886319079432) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506545))) (node (node (node (lf 95118293082253) (lf 1053954470104891403) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 1053958868151468072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1026940568519524416) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 9371720692151699734552) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 8486403088396713525292) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034775) (lf 8265096220299510841420) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7453223280784909303834) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 8634085116382599184408) (lf 120407194837147) (lf 120407194837147)) (node (lf 368669) (lf 1008916274136809524) (lf 368669) (lf 368669)) (node (lf 15638257891) (lf 8486529217773582450784) (lf 15638257891) (lf 15638257891)) (node (lf 3391829) (lf 8781695104366632828964) (lf 3391829) (lf 3391829))) (node (node (lf 123705863938201) (lf 8265105201110486532124) (lf 123705863938201) (lf 123705863938201)) (node (lf 128656686547147) (lf 1008908577555349562) (lf 128656686547147) (lf 128656686547147)) (node (lf 1071985919098699946) (lf 7674593206973476683784) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408255))) (node (node (node (lf 647199) (lf 1026943867054456843) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1053968763756265512) (lf 1417261) (lf 1417261)) (node (lf 6376054807) (lf 1144039658134208576) (lf 6376054807) (lf 6376054807)) (node (lf 2023655) (lf 7674521155976508391444) (lf 2023655) (lf 2023655))) (node (node (lf 84023517438318590189256710) (lf 7896044216647034552344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 8412679162496524402732) (lf 1466531) (lf 1466531)) (node (lf 122610245099727) (lf 8486466160781729382484) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 8781587012478017601562) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 85766202261532) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 1008922871206674484) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 9372063008604333998182) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 8781695105466144456742) (lf 3375457) (lf 3375457))) (node (node (lf 15235063971) (lf 1035922479140667432) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 999900281473581064) (lf 140203907735783) (lf 140203907735783)) (lf 94561490010123)))) (node (node (node (node (lf 1409359877) (lf 102258876825611) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1053944574500093992) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1144024264971190336) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 7453151215494289850380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 8855139800492854706200) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1116987273641361452) (lf 3288719399) (lf 3288719399)) (node (lf 6510256153) (lf 9371900862525073948744) (lf 6510256153) (lf 6510256153)) (node (lf 140204310257855) (lf 8560145015501272629268) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1677910025) (lf 8633977029991542095896) (lf 1677910025) (lf 1677910025)) (node (lf 16577454247) (lf 900822184887795764) (lf 16577454247) (lf 16577454247)) (node (lf 15101206689) (lf 8855491114249139077204) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 7674701306558673305632) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 981870486713958428) (lf 4228112411) (lf 4228112411)) (node (lf 15436792008) (lf 1117012562409111604) (lf 15436792008) (lf 15436792008)) (node (lf 108807751488355205487591464) (lf 5682272789415183171592) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506539) (lf 1044949475108126800) (lf 3506539) (lf 3506539)))) (node (node (node (lf 109961364504713) (lf 126450682822667) (lf 109961364504713) (lf 109961364504713)) (node (lf 57727649128487) (lf 1008916274136809512) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353741) (lf 1080980466318344256) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 6272613637970259607564) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 6862963498122637312024) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 1008900880973955116) (lf 12819226791) (lf 12819226791)) (node (lf 1558295504352788506) (lf 9150611991234194735176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 6494019608349008805910) (lf 3227913) (lf 3227913))) (node (node (lf 720660063086346376) (lf 8043744270026546003992) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155389082) (lf 119852807749684) (lf 104466155389082) (lf 104466155389082)) (node (lf 1603338648727339044) (lf 9371972927815693402198) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342667) (lf 828759099465662500) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 981870486714056732) (lf 1318945) (lf 1318945)) (node (lf 15638012041) (lf 1144040757645852724) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098570) (lf 7674566185375712411656) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424627))) (node (node (node (lf 94568470151309) (lf 1080980466318344203) (lf 94568470151309) (lf 94568470151309)) (node (lf 129204361732267) (lf 1080981565829988392) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 1117012562409111616) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 8191120057635816423436) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 918817891967991832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494582086001678942224) (lf 8633995055385167888428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825364451415) (lf 8412679180088710447180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 828755800259641370) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776339) (lf 8486529178191163850776) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956063) (lf 1080973869248479284) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577798375) (lf 8855473106447699329120) (lf 16577798375) (lf 16577798375)) (node (lf 3227993) (lf 828759099599880230) (lf 3227993) (lf 3227993))) (node (node (lf 8264866511433774596240) (lf 9150593952646429409308) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535388921869) (lf 1080966172667019322) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 6494019600652427411464) (lf 62129856929871) (lf 62129856929871)) (lf 83565568262155))) (node (node (node (lf 1433745) (lf 1144037459110920203) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 1117021358502264872) (lf 3020251173) (lf 3020251173)) (node (lf 14967038103) (lf 1144040757645852736) (lf 14967038103) (lf 14967038103)) (node (lf 16712130793) (lf 7674566191972782178324) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893331) (lf 918817891968090136) (lf 10268893331) (lf 10268893331)) (node (lf 3557187621) (lf 9371909854331165917228) (lf 3557187621) (lf 3557187621)) (node (lf 140202699612319) (lf 9371909876321398472788) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326241) (lf 8560027928508030550048) (lf 3326241) (lf 3326241))) (node (node (lf 1946329101) (lf 1053928081825529884) (lf 1946329101) (lf 1946329101)) (node (lf 1441187619047604256) (lf 1080980466318344244) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129454243913) (lf 5460866824533992112136) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375461) (lf 1044936280029069354) (lf 3375461) (lf 3375461))) (node (node (lf 12013887651) (lf 1144008871808172072) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 8412724206189379584058) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 8560145008904202862600) (lf 131407411994831) (lf 131407411994831)) (lf 918828887084204043))))) (node (node (node (node (node (lf 155653) (lf 4295393291) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 117653515960360) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695947) (lf 9371981919621785370682) (lf 1695947) (lf 1695947)) (node (lf 140203773452463) (lf 8560289124092278980616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113261375897744) (lf 1144042956669141003) (lf 113261375897744) (lf 113261375897744)) (node (lf 97318390292645) (lf 94562295382060) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167561) (lf 1144046255204073536) (lf 5839167561) (lf 5839167561)) (node (lf 69826438225983) (lf 7674584206371291693076) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671546515) (lf 1026904284635594776) (lf 10671546515) (lf 10671546515)) (node (lf 12416606359) (lf 9150593961442522431532) (lf 12416606359) (lf 12416606359)) (node (lf 9371954918370892693662) (lf 8855446078252865290324) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227943) (lf 828755800662294560) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 7822194192156302082076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14228750536) (lf 1026938369496236084) (lf 14228750536) (lf 14228750536)) (node (lf 66528037642341) (lf 6493884492663606050824) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359079) (lf 936849889374634032) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 1053944574500093963) (lf 188423) (lf 188423)) (node (lf 10847144907794660253702) (lf 117653516058664) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 101553901350691461298487312) (lf 1035940071326974016) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792259289136) (lf 5682272791614206427148) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805715081) (lf 837753097467265048) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 8043618180232095678508) (lf 7449468971) (lf 7449468971)) (node (lf 6510157849) (lf 9150548940839411433544) (lf 6510157849) (lf 6510157849)) (node (lf 2089185) (lf 7453178242589612261398) (lf 2089185) (lf 2089185))) (node (node (lf 88520954929301) (lf 8412634115505134338072) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107986675349635222) (lf 1008908577555300404) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 7181492323) (lf 9372062998708729348180) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 8781587015776552484896) (lf 3162431) (lf 3162431))) (node (node (lf 10805829787) (lf 1080949679992504348) (lf 10805829787) (lf 10805829787)) (node (lf 5436416009) (lf 1080987063388209204) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404873) (lf 6493929528659879837704) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309935) (lf 8191291221909447508030) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 918844280247222283) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 1117002666804314152) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178546321) (lf 1026938369496236096) (lf 132505178546321) (lf 132505178546321)) (node (lf 811059) (lf 7010501415318493364236) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 8043555118842196099096) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 1116987273641459756) (lf 26941189365801) (lf 26941189365801)) (node (lf 120410684874907) (lf 8855491107652069310536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7674638250666331865110) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 9150548914451132366872) (lf 1269787) (lf 1269787)) (node (lf 483373) (lf 131948912050228) (lf 483373) (lf 483373)) (node (lf 15638241445) (lf 9372026971011221946454) (lf 15638241445) (lf 15638241445)) (node (lf 3178833) (lf 8781442902787499622436) (lf 3178833) (lf 3178833))) (node (node (lf 87045020344130017658339344) (lf 1080949679992602652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385855918090) (lf 1144046255204073524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 828752500516749320) (lf 131407411962027) (lf 131407411962027)) (lf 3449251))) (node (node (node (lf 253969) (lf 1080981565829988363) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 1035951066443415592) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698569875) (lf 1080987063388209216) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 7453340366678639755276) (lf 16712130791) (lf 16712130791))) (node (node (lf 85772108734610) (lf 1026904284635496472) (lf 85772108734610) (lf 85772108734610)) (node (lf 131953275027628) (lf 8486457131592242069548) (lf 131953275027628) (lf 131953275027628)) (node (lf 105785658228184424395685918) (lf 9150639015030982262860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 7453277323980437848090) (lf 3293463) (lf 3293463))) (node (node (lf 981886983952629915) (lf 9371981900930087698456) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1008918473160097844) (lf 12819325087) (lf 12819325087)) (node (lf 16577847527) (lf 8855473108646722584676) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 936849888703545382) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 94562295316520) (lf 1335331) (lf 1335331)) (node (lf 14027432139) (lf 8265042167208377647162) (lf 14027432139) (lf 14027432139)) (node (lf 110620845065368920025317422) (lf 8560054936911655288840) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85766202163211)))) (node (node (node (node (lf 548871) (lf 119852807651339) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 126450682724392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1958095) (lf 981894675969933376) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 5903624713299868942348) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288473613) (lf 702645108243398680) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 963864884029063212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120967255) (lf 7896161336625625464904) (lf 8120967255) (lf 8120967255)) (node (lf 1720444884026638398) (lf 8560036929110215540756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 963857191877664914) (lf 1116976278525181976) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416508055) (lf 8634112148975479734316) (lf 12416508055) (lf 12416508055)) (node (lf 6510338081) (lf 8634103163766457532500) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 8191147090228696973344) (lf 3457321) (lf 3457321))) (node (node (lf 87971467526284) (lf 9371720694350722990108) (lf 87971467526284) (lf 87971467526284)) (node (lf 125358554317000) (lf 1117010363385823284) (lf 125358554317000) (lf 125358554317000)) (node (lf 66527500738601) (lf 6051198663690790535176) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178857) (lf 7674701315354766327856) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79790579942186610048679940) (lf 116553870213131) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515811) (lf 126450682822696) (lf 15503515811) (lf 15503515811)) (node (lf 123709085573325) (lf 1144026463994478656) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194321) (lf 7010438364923710062604) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027071633) (lf 963853888912687128) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 9150422824656682041388) (lf 11879702699) (lf 11879702699)) (node (lf 12691900401952093700120) (lf 9371927884122838220872) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 139654621692128) (lf 8560009908611962896406) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 101715631349911) (lf 8265096191712208519192) (lf 101715631349911) (lf 101715631349911)) (node (lf 16644513944) (lf 1080966172666970164) (lf 16644513944) (lf 16644513944)) (node (lf 15772475619) (lf 8486511197877514797142) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 7896044218846057807900) (lf 10671579287) (lf 10671579287)) (node (lf 1908937) (lf 1053967664244621364) (lf 1908937) (lf 1908937)) (node (lf 136904835899593) (lf 8559964864919107715080) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441009) (lf 8781695128555888640080) (lf 3441009) (lf 3441009)))) (node (node (node (lf 80999653353768227677749252) (lf 1144024264971190283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 963886874261880872) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 1117010363385823296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 7674593209172499939340) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 8633850929201975492632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 7896107278036934131756) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410617757850) (lf 9372026963314640552008) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 6272613645666841002010) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 9371927857734559154200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532509) (lf 954873077803057204) (lf 532509) (lf 532509)) (node (lf 13208400242012188368994) (lf 8855464095949909688410) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3293521) (lf 7674701308757696561188) (lf 3293521) (lf 3293521))) (node (node (lf 123705863954589) (lf 8265096193911231774748) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314784459) (lf 954865381221597242) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 8781388844198808289288) (lf 130857656139946) (lf 130857656139946)) (lf 3416479))) (node (node (node (lf 385035) (lf 1053962166686400523) (lf 385035) (lf 385035)) (node (lf 1053944579064430763) (lf 1080989262411497512) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14295916693) (lf 1053967664244621376) (lf 14295916693) (lf 14295916693)) (node (lf 17114783959) (lf 5903633724897170210836) (lf 17114783959) (lf 17114783959))) (node (node (lf 116558702772373) (lf 1116976278525083672) (lf 116558702772373) (lf 116558702772373)) (node (lf 131953275011216) (lf 9371900847131911159852) (lf 131953275011216) (lf 131953275011216)) (node (lf 123710025195679) (lf 9372062994310682837068) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 7674701303260138422298) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 774704900767809564) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 1144026463994478644) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 9371999958209550696550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 8560226090190170095654) (lf 3277151) (lf 3277151))) (node (node (lf 11208532131) (lf 981879282806915112) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260748) (lf 8265096210403906191418) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735787) (lf 8781442887394336833544) (lf 140203907735787) (lf 140203907735787)) (lf 131948911853575)))) (node (node (node (node (lf 1335443) (lf 131948911951883) (lf 1335443) (lf 1335443)) (node (lf 15302172834) (lf 139646432870440) (lf 15302172834) (lf 15302172834)) (node (lf 62128917192783) (lf 1053952271081603136) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 6493920523659648335884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 8264843990133075312664) (lf 5435957257) (lf 5435957257)) (node (lf 96768634421388) (lf 1035922479140732972) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120885273) (lf 8634031099575349706824) (lf 8120885273) (lf 8120885273)) (node (lf 17114718399) (lf 8560081965106489327636) (lf 17114718399) (lf 17114718399))) (node (node (lf 1677910037) (lf 7896107267041817853976) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 9372026947921477763116) (lf 12819259543) (lf 12819259543)) (node (lf 15101321425) (lf 8634112170965712289876) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 936849888300892192) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 918820090991247388) (lf 4228128799) (lf 4228128799)) (node (lf 15503909071) (lf 1035947767908483124) (lf 15503909071) (lf 15503909071)) (node (lf 62129453998121) (lf 828743704423596040) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391851) (lf 936859785516154954) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869320014209030) (lf 123151745286155) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 139646432968744) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556937) (lf 1026937269984591936) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145137) (lf 6272586616372495335436) (lf 16175145137) (lf 16175145137))) (node (node (lf 1543675923) (lf 1053925882802274328) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 954857684640202796) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 9150593976835685220424) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 8855392002071987912728) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 112155286831156) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 9371954913417183887446) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 918820090991345692) (lf 14966579351) (lf 14966579351)) (node (lf 15638012041) (lf 1053968763756265524) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621449416) (lf 6125039683181291503624) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 1080976068271767563) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 1117009263874179112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1035947767908483136) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 837753097467363352) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 9150485875051465343020) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701915) (lf 8412670172889455689804) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 8560027925209495666714) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 8855446045267516456984) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1026930672914726964) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 8855464099248444571744) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 828755801064947750) (lf 3424597) (lf 3424597))) (node (node (lf 123705863938193) (lf 8412724189696705167388) (lf 123705863938193) (lf 123705863938193)) (node (lf 128657491853515) (lf 1026922976333267002) (lf 128657491853515) (lf 128657491853515)) (node (lf 1957999) (lf 8191102041038283653128) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 647215) (lf 1053965465221333003) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1080990361923141672) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038163) (lf 1053968763756265536) (lf 14967038163) (lf 14967038163)) (node (lf 2023639) (lf 8559964871516177481748) (lf 2023639) (lf 2023639))) (node (node (lf 10256777027746147745798) (lf 8264979098121896673304) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466515) (lf 8634040091381441675308) (lf 1466515) (lf 1466515)) (node (lf 140202699612375) (lf 8634040113371674230868) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211553) (lf 6125057710773940551712) (lf 3211553) (lf 3211553))) (node (node (lf 1946378253) (lf 1008892084880736284) (lf 1946378253) (lf 1946378253)) (node (lf 4362592289) (lf 1026937269984591924) (lf 4362592289) (lf 4362592289)) (node (lf 57731273498697) (lf 9150666053121420951658) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 828759099868315690) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 1053936877918584872) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 8265105217603160948794) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 1044936277747367944) (lf 132507192058063) (lf 132507192058063)) (lf 837764092583575563)))) (node (node (node (node (lf 2483101701) (lf 918836583665713163) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 1116994970222805032) (lf 56628003282983) (lf 56628003282983)) (node (lf 62127843418129) (lf 954875276826345536) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662138960) (lf 7674512144379207122956) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 9150287705672744402968) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1144008871808237612) (lf 4228259887) (lf 4228259887)) (node (lf 8120868937) (lf 8043744296414825070664) (lf 8120868937) (lf 8120868937)) (node (lf 140203773386943) (lf 8191264177221939052564) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619751945) (lf 8855337958876459368472) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577454231) (lf 918836583665713204) (lf 16577454231) (lf 16577454231)) (node (lf 123709957996704) (lf 9150639019429028773972) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 8191210140623480274976) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1008892084880834588) (lf 6375596059) (lf 6375596059)) (node (lf 126458200178888) (lf 1144034160575987764) (lf 126458200178888) (lf 126458200178888)) (node (lf 132506789404901) (lf 5903633718300100444168) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539307) (lf 1071971072872398928) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13422952585) (lf 128649974513675) (lf 13422952585) (lf 13422952585)) (node (lf 57727112241161) (lf 1026930672914726952) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085556881) (lf 1117009263874179136) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 828750301761896460) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 774702703086764056) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 1026915279751872556) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 8634112164368642523208) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 7010528442413815775254) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635278484) (lf 8265105198911463276568) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 102816283967642) (lf 123151745286196) (lf 102816283967642) (lf 102816283967642)) (node (lf 195719848542244) (lf 9371981935014948159574) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375437) (lf 7010555471708161441828) (lf 3375437) (lf 3375437))) (node (node (lf 35736342732825) (lf 1008892084880932892) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107132035209) (lf 1080992560946430004) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098538) (lf 8560009900915381501960) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3252619))) (node (node (node (lf 112160656195725) (lf 1144030862041055243) (lf 112160656195725) (lf 112160656195725)) (node (lf 102815948431523) (lf 1117010363385823272) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 1144034160575987776) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7010555458514021908492) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 954846689523826712) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491159056) (lf 9150503889449974857772) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 69825364451407) (lf 9150548943038434689100) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 8634103130781108699160) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893935505438) (lf 1117002666804314164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15638257831) (lf 9371981940512506298464) (lf 15638257831) (lf 15638257831)) (node (lf 3277145) (lf 7674638259462424887334) (lf 3277145) (lf 3277145))) (node (node (lf 1008894837821505688) (lf 9371954881531346681884) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 182524299550794) (lf 1116994970222854202) (lf 182524299550794) (lf 182524299550794)) (node (lf 69826572574823) (lf 828755799051681800) (lf 69826572574823) (lf 69826572574823)) (lf 83567178874891))) (node (node (node (lf 1695889) (lf 1053967664244621323) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 1117024657037197352) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804653068439) (lf 1080992560946430016) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130745) (lf 8560009907512451268628) (lf 16712130745) (lf 16712130745))) (node (node (lf 118207768879251) (lf 954846689523925016) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 8634058105779951190060) (lf 3557072917) (lf 3557072917)) (node (lf 9371954918371161194702) (lf 8634058127770183745620) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397525) (lf 1144000075715117084) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295867593) (lf 1117009263874179124) (lf 14295867593) (lf 14295867593)) (node (lf 62129454243881) (lf 5534653800828964536328) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391845) (lf 8191264189316566958122) (lf 3391845) (lf 3391845))) (node (node (lf 15235113123) (lf 102258474123304) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 8486511182484352008250) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 7674755336560062316552) (lf 131407411994799) (lf 131407411994799)) (lf 954857684640038923))))) (node (node (node (node (node (lf 286725) (lf 112155286732811) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 119852807651368) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972619) (lf 918844280247222336) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017742) (lf 8781695088973470040072) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1187857) (lf 1144046255204073483) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 900814488306352172) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120885333) (lf 1144050653250650176) (lf 8120885333) (lf 8120885333)) (node (lf 1720444884563640414) (lf 6494001592850987663380) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118208171532435) (lf 1035911484024553496) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819308711) (lf 9371954890327439704108) (lf 12819308711) (lf 12819308711)) (node (lf 9371950412022486253726) (lf 9150593983432754987092) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260711) (lf 7674611234566125731872) (lf 3260711) (lf 3260711))) (node (node (lf 87971467575444) (lf 7895981168451274506268) (lf 87971467575444) (lf 87971467575444)) (node (lf 15302492360) (lf 1035945568885194804) (lf 15302492360) (lf 15302492360)) (node (lf 62129454227529) (lf 8559919828922833928200) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408231) (lf 999900284157935664) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 1080966172666970123) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 119852807749672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901350691461298454544) (lf 1053954470104891456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194345) (lf 6051207673089068548108) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879456905) (lf 83567179005976) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 8264979109117012951084) (lf 4228243495) (lf 4228243495)) (node (lf 8120967193) (lf 9371909869724328706120) (lf 8120967193) (lf 8120967193)) (node (lf 2040049) (lf 6051252714582900473878) (lf 2040049) (lf 2040049))) (node (node (lf 84122774184073) (lf 8486421091800106762264) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974287171734) (lf 1026922976333217844) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15504023779) (lf 8412697199984778100822) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 8560289137286418513952) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 1116978477548339228) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874249) (lf 1117015860944044084) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 828744803935240200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342703) (lf 8191291228506517274698) (lf 3342703) (lf 3342703)))) (node (node (node (lf 352267) (lf 1008916274136809479) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 1008918473160097832) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8855446076609906966728) (lf 1035945568885194816) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 679987) (lf 7674584201973245181964) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 8264916047727113371672) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 1144008871808335916) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060489244874) (lf 9150639012831959007304) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260685) (lf 936849887629803542) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 9371909843336049639448) (lf 50031738740763) (lf 50031738740763)) (node (lf 483357) (lf 136347495432244) (lf 483357) (lf 483357)) (node (lf 127558718603428) (lf 9372062999808240975958) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211601) (lf 936849888569327652) (lf 3211601) (lf 3211601))) (node (node (lf 87046200935750735069642768) (lf 1116978477548437532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1144050653250650164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 7674584199774221926408) (lf 131407411765419) (lf 131407411765419)) (lf 3473785))) (node (node (node (lf 385041) (lf 1144031961552699403) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 1080987063388209192) (lf 129205167022243) (lf 129205167022243)) (node (lf 981902380739747986) (lf 1117015860944044096) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130775) (lf 8191264172823892541452) (lf 16712130775) (lf 16712130775))) (node (node (lf 954848893111279762) (lf 1035911484024455192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1080961229026328720) (lf 8634031084182186917932) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105785658223678075989245982) (lf 9371999943915899535436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 7674638252865355120666) (lf 3326231) (lf 3326231))) (node (node (lf 981886983818403986) (lf 9371999915328597213208) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 1053954470104891444) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941351) (lf 9150621013826612281444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 999900283486847014) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 900814488306286632) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 8486403096093294919738) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 828759097586614280) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 918820090991050763)))) (node (node (node (node (lf 155659) (lf 125351036878859) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 128649974415400) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1008916274136809536) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 6051198665889813790732) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957261) (lf 702645109048705048) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470564) (lf 981879282806980652) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510272537) (lf 8265096218100487585864) (lf 6510272537) (lf 6510272537)) (node (lf 17114783983) (lf 828755799856988180) (lf 17114783983) (lf 17114783983))) (node (node (lf 1253401) (lf 1143997876692058136) (lf 1253401) (lf 1253401)) (node (lf 16577405095) (lf 9371981911925203976236) (lf 16577405095) (lf 16577405095)) (node (lf 53332689952801) (lf 8855464092651374805076) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 8560081971703559094304) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 837755296490618908) (lf 1302559) (lf 1302559)) (node (lf 14430101705) (lf 1144031961552699444) (lf 14430101705) (lf 14430101705)) (node (lf 57731139051561) (lf 6124985639985762959368) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309929) (lf 8560226095687728234544) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760533807327459983364) (lf 117653516058635) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 128649974513704) (lf 15503581351) (lf 15503581351)) (node (lf 132505178595533) (lf 963886874261880896) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194289) (lf 7674521151578461880332) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027202705) (lf 1008889885857480728) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 9371783753541599313964) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449786056728) (lf 8412724213885960978504) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 8412670144302153367576) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 1116994970222805044) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 8634085150467459645526) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7674593222366639472676) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 8412553052910864777244) (lf 12819095707) (lf 12819095707)) (node (lf 1646729) (lf 1080989262411497524) (lf 1646729) (lf 1646729)) (node (lf 1117024664621465828) (lf 6272586614173472079880) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457393) (lf 8781695136252470034526) (lf 3457393) (lf 3457393)))) (node (node (node (lf 81000833945388945089052676) (lf 981896874993221643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 981901273039798312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906933904) (lf 1144031961552699456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023603) (lf 8560036924712169029644) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 8855211858086892765208) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 8043681230626878980140) (lf 62125695672361) (lf 62125695672361)) (node (lf 999919527894007962) (lf 9372062992111659581512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 828750302701420570) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 8412724187497681911832) (lf 87421711769747) (lf 87421711769747)) (node (lf 434221) (lf 963880277192015924) (lf 434221) (lf 434221)) (node (lf 108203214782563847118798886) (lf 9371972930014716657754) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 8560226089090658467876) (lf 3342673) (lf 3342673))) (node (node (lf 123705863954585) (lf 8855392004271011168284) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314800843) (lf 963872580610555962) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857655943338) (lf 6494001586253917896712) (lf 130857655943338) (lf 130857655943338)) (lf 3359103))) (node (node (node (lf 647179) (lf 1080983764853276683) (lf 647179) (lf 647179)) (node (lf 1053944578930204834) (lf 1117018059967332392) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295908500) (lf 1080989262411497536) (lf 14295908500) (lf 14295908500)) (node (lf 2089207) (lf 6493929535256949604372) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 1143997876691959832) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8043744281021662281772) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 8265105231896812109908) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 85765396955164) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325151) (lf 963886874261880884) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 9150666050922397696102) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8781587019075087368230) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 1008900880973791272) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 909828288926007304) (lf 132507192090831) (lf 132507192090831)) (lf 131948911853579)))) (node (node (node (node (lf 1327250) (lf 136347495333899) (lf 1327250) (lf 1327250)) (node (lf 125355869642914) (lf 102258876825640) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750395977) (lf 1080973869248479296) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 828743704692031500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 8412417942723020161048) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1053936877918650412) (lf 1433647) (lf 1433647)) (node (lf 6510256201) (lf 8855392028460266979400) (lf 6510256201) (lf 6510256201)) (node (lf 17114587327) (lf 936849887495585812) (lf 17114587327) (lf 17114587327))) (node (node (lf 18143619768329) (lf 8265042148516679974936) (lf 18143619768329) (lf 18143619768329)) (node (lf 12013854871) (lf 9372062976718496792620) (lf 12013854871) (lf 12013854871)) (node (lf 123710025113761) (lf 8855473099850629562452) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 999900283084193824) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 954848888547082268) (lf 6375612447) (lf 6375612447)) (node (lf 14362984648) (lf 1053962166686400564) (lf 14362984648) (lf 14362984648)) (node (lf 66527500509225) (lf 7674512142180183867400) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 999910180299456586) (lf 3441003) (lf 3441003)))) (node (node (node (lf 110511187435657) (lf 125351036977159) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 954873077803057192) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178579145) (lf 1035944469373550656) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 828747003226963980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 1080947480969150488) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 963864884029161516) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275482) (lf 9371954905720602493000) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 9150539907251877609496) (lf 101715631349897) (lf 101715631349897)) (node (lf 104466155454634) (lf 116553870213172) (lf 104466155454634) (lf 104466155454634)) (node (lf 195720049893474) (lf 8486529212276024311894) (lf 195720049893474) (lf 195720049893474)) (node (lf 3162443) (lf 7010528450110397169700) (lf 3162443) (lf 3162443))) (node (node (lf 14966841503) (lf 954848888547180572) (lf 14966841503) (lf 14966841503)) (node (lf 15638077641) (lf 1080990361923141684) (lf 15638077641) (lf 15638077641)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227)) (lf 3359091))) (node (node (node (lf 112711552868493) (lf 1144026463994478603) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 1144030862041055272) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 1053962166686400576) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 7453250294686092181516) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801187861) (lf 83567179104280) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695639569) (lf 9371846803936382615596) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825498701911) (lf 9150539935839179931724) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 9150593950447406153752) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 1035937872303685684) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040927463) (lf 9150612004428334268512) (lf 16040927463) (lf 16040927463)) (node (lf 3490133) (lf 7453250308979743342630) (lf 3490133) (lf 3490133))) (node (node (lf 123705863905425) (lf 8486511165991677591580) (lf 123705863905425) (lf 123705863905425)) (node (lf 128657491869899) (lf 1035930175722225722) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856929895) (lf 8560036922513145774088) (lf 62129856929895) (lf 62129856929895)) (lf 3473791))) (node (node (node (lf 81605370723245044590002182) (lf 1080987063388209163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 1117019159478976552) (lf 3288703019) (lf 3288703019)) (node (lf 14430134423) (lf 1080990361923141696) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 7674539170375017906196) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044749778950) (lf 8412553050711841521688) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 8855401020266358947884) (lf 12550824099) (lf 12550824099)) (node (lf 122610245099679) (lf 8855401042256591503444) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 6493992592248802672672) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 1026906483658653724) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1035944469373550644) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273498665) (lf 9372063010803357253738) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490145) (lf 7010555475006696325162) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 1080958476085461032) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 8412679170193105797178) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 1071957875511640072) (lf 132507192058031) (lf 132507192058031)) (lf 94562295316487)))) (node (node (node (node (lf 1409392645) (lf 954865381221548043) (lf 1409392645) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 109955995140136) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 62128917192777) (lf 963882476215304256) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138928) (lf 8191020978444014092300) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715085) (lf 9371648634557661675544) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 837764092986343468) (lf 7449485359) (lf 7449485359)) (node (lf 5704851481) (lf 8265105225299742343240) (lf 5704851481) (lf 5704851481)) (node (lf 1148553160883421374) (lf 8191291198819703324692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214797333) (lf 9150485864056349065240) (lf 2214797333) (lf 2214797333)) (node (lf 855785096216887446) (lf 954865381221548084) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1859683) (lf 9371999948313946046548) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 8560145022098342395936) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 15436792014) (lf 1026943867054456884) (lf 15436792014) (lf 15436792014)) (node (lf 136904835916005) (lf 6051207670890045292552) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244399) (lf 1044957171689521246) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13423018121) (lf 131948912050187) (lf 13423018121) (lf 13423018121)) (node (lf 26940786647049) (lf 1035937872303685672) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178579089) (lf 1144030862041055296) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 7674566187574735667212) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 7379472332187444281368) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 1035922479140831276) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066955) (lf 8855473093253559795784) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 7453250300183650320406) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 8412679151501408124952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855786745484361882) (lf 125351036977204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 195720049893412) (lf 9150639020528540401750) (lf 195720049893412) (lf 195720049893412)) (node (lf 3391821) (lf 7674638258362913259556) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777241) (lf 1026906483658850332) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 1117021358502264884) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 6125057697579801018376) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3375481))) (node (node (node (lf 112161729937549) (lf 1008923970718318603) (lf 112161729937549) (lf 112161729937549)) (node (lf 129204227498147) (lf 1080983764853276712) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 1026943867054456896) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7674638245168773726220) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 963853888912785432) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 7896161321232462676012) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451359) (lf 9150593979034708475980) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 7674611231267590848538) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 8855464059666025971736) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719620923834398) (lf 1144024264971190324) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 16040911075) (lf 9150639026026098540640) (lf 16040911075) (lf 16040911075)) (node (lf 3359067) (lf 8560081975002093977638) (lf 3359067) (lf 3359067))) (node (node (lf 1008894837821505680) (lf 8486529180390187106332) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920104460) (lf 1144016568389730362) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574767) (lf 7010528434717234380808) (lf 69826572574767) (lf 69826572574767)) (lf 1008889885857349643))) (node (node (node (lf 1433759) (lf 1080989262411497483) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 1144046255204073512) (lf 3288703013) (lf 3288703013)) (node (lf 16577650839) (lf 1117021358502264896) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 6125057704176870785044) (lf 16712016057) (lf 16712016057))) (node (node (lf 10671562903) (lf 963853888912883736) (lf 10671562903) (lf 10671562903)) (node (lf 1387137825643986964) (lf 8855419034664868462636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265145767599913156766) (lf 8412724220483030745172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227941) (lf 828753601639006240) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397517) (lf 774704901304713244) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369609417) (lf 1144030862041055284) (lf 15369609417) (lf 15369609417)) (node (lf 66527500755017) (lf 6051162634893771505672) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 8560199070791429079082) (lf 3424613) (lf 3424613))) (node (node (lf 8338730055520019054755) (lf 4295393320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712335) (lf 9150611983537613340730) (lf 1712335) (lf 1712335)) (node (lf 140203773485263) (lf 8191291192222633558024) (lf 140203773485263) (lf 140203773485263)) (lf 981879282806915083))))))
set_option maxRecDepth 524288 in
private def p39023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf63e586fc8c931edc32450e58122008c872511d804e4472845c0b9004a422a8a1c1912285452e04e80389fdb02b47f643bd81520ef28a4c2bf21014396872802ca28f09cc10851458246071a8a1c045016e05b40a451418a1a072289fc09f03b144f614e809706ee0b62377c04703360cc43778148a12709cc84950dd8336009c86e46ef8dde095289dc5030a0a432e23084cc8ddf432c3775069a13e1cae3b7872a8e0b0a9c0cd833120d20d8438287bd0e4d42b626b8aee8e771cb439d46e98f921ba2364c29b011a41a413c86c88d9b010c046828100420132357c097009242b428886af0d9944e61038fcaa26f069c042513583da0852899c0fb01991c463888254a2630ae4308512f8b4a00f2369c57b204901de3698076a15b0fc4856512d815e44ae1ff8084a25302bc893c4010109449609380388e3b008c03b80230e39448e30c8422a2430ddc0e2511fa19a072284ad09500ed44761509068a23702bc88c47398f961ce288cc2ad0109445e01180770d9a1f2435b8031000e1ee288ac2e10109139e34284e6a12f01dc84b80f2a22702848884a7994ea29e42f08a7ea2230abc042510fa1660722886c34905b1442e03e82eaa213006402846d18da201da883c745084541ce83980768da31b4435d80308daf1b5c03b51058d0a0d82881c023022e03ca7efc50f1fbd440635d8748a0db1b3403b47b9a0da0882384c7cd0f721922364c04d0d921c2287fc63705d543f60118235003a00b287dc3eb00b943e608b809104720a6c83d50f786ee0b7287ac50f084d43ce03c807f0d0a179c878c61305d541ee011909f0ede1c2410f8013000e41ea84fc0230d7e1b9484f5095a12a0892394c7a30e5143be31b82e6a1db1b8437647158ede1c52875c21521d307bc14850e783de0842367c6cf00ed3f7e03b84271fbe1b32872d0b30389438e099832ca1c3008c044804d005e437e35d86c4a1bb02e4078424f8662093a86dc45909a612da86cc4d31ab1435e0d790d585620dc2869c047049d4346123870d0f8d433e1a1834917b1433637086f6a1971e8c38950c98e9e1cb436546c98ede1b22863c0a105160b8a862c0a10516016a359c6b30e9d1c363d8870ca18701e401c50c18cb219e285fc28b031942f63e987618f9a1d823e1c7c50f851b5636a80768ea71f343a950bb8cc2135c34550b98ae63f2a849c09f21251f3e3e887cf20a5420620180848e2301dc84087108e1f1f2438750b786862a7285ac7bd0e0942ce37b86bb8f7a1aea858c117038942be0128077212e03e2856c09b00ed1c66388871905b51b0e3e586c2a157418c16d50a99f7e1dea853c7cb0e21425684a8704a143009c85050a5811a0a0416d46b380ee1acc36b50a38da201da850c1eb0441427e016800501e11c663e58718a13b0ff4042509ba12e01da84cc71d00ed1b863de86e0a12f1b8484ac7bd0da11c76369900901e11ac6358871ca127060c02d46dd8f921b72848c025003a024408b908f805a418603b90610d6d42363d186eea0ef0eac1c3500fa01e0b62380d0770e01422e0cc80f0a1130aec19250878f921c02375c7cb0dd542160f78270a10701dc37590818f961b3a357c6af20ff1bcc0e35073a0e61b5283ec07905c51b8e37187a30e0d41ee078802d20f31b7483bc7c90d6d41d637a86d98f961b62839c21f20e31ac4384506f8fa61e563e68794a0db1c2403b86b10da941ae15b826ca0d307ac10f5067818605a2832c2d920c701dc38b90618f921b3282fc2bb20bb07b411847af8fae187c35ac6b50f5d416e20585069f8319647e0505981020dc282bc1f703f2195a82ac1030649414e32c868aa0a31f0438fc7cd0e3d413e0418504a09b0bcc00b504ba006005a824c2d51611411e0f78212a08b0744821c0e3030d410622c84b6a07f116c81ec0e308dd40ee55e903986922a4a3ddc7bb0c911d563e28754a06f032c81ac0c90cad1d7e3e8875ea06702ac171503186720cec17b826aa05f195c816c0150a6540ae02a81d5031140a615b8268a04f0ad413550258d0e1874228c7cf0fa21ea2223c44700fa1142811c1f103de0cf2810c339067a07bc80fc2b704d5407623d84750199406e0538038a03310141eb50178176039280ac0150429404e35486ab0b69404616d900f8e021f2438b500d881606d423d84fe8e4b1f24392500b873219c41cb403b814a04c401d50098f461b8a803c399200b154c2ad8656a00707c40f98656a00319c47ffc40507313ff620283969ff7101c1eb4ff9881e02127fbc0c108cd3fd6325865109013fce33286809fe313542894fef814a04dc01c47698f921da20f1c1250176039a0eec1e300f207721dec3bd00793fb628b8feb8802113a7f4c07f03bd3f9e053803c9fcb0eec01e4fe381560ba27f0c0ab05d53f7e3e487449fbb0acc3074fdb880a0f427ecc401089e01e42814fd7835607627eac4810ce214061ff83ab073113f6280808109f93f4e05483b900793f4605483b900753f3e1f283fd07a13f361ff83b3072d3f2e33c85391f931f043bec7cd0ef93f1e1e084ba9f8b030406581869f8710c422180849f8319e434487bf1f7f1f443e74fbd8196058a7ddcfbb1a0a121c6984fbb891a126467b4fb988be005a7dbc4d31f6b116425a4fb39f6612342488c0e9f67302c2518c429f633134633848b1831) (q (ReplayFast.packedGroup 6 0x46c07b52a58a161392951c0a1050e017a950c1af066a058294fc65f0d114a76055919aa53702ac94cc1ab01094a5e206839ca52b0ab4142929383de09a23e7c7cf0f7d4a4622b84b6a51f161429f8fc99f9219e2946c46124214a2e291853ca51347dc2de52878c3e4a1635a87c6a507046c70450bda17a12da940c0ad013e387293fc5b90e3149f600c83db009d05260cc80b9029149ee2a48500a4f344042115277a1be013293ac133031549ce15b8084a4e3173480c526f816a02e4705526d85620212935c0c902d1425e0129096a4d306640a490ed01e5499e3398656a4cb01f403d869d0c19498e14c81e904ea0942930c07d0079497e30c82dca137064c84d80f6a4bb0cd4814525b8b7a49661aa824d066d495e3b387d90eca1e642ec85bb0c7a1a1a176c0a100bd0b96176807b05c949561788336a4a701640c65251a4a2494c50985891761494e2c98585141549465e18a110b1a2eba927c05d052149362ee857d0c3d2abe598834f155d492e2908538a493153c3c2877aa48f1ddc3ec4bd786922f5a922c4610991490e05e8160a4831764344523f8146113291ec53724771de43cb5215a42a0f8291cc0a300bd48de1f48384a46b1d041f0523388ba11ba918c3cd23a548be26d84bca45b0164915c159031548a633a8322a44f485490d522589a21a1a911c45b08dd48862689052a43f19d40818322a43b098419e521b8bb216fa90cc5290b95485e1e684c6a42b1e4c39e52138cea040c240521182b21322907c4d50971483615b8370a41714ac00b520988ba131a903c049008e16fa88ac2df222948160ea81cd010920ee13085cc902320ec1a48810a40714a42a3520184c20cda8ffc7410ec947f60f7826aa3f7012402183dea3f3012402391f4a3ef1f0c3cb43df88360f7a8fac5230b8147ce22b84baa3e319b434f51ef813e02128f6c3a5005d463e056918ea3d7025404480931cbd476620581a508ea476426081d509fd47a60d580ad224d479e0bb804ca3cb0a741bb835ca3c714b42e551e1853a0ddc36a872b06b9477e27991dd88c2131a8edc1ad018605828ecc4c11f79475e0538fe4a3ab067c07851d388c213a426351d188f645ca0b2c16102ca032c263471984ea07a438c51cf88e603e28e6c47109c9472e2988016a38b0acc8e251c9817e03041cf91c78abe159432b51c58c620baa8e1c5330cad47068a581848e23011c15183310e2146fe3808220a37b4374371821ea3770ffc1cc51b98f121d8c25a51b788ae12d28dad023042946ce0268345029141f603f907ca363079c87e91af8e02087a87fc0af21fd46b631a82eaa357102c1cf51a9875a0e628d3c3f30e6d46960d98084a3470ac417151a18a2e07828cfd0df009d467605d812901c9466e0d48084a0ff1b7483f5073854207ac023802720e54666159862b05cd465e097901aa2af04948ab51958d560baa8c9c2a5214546460418448a31f145c0ef518d87ea1cda8c5c37123130bc419e5187826a406a8c2c1f30a5208528c1c1b71ff14606307860d0a5a17428bfc5ef010945260d99148a2fb15241cc50f7881e43da18ac31d062a195a8bdc29b0a96185c2f24ff9857e3fe28bcc5290ba145de3718224a2eb0e9428880352166071a8b9c40b072d43de34e91628db71aec36d86e121ee00ba8b8c3ff072d45be28881c6a2db400c10a516b87fe11228b4c4cd0a0d3ec60d48fb0a2cf0e9401a50cd8a1a11cc0e390cd01e5404614d854b0c2e404411051658e6e41fa883c737220d458e15f860ea2c3408c108515f826a00e28aec27300bd43d685a90f4a2b711c48acc549073d455e0c181d8842f400c10b5155881a0e6284ac093074a42528a9c10f014a00e28a8c5211f95453e15f914d881a021238cc2990e32094234ac2bf0d2a0dc289fc3ad071144262a28214a1f7028c87d51038dba422a87cc0a307d6017a87bc0db090a03ca87ac19d07e6428a879c19d0e6d438601690792115425630c83f508453ec60998fb0826302940988038864f05cc1935091815a1122836c117211503661a180d8a003146c2274fb1830644fa377c67506410c9e05b86ee863f0c7c32783268fa30fec87946c980861b223dcc0270f711f3601390948f97064c84847c9a0021202377c2a30ddd1c160138704849f011c12747c587e643d23dec29d21ed139e1fd84e68f77010c87047b79f663ec23d8c19322051e9e0c990f88f4b010c8844031804600c2016c023005900ce0118032805f008c0174035804600d20a4c0450291087e013821e80a3010c0284251808e09420a5c04502950536022814c809b010c02643c380920f0a111c0270445089e01382268443009c1104225804e089207cc02501f103ce01280f281eb009407a40f7804a03da078c02501e10f1602483c4809f010c02747a388360f7212ac04704a90f1e02483c684a7011c12947898f8a1eea3bfc7c50f111de63e2877e8e7f1f3439f475b8f7a1d6a37fc7bd0dfd1b6e3de86da8e6f1f2483647358f921cda399c7350e651dde3bc87768ecf1de43b347578ef21d5a3a1c7790e851e663d887988f171ec43c547418f621d023c0c7b10f0119263e886488f271f443c947858fa21e12396c72d0f4d1e4639687908ee31cb43b8474f8e5a1d3a3b7c76f0f491e3e3b7878e8edb1e8c3b6475d8f461d7237cc7a30df1) (ReplayFast.packedGroup 6 0x2ffa662c56d0b4e0e5a65eccbd198950862d3856ca83f0d441a489c7093226f2a0ec9a5069a2d12a0dd3f928360d349ef899ca8372cf4a0cc4831671505e4d4834d169150563e190c0a827177494f5411834a0212a07d40b281b0d441a489bca81726741a68b3ca137009484d540981aa035c44a5407a47614e265dc497093232eaa02c659251d500e32c8fcaa8030ab417553db93564f6a9ffc1bf12094ff674b8e790a1e3a628fbd1f724354fee59f834d133d4fe69fb8351069226da9fbc997069a2cda9fac9a3069a2d0a9f9c25d02be005a9f8c7c90f6d4fbe0e1888ca7db07d415a8270a7d701ec03c8271002a05829f4c0bd01d54f9e24b8499090632929f2c497090624529f1c48d125526ae1a48351068626aa4e1c34906a2270a9f0c2b90c194f6e4c793daa7bf12642418b8c931f0d341a0898ea7bb125c24c8b5ca7b726441a38b18a7b3143473d53d796660d0458d53d58932126c4765399834a077a866c197219945d604a91748e23066c38846c9804e1b229c2c09527314de62049384a49315c492453678ae64de29abc09726cd397632f93569c8b397472253d388c2484a92fc09b24bd4aa601392a8a28b02448a252a587e64a928dec2a72379472620691c8a02308ec808535f80424d7a976c5d925d94c560ce9314a39f06848e7420b803a082a94ec2b1253949a605c9268a1df02bc87751e7803e479a917c459245d093e151824e8f8b02643e247bd812e1ef2273c1a309cd1eee00c87baa32b06c48ca53d183624dd29bfc0a126fd4d8e00f9362a61f069c98753cf8ae2492a8c7c1ab231d1e9604487a4a62f06c498b53c1a782017a9e6c26b01060f4a9e5c5250b814f2632184baa78f056426553c582b24f0e264865506794f0603e83d2a77f103c9dec2b901094eee1a4834310353ede1a4834f0ff1218e02488631f6e21b29dcc7c30cf14ede0ac938ea76b0bc419052cb840e4b2a9d9c7430f654ec62bb820524954ebe08b934aa75b1954192513d84ea44f29d5c40f036e1a74281530b83d64c2a9d4c4f524894e9e1a1834111ad198e331865d0cc235ca99dd33b1b4e4cec08c8db8a74b02bc055851ca73f161c9cf4cc38ec61d9c3bc87d90a7218f43454cc1997a330c2eb8cc8997b17742ec8cbc947f33042bc8593147d3306522857d19814e8e05382eaa7430cf41429020947b4e7c65d859314794e7e2ca859114dd49de00c9276a0b711d482d539d8a7e4e6e96c861ea62f032c98b4ff9813a3fe29ccc3a50a22109a9cbc6e301ed4e560f382a7043d4e4e04e805ca7230a142a29046a71f1174264538d8362490a9c5c657271314bc00b53878aae45529c2c5c72559409e0fa9026a4ef022493b802ca2af069c04f9156a32b101c26185028c1302ac8ca81e08c0f181c0418608a707098414752498a42492c2ee9248a70343b40a6537f850e016a9bec489091e1254683537b877601029bcc65b0a424be433c534da69a19e29b3c17726cd1bfe36286ff04194dde0bf805c89ff12c427f53758986058a9b9c193012e425a9b8c4670cad4dbe14382e6a6db193432a83289ef33e847cb85b91ef14dae1f28fcf26d348cc1c25367850201329b2c6ab08954d8e0bb808b009d4d8633a8328a6bf0a04028535d89c21dc4373535b8d6610929acc1e7043d4d5e2ee854ca6ab024c11c829b0e6e425c35b800500594d4e0f587b8a1430a8485051b1846a46c23e7c7cf21814d4613c82811b814d3e0ac9320a69b19243df53358a4e151a6ebd3351bad4d2e153907aa6931b7407853478cb21a1a9a2c3cd0b954d0e1ac9052a55f066495753418d46141299fc5210a6d364e6d281151b254cf608c8da6a6774cec08b811d1ce14cee73c81131d514ce611386e301f14cde6d581111b2d4cd61198deaa667045c08e8e72a6630a141714e959d2a364c11e8e86a65f3cbc11e8dc6a65b08e411a8f3aa65708d470051e5832a4792994c29b0f714c9e328865503fd4c9606480bf030d4c8e138932185e20ce298fc1e70552088298ec09d00814c6e2ae905ca6330fa41e85317898205a298ac4b3029944160d182ab22094c4e0cc80b901f14c4601281a10da94c3e092810ca61b130c7ed530b8542089a984c19f01f14c1e1e491dea60b027401e4f3d9e7a1792981c34916594c0697e8656a5ff06240c680bd02d14bf620485c307a54bee3cc8764a5f31f043be8536a5ef116c97ac6750cad4bce32282fea5e3148c29b50518cea1202320c5850c821e0429c863d0c8a19e482882fe8c831c843e382ff0c8219e2977c1a924e54bb626a92ed0c8618fc2dd906f0d0d4bb626a925725c54bae294825b0b994ba61e583eca5cf1764972c523247a16ea971c4d509694b862eb85250b754b7e02c8290a5bb0b0c30f52db9eaa3d8c2dc8f6aa5b31de43d651bfa37e00c296bc4190c394b567df8688a5a717543444f3d8ede1b5272ec27d04ea3972722ce4504f23cf2968c5230a714b3e2c98678a59b0f042dd52cb8b1214e2964c3c109694b1e1e085c0a58b006401645518aa2195a961c4d5096d4b0600c802f21be1e9295fc2b503ea08c295ed07901e14aee157905ca57307ec0fe8656a56f0bdc95ac65703fa0cf2959c04705321b52958c45b071616841c252af8172425a956d24507ad4aae1228f68a5530a9c0d190a2841708d40f3820aa54f))) (q (ReplayFast.packedGroup 6 0x4e2aa0fd41f203156761a48c14a83f507c9db945b12ff1a9c4bf54db89aa536aacdc329276a0cac08655998412081c4f75597aaba2d1aacac6730a5e195aac9c4db09aa34ca4d4ca9d06a626a24bfc97f203156468138336a03f0cf480f8338ab1f3d9411c8df0ab1b162c50f558b894656261a78ab0ab0f0d3c55f5585841227b2ac1c2f125ed548626d8d2aa9e7194c19b53f1892234aa9dcc205142925fe9dc941f2a0a4fc49db83c9130211749db84c92a1e25fc0ae93f329e54fc6a0f845d276e13241e4815d2a1e4fc4a7954bf841e005aa3cc6710cad51d61018a62a8a7020ca90541785e252fa9dcd41f276e4ee4a3c93b9283e4edc1a486a328a61964a1c852306a244e44b953b9a83e4edca3a941f276e1a8ca0b82f1283e1174a8793b7077e4fec9dc94872b0319cc9c5551f89aa1d8c3ea920f28df51bc829506f8bc2547c837929eaaff0bc4abec6690cad4ee632c85732772547aabdc4a3181155e6178833e9f933f24978557786962a2aabad51f20de55a2ab9c98112fd4f36104820713c925fe9e6897e93030d241a88980aae30d2455c556f96820d2c54a4afd95fa0d3c5cb54a3a9462f02ab2c3492ac955b61a589c6aad70d5492a555baab62cf2ab4c5e10cbe1a1aab3c349185955961a78ac4aac72aec24c8ac4aac30d24aafc34f157155761a58a9aaab70d2c54855599676555e1a58a8eaaab5544aa9c349069e2b1aaa8ca9d06962d22a0fd41f2031553e1a48c66aa9b0d2462f554b86923142aa4c7630ef24a2aaa3c34918d1551612691f4aa87081c4fd554186962cd2a90c07d07fa0b8c31d47858f0a1efa85cc5210cb642e2a8ed20b0a8d507eaa0941f2a3a54fca90898106925506a0f951d2a7e54844bf553faa1e0f240ac93c50992195419c83e90312524c977553d85e254ee3398324aa73131432b553780fe0762a9acac52a670d3c5a355318692267aa91c3492a4554be1a78abcaa5b2a5c1a58b42a92701540c49493031554ae2c592f093030d3c4c0550b8cb6542aa8ed41f2a3a4f14a90897f069e0d244c0497f92fe0d2c4c85529890e1264695551f8a4a17842dd5425815e0b8a9e6c34d2a3d4f069e693c1204e05649468189002e13240c581fb0c9a03a49879424aa4f0d24a92c34f15695476a0f93cd2a3a0e2aa91c34f15815486a0f834d06a2547e1a98a84a79b00549e6551d802e07f40f7951b8a8e16ac1c2551985860a3a4cec3491339545e1a88b3caa2b197462754738692223aa0fc6a7283e54049fc541fa8e61aaca80941eaa270d244e055118a4e16742a34995932a0d3459a5473aa021aaca39550f88ca057c264550d80960a52a85c5730cf154261038a52aa0f081c4b95505880a0f4aa81c655067154060ac84c927861194a2054ff82c64622a7ec48713a553ee17894f986ca0cdaa7bc215051d53d62438d2ea9e7445400b820f051d52fe1b18336a8e751cca0549c3a97e2062409c9c3102553c63368656a9df01f41eb54ed838206f44a754eb9f7211bca74c0e1002d539e26d84b4a9cb037c89954d98692081c50f53ffa7fe26fa48cc919195e12a44a749198946129c48c4d3f9a7e536465984a7123534fe6638d5f091634faa71c3e50a39538623794df817a005aa6dc4d71a4d4f5ea6d93d6a9bb1e5c3bc92f0a7e3117426493f323b60df435586a727e1536e1a4834317914fc64d593f0a9b3128c2488d2ea7e3263c9f854d78cee1ab25edc34317b553561568270a9a70054138808307ad534615b94cf835e0dc2a66c0a90079532e3548bbea9930d045914b2986822ca2a63cb25298b0d0459e54c38a3e14daa60c34906862f4aa5fc349297552f61a18bdca9770d0c5ef54b9869252de1a18bd0a96b0d0459d54b38a8a0a52a58c349187552be1a4890ea95b0d2462954ab86923162a54c34918e1529e20f85950c39529621c8084a9470d2464054a1869230d2a4fc349190d527624c8c50a9370d2462d54998692315aa4bc7930f5152560e58084a92707440745491893a2d62a45c3672915523e3b387d90d0d5236208861ca69b149432d934ca91719bc34f478388d61d5c3c1548983fa07bc2a3548793420d345a05485a8f251d2a41c57928ca5056a0a87d4a903126424e8cb2a8ff0c8ca3ec1ad0186058aa3dc0ad089d51e61a88349138d51de2c2861ea8eb269c1a68b46a8b35164a0e53b9a7721e5aa39d473069a12645a354738932269aa38d453282d51be1aa8145067151b60a283550f120bbc19c546b8f2a51a63d5861ca8cf107c30e54658cbe177434354638a464b2aa2bd3cf0c3e08cc2a74d1ba8ae346aa30c2010a7d517e05782eaa8bb0d3459d4c7d98fa177463a545b93864fd2a2ac35128a951661a883491389515e2ee8d14a8ab0d244dd545386a20d244e454518bb2178465f544f8bb217846ad4d178bb2178468b53e589364f92a26c5d90bc22edaa25c48d09463232a24c45725c5511e00b82f9288b118c32b5443890e2e0aa20c25d002d50fe2518b4ca87b035c06a888ea87713543e753efa8160d349f7543986a226faa0dd41b281a0d241a889c7091a26e2a1bc09b220d44e62c69138a86b12345b754338ebe47caa18c1ef002d50b6a16942f86860d245e6542d963e50ae1a08b36a85301fc0f04b3186822cc2a13c0c1002d50960998324a847175c68c4bff86b2) (q (ReplayFast.packedGroup 6 0x141403e832b00be0c949878188a56f056495b866708c2573495ad2b5203d4ade95b86a10a265a0422e8388a56f056435092b72bfa5a0e946846109e60f4c26655fd8a26573c22e838aa78305649e084caab9f056490884cd20622b22a0cc1592bf94ade0ac92b70cce1184ae692b52b9d4ade1be92b7069e549c1a48483156d4ade0ac837d05e219a480f92b708c25064b418a8aa8330d2ca0c8b36ad07120c546568182b2133490883c920621412b3fc205114559f61a48c6eacf70d3c5615677acee2ad2b3cd2d90c4959de24b8ab0aceb04a40968186abfb57f480f5673802a03a2b38c40907ad529621594a4acdf47ccb36d2fb0b7559ae2899038acd32d541a48c10accf58fcb33552f87820f7281cd0392a5e2cfab33d589166559961a48a8eaabf557c59d563f869258fab31d5612ab15986a91952cacbf0d24aac565daa4a2cda81cc34b2071590e80f833d002a119c95c56418902102c281561988320f7291ad2350ec9584e07481868a27144cb0953c5ac82323424789128a274f14289955aabeb590c64f8489122d554603e85048a27144c0ac93c52aa258642d695f4acb7129464c560981021122289d6090a25596624f8b52acaf0204226565585a20b3c511565385aa2ac2289c513278a54b2289c513278a5562b28c6a71731593e16882cf144d593657f834b18b1592e30f87ab2bb21ea2289c513278a556a289c51306fe55449e295412c931a9caf156478bb256d2b22c5932b6957663ca8fbf2b81144e9e285132bb1590e242849f1279590624584a512555766aad95d92beb125cafa563f86962a1ab1ec4d728c958263509550a78b554435093c493db0b544f654a785aa27ca9e2d3c5294e0564b0454a7ab4e55441a783492aa6548c55c94a715660f04976963b8d4e2b0aa53cab909aa1a9c56185d906fe5734558925b294e2792b1cc41b0c4158de1958680ac6b0c1c19b53c5ab4e5544289856f0b5216b42cf834f0692554ca918ac315622afc2ec841f0cbe409426884d5278a2ae2b19c3c125c158c6168861eabfb0054afe562f8bae3572b16d62d15760b544f7562d85a20b3c514525b8f561ea43ca8fbf0d0e1a3431e925aac5716842b65629880e0f4a9e2c159278a132ab03c4612b5d565e2ec82d12b695546b0395972c0e144caad84992bb15506aa88add2a815826ae69608ab8b07bcae25627a3fe0f72a24c3c12891581eb039564ac4b061c0c5809f00bd4d860819360ac47115c7e356218836587e2ec861cac1358248108546a4cf149c9335607ac0e587a961c4572585587e2899526ac3b13d4946561b8692303ab0cd6090a8e408cae7560fac1e4f9ab0bc499093a128448b5289a51219e2b0ad5652b2d584e2899611aa4e5762b07c49b093e32d264dcd090946326ab06c2cf2b69582e17b8336ac13194c295901eac0f1264ad3557baaf630caafec0e92bbd57b632d8bbaabb32a2cae1c34b166d50fe1a48c7aa7bb4f745ae8ba7092e2df29eed5c327ba50faae1cb53093a2dcaa25c5812add4f9e4ab891f092e24da564c4070a091dd656493e728961dd27d3c1ff04c60212564d5c31f4e2b22ae1ccef1a0e12446474fa7890e127464f4ac9996a1214699477599f2122c64c466d821a0c7a289d5fd0a26116c33395d88a2757f43508383070257f435384472b8619b427e95ed1f4e57bcb0095f101c64114237814508a62b243ba85130376063402f809d0656050ab02c49116a5580e25188d8ac03106c20f8b4aabfb19b41c095fd207e556cafa84a3094a23b2affc4a916a54116071904500be062aafec66d0702556cafdd5fb0946122c5c655fb96ba57e62468b4eaa83550454455f78a4a175c2de55f5950e0d2c59955f3951a0d2c59c55f1abe223642478b4eabe3129424588de9f4f57bc80c8b6917322ef45ad83c11f4d57beaf78b9d09a62e3aaf7c4d709aa2e02af6cb9117062d945d18ba9174a56ae1e095aaabd727fc1a589e0abd30cb418f55e7abc2238c24a8b82abcb2e2c85d8bc4abc72a641a58b44abc3129c24688deabbf572419c81a9030d5776aee85910b262802aeeca110b2e2d6aaedc5930b022edaaebcbbd0b222d62564c76115920d2c5a18b351f8e2cea564ca9715123f1c547466d95921a8456495d708b619b4aecd58b2b9d575e1a483810f6d5756468848f15f1574e253848d09462452ae8c45b29e1573eae680171f4b055480f4f1d9e3a12542548c9e9e3b245c248893c9e373c6c7d285111e393c6e286850b1e35573617b82f9002d572e29581feab93061c0c5809f03c1571e051844eab8b0ab4135507581b641d40e34ac99592570e22e8159099a4edc20395bd87060f4aadcc5d9268d562e17b852b0cad2b761e092ec9593554cad3958b2a4656f4ab0838107060d241a78ac325da0f0456e8ac92b72122c56c558b8702562cad355c18a4a178492d929eab170d24ac555bf8b3e1a02adec6a72ac93e9e20b8fa6ab77135c62055b988b6488c070920b0cce005c17b8656ab6f136c9a355b5a50e4302ad9c5dd0af21872ad8c22d2b5f15b4ad6c40d072d40c603f81b7206156ae22c84db24ae12d2ad4c4db0d0d569e1a783491575539e22c94e6ab3719a417883370672409c0a881552b35569617883670671568e126953f85e20d9c19b53c5a78a54fc9e055a18cd64e2aacfc01705ee) (ReplayFast.packedGroup 6 0x2da420b8b5aad5f0d2460656ad968e2f0c16a8a12a93f527c5e356ab8a5209842e6805925be0a4c159862f041e0bac055801702aa0622a0ad415268d5aa65b78349185d5a1e38786f298bb014c1484b9dad0e3212577cc5d06922e72567d4af11dd23165778acf0926231257dcafb18795a6eb4d84872d36128447f56a78bb24092b35c2ad05cd09de0fe86ab04ed58ee5c5849116b55796af2924084ef5984b1d85232cd609dcb538a99162a196489c89f6ad4f58ec29196a92d4e5552b54cac7150a196489c89e4ad4f17642c295b506e63f02b32d665157124ce499848709422502b52c49512695a6e617849511f9350e1df83ec99333264b4d849f091232924b4cd2112d212246a14afb989a122448648d395ae12442548afb207e234aaf1cb8f207e23ba13bd63b2aaa09dc1a795e2ad4723742548b4cad4316344fb492b893a12a449548bf917e2b3425488c2917f124424a88be95bf2b7c24384a111852b7e56f8495118124ce67a849512655a7eb4f849d090e2b32b4fcadf09222b2a650d69f093a121c650569f992a124467a569d8ce215b264cccf9126e124c64c569b923e12144a24af995d62be424488d0ab130d24ac456998cb219746a2569782b21332b4ac28124ed5a4e30c935aaa9355247e35691865a0c92b47c5230b755a362c5858d0b0a290ab45c6ab03f9579692c9682aa5b5794a9656898ce615b2b43c34917895a162c68a30ad0330fcb3dc34916fd59de274928caabb0934aae54698efa51a2b35d65f2c2940ae1b183652055597e35481fcac930d2c63d50bd8cc2136c22c90bd0d0d590e03e8506a05707f40ac902b010a0f2427593c6887b10f42168084ac771a940fe55a7929e12546955535a5f63f1a7d2c48d094e24fa57ac48d19e107f6b3582f103f92b9e24c8a8a95b3121c69a48cd82b20ce2465c4a1115d1a6e26d946e89e712544ac41fda77207f434d848d094e1264279834f15ea233481f8ae689e707f424c84a70d3613cc29195350cb244e41a78ad9119640fc4f448cb9f4a230422d936711963a76338938a95b3135434184a70946123425895cf09fa2b3446180e306fa411456c83d5028a0f04ad382fd1d3954d60fe84a7091a1a6c7d29535069e570c22d903f11a656849b388caac5f1d3c37d55fd86920d3c4f255c386922ada13bc5d904ed558622b946f8f821efc3b08fbf28de12da34dc1fd091a129c24c869b151a2a2c81f88b88d3707f4253869b292640fc1a588d6a9271234af9469b83fa1264ae144f38d3619d4279845b256a0564ab0845b0cea4ad40ac955889e71a6cb318fa502b211849468339099a13dc279836307a6524c04255cf891a126456f469bab9e54d434d9560ab9f54d434d9558a937526c5cd53b786ce19bcaa0469b82b20ce422e93b72b9e1a6c95a55a7a5160f043bd875f0971566e1e0951eaacb012c1f050318bb240c213bc58504ed54ce1a5959a83fb07f4ab2834b03fa54caab2d56515355646ab28b9a84f70d2ca99427784ee1eac3be879525a209ecb415527aa4e2a2aaaed4dd2d0529962b9858d14c954d69dc9611093254d40fe95652ab954d6b08849903fa54d2ac2c3491515557e25084871279556e4968cef0926323aaa9cb03069e2e7a96ad2d50f51550e03b876d09c1550617895912769548e330845909b642f43454fa5802a3e92a47c34917494ee6ad3955a83fb07f4ad393b8a89f513cb178d60a80f0d2461953b983fa556a92dc2072b0940c6102858925a24b6413b45138bb2162434390a925a109fe13f834f277109feaa18a9c83fb07f492d81fd2c920d3cb1d41fd83fa1a84818827f280e144aa33c63f096d501e1a58f4b06925502289c6a1206207f4b2f827faaa6557c289827f069e5502289cab315ba2b020fec51320721a9c0fe952d24b71a9caf241fda80e07f47a5d523152d07f6a0395fd28ce13547a581fd0bb20d2492d9677291e59ec3b092c3028a590ab3dc7ab0fa6187c1b9868cacef0d2424d88b8a4b717641a48a8b06fa496cb1f56438cce0bc41959055204e0cf2a33cf4b20625994a03c34b1e9542ee16a90ba9e9757f428986a703fa199c350903128ce40fcaaf940715822a14b3b85d906561a042d38219279a181c7a55407a80e09faa47c5892bd5519eafe9031291e22f455c8ac109aa519c24d8ab4a8cf17641be8ab124b7519cae6925aa91f09fc81895fd2b36501e26a85d905e2496c13b8589069e57aa13fc34f168509de291861f04ee09fca039682a8cf161ca3350bb8b12187a0fec1fd028a1a9c81895fd2176523aaf2c3492bc542ee1a5966521760d24546548fa91e54b6b3d8b44a91f56eca968ab71572523c560552dab76566c1a795f32a5a523e33090db0bb2523aacdc34f1675554eaa98b48a177436c3b387d921760d54acd41fd83fa59aa639cc7306922eca0fec1fd0d4240c4afe95e505e219a4b21837d2d0142b626a90acabcb1a9caf786690656566c1aa952d0d0215bc978877b1f7e57942ec868c83fb0bc40fe493b89aa135c49d55bb89aa56eaafec6a12aa907f680f833d03fa57f4abf5681869e0d24b4056838a4616f2b40cab709162ac2afed5df2062407c00a846d08cd5066639834b16154f061a48c76a56f51342eb8bbaa0631a840ac92b72d060564ae7864d0caa1174232833d2832409cb1293c12062)))) (q (q (ReplayFast.packedGroup 6 0x3dde33894449e6f5c4c31d4e559c8a3ddc72a82811e6d5dee0db8338aef35824b8457779ef24bd2bbad0cb09965dce2008504aee304d4196576f86862f3ab03c64d2c0d5db631c83ecad93055cb6452f588c24bd2bb5d69d072d5d960419764aed30ab415985ccac1301e4b045767835a04328d1d71f23455d9603e82e2aec707bc13741f183e20842bb0c1af02d15d7e00a8210aebb1d7c9074be197c22f9424e8bec97c312645f050b7868a42dabadc08304d15d66079800f0e6d5d5e05a80f2aeab14a42e685d10bde0f42ba9c2b704e15d462dc825096930c9419081b302192cc65a4834916614bfe29492feae9f3064ba6c34916b9559eab38b6cae9723e41a488d8ac8701e4b215749820641549149747857608c2ba2cac909995d0e0bf818102855d0615f8610ae7f102c1cc57178a5248642e881ef2e2d5cf619888a4ae77005cb9cc46502ae5cd4b9bd62909995cd6264973382ae005ab98c0852e5313dcb1bc153099109eeb7c838304f61aacb1b81fd00be14a403c807d2b9a5cc41e89728ae63056422e84c925ee1412b94d729243158deb7c96372e5f083ca75572d82aa005ab1bd72d2c6e5be2b96c27b2df2151431a828f2e570974a7557298c4e42b2b81c15106ca072c07f81b884f71aac13d4bdf868a0d2c5ef427b84f61674a88970321f25bdc1c1805f00f201f405094eb0c7600540f885eb2b7a596c0b4962508da5652b81c27b2e065442b8ec6732e233de432b48c5943e0d24500427b918a09ccb8e827b118a09ccb8856e596be574e1a48c1aa65b02d40c9909684f71aac2a088c504f648dc7bc92f706960d3c59e8b3309162ce269fd6e51b8a4cb4796427b918a09ecb7b88c504e60e0c02f807900fa150469f92091ef24bdca75801502d2411478ed5d31e395c9e59b972586862f325f0c4a317c12fce61e835917e55c8e1929721818e195ab8fc07b00f20dc28c8cf79064123168c888c52e3b0284171971b81060e62b8cc67528895c5e2e885f104d123168c888c52e2343e48aa863aae032b4424c8acaa15b14a42e890e70a8d23167ff88c4955b2b141a08aac9ef30bccb8648c58d56231269fc5030a0a44ec0ab904d25ed23164628ad587065bda469cad5160a125c57548c58c4e4644b8897010a8a150402f807900fa0e14b2d94eb0a0600540b49045065a5c5c0fb92f7118a34fc4698f79127642b4ac984a915a1234e4698b16ae2f0bcc0ff4aa7954e0d6455d571581f604eab89c07b00fa1842b88d701232209b4b87c08323515c063139218adcb5c04b7252ffa5fe1732b4dc4fd08ba5a6ab86c2f5002d5c2e2008448a3234644b81c20f29d65c0ab84c6110c755c1e1a48b8eadff0af41184c8fadfe244c2538c8eadff128424c8916ad3713f426681530a0a103c200863aa6ab009c9aa5547aa8e2ea28c8c6ab2321596e22e84cd030248ca8c8d1912df218d4b1bc5472c1f14aca7553e7ac6e57228c8d6ff00b25a6c029828f27ce52248c8863aa7cf5bfc14796f90a824f9c12b94eaa7cf0a3c1cd93e704e145d60919174a7cf07ec97b4d2989ae34a2683d60f27ce596c6835191a32209c2b82c15709995c0e02c8384adff5a6c29492190b9a097cb7f5701847e08cc6e856ffa9d648dab4dd69b2dfe18bc14756ff857209c43139488ad3714a4313854695f75a6c57d56fd9bea3e2411c8f68adf7053c06e81cb03095b5e33a84632dad5aeeb5d8341069227f2b5dd6bb13fd5be635596f6abeb06340c581cb02d1333e50983491465326e66795f519355bdeabd96f586924f72b79c0ff0275415633a9054ade30d245b656ef80b20fb2b76c103063d5bae32a8320aaf755ec60c8c3d092e319aabdd57b093a12646074ccf999e349424b8d62abeb127424c8cb6aab7074c28e53e5abea556a4a4c2d5141124ee49d894909b624f29e2d3e527895ba64a696e789a6251ab72cf5b265a379aa5ed4bd06920d0459754bda97a2d1ab71c3492d355b860e986aca977316c26a8c66969352ec5a456df817e030432b56ddadb20622b6dcbdb0b265aeab6cc07d01020782b6ac1ab0a0952560e89494ad8306a41b856abad563d6c11e8de6ac6f06ac0c355e98cd258da992c32b06414bfe29485d108125b042a3820f25fe17ac2f882310d4e4c941e8862f0522014c00b808502ae11942649183036a06ac0c380dd2bd14c9631792dea5ff14a4b608547041e174497f84092daa5af435696d90a5219942fe8657002e02fc99280c9031613240d591eeadb34bfc29485d12d82151c10796d50d5a5af4204860f00fe005c0ab84c90a0a199cb6bc2f50cad5b5620483d126324b7c15982eb0156005c92996d3817a0622b60c545051e18acb6056d183d61c42b66c35928254bfe29485d108124f0c35596c1041e4bfc1e896d10bfa5b32b68c40907a25af400b8157099213a41cf56cda40a005cb6681572d9f014c0c456cd810a054c27696cb802e5b2623284c8ad8f12745bf466d865a19b2b62c67921821974b61c65b1a7957b633c90c12bd952360e9948d0a394bfe02c92df079a0acc175807903aa4bfab60c293051e014cb5fc2b305d55af62328016ad770d0c50b56b9869228c2b55c23b048a37429e1c52904c21734b55815927860cec15f869d036e462ab55d6ab0a525ade13096b58b9a1744b59c40907a15ac61a48c2896d3) (q (ReplayFast.packedGroup 6 0xefc973584fb096613612e9254b097005c0af9320b09314a413082f9107645e419e840902be0f42c23c2612706611614980a100b95f862c397e0a2c710248b150dfa1be1e92c21d1110ad9088e0f38235044556665048b9f040a2a42a3ad59928ea2c0ac20c3e701460ff4225583f86922432c1ec6b70059355e02b82949977344465d8d56995f1274c1e4c91995e32ec648583d894633fa498cd01094e24c2c1dc499094225424e8c9d101aa269ac1cc49909422552b74c4a1127d24ee49d96e912b1418e04d9062b06f19cc1945835ad3a0e4c2da58338a5a1732944c5250bae15e49445519849a5462c18c05305295e9616197a4b05f12fc1eb582d86420c940d9972325ee0432c15c4cd271a131ac14c25d0679609e20c8624b04b240c1a488e2b0475b5c00b4ca1881e3282b3cd6790a7d60861e693c6aef706c4bbd581f8cd617e42b64f5f9ef25602799c46107a1375e7998dd71b953cce7998239046a3d0a799cf33047e3d7a4f4c9e905aa2ba2561cac7157e504c56154e588ba0bc40af94e4a68f13549a35075816a064c83a55bd88b6484aa9cc6591f914b2622c92c8a8cf54e419e4a778a5a56f2537d46714de29dac0ec0bd01821322bd7c5dd0cbe4092b75c5eb23c5519e0bb8a769dc70a9c1124ecf8c9a5baa71ec047008a3b8a6b4c0890061359e15c82708d0f13547df875f28ce1a1a53bce3d02da38da537c1731d9d29ae5358d6714de29f42b88a769acb5ebc3124a6b9aca35a4536857914d535a62b9858514e935962c0858d0b2635926b3d81d1ad215f46b3581d8aee16246b746ff8b1e35a2010c02105021bfc0465803803a600ac0dc2450069606600e802eb02f0afc306533d82464cf26cfc1230232367ac0ac2392f39604e118830f20ad604600c804cb01f02e4079580d8172052ac05d2b904d105960d7833502c960260fa85590461601e27080b3300b12c40b15803847e00b2c00c6f90391497e1d59170a23f00640175063853e418c92f49c18326447c078489993ae22640e189c0afff238c46f84d711dd45be04c916eaffb431414381feaff7149c2cf8546aff3029c15782eaafef57240d38186aecf030cbb357f5814a0782685cd531a1612646b357f3880a0e7a4eec2431b1d27262ee94130afa0b543d7489f913e31a448781bf1391227e44f89dd037a256244fc1c30382227abf8c2b322163f722f4c3fb0bd15fbe1e684ccafdb3f0c28e51518cb64542bf5d6df01d15fa61168210afcf199c34057e58ca22be6b9b84c895d7101c1e848c195f2231c24c88c091a32bac582849b11a12be625384a115c12b7e56f8af88ed713840a586eb0ed55f8e2ec946925a15f8620c92d98c3a4b6429b57df8a5a15b2beec78b0fad42a6a0990a9279d5f6e2ec86590a4a43043e3878b0a99419604d83f320c95e9629187810f325e9429c546ba8d616ea91fc3e7247d5f662598ed6afaf1df43a9853f05fa11aa891c09b22451b4601186d0afab15748d457d3803602dc0b6809102965de401757d1834211ccbab57cf8152449e0db9126af9b0ad404257cb87564742be4c0b70322052abe3c50d032e4512be2c0c327a15f0e0cc80f2af83171c9f057bf8a5217322f6c5ed0b995ef60498030af7709cc02657b98a5a20eaa81c1592a055ede1df85caaf6b171c1e957b389aa5582bd8c201279d5ebe9428678af5b044c0888dbcaf57194c3258324af530bc490057a78efa1e5492597a5ad060804126828ea8af14843e987d50fae1df43bf86b528ad5e8e41d826129e558362c9960caf4318bc14a579f8ad25bfa924c65f24914d5e00f9356a4bf0a7c92f535f82225e7a7fcc1b71ff1263e1a4898e811b02349af51e78116479a987c0bb261d1b6e08a86da8fa30aac3e85099804a42628f0c19523c15e7e0c99756af3b1c1c35e802d000e0882bcdc045255d5e6621d85eb07a55e5e3be853eaf2b096419d54818792131a650c2b32535325665084e9290232542518d02af275da4173579182125e3eb9f8480af1b0424192578b8616195abc4d641029e0332bc3c1032426195491457858bee18eabc1c05507d957d6ae6801701ba055423195f4af03027402f577f86b22c6abbec6530c960c8abbcc6eb0d71159e2b38656ae2f115c23556f9836e0dc28efc4c7099a477c0d8808495ab117422f816884f75be456a827b29d652ce295820f0a8d09ee56a827b0c6a52cab6ed48904e150a603d9428ad8706940b45593831a352e0c480bd01d134a6ac98d291a955a6e1a48b7caa3714aca8d560f802e055499055f581fa0332a29c2f120a944ce06e91328cc7198cb614e9d85260a5416f827095ab2b54b7c95110a4e167413d975f21ce07c4ade94530d565a6c0fe96151d3a3c7407195f486230c4432b4ad58d562b52541c34115054116274924495ab2b54b0a90452dee583c91980e32eee3c72aead5d516094116bbe827b2dee4114b0796dca08b062482296d907315b76b6e97170a8e5d7c0b4807f010241f4bbc5717a9d600540b4808123515b7629497170a8e189c90c96dd2a355df656a81fd2efa0e1274ec45b1d395d6e0719232ad37117490484cd1d3a06c4b4d97650a0956f62f585cca8a756f42049452ae2f5c5cbaa83d103de5d6ab6ed75507a2020c0408269002a05a482296dcaefb5114ae6975502b20cf2a22c26729d5) (ReplayFast.packedGroup 6 0x4a92716c095006138ae04d861b084d38967048de5861a385a6f1c407305d37861838e169bbf0ebc01e4ddb808e4d4a6e0c2250f9a421c001983c9b533fbc70b4da397f6386a6c2c3bd1c39360e0d58e1e9afb025c0cb8332863b0c7470990a10e161cb42f285b70b72386c683c4c320310c7620581b7056e49cc19a80a5262e38340c98e0923b60c7425d980a97e701942a5823b21421c2c3968d070b6e16e470d8bf32031341e2a5823b053645ec1fa83fb1c3a387c6be81eb1c260adc8f497cf1c1a35ec68382249afb185c2a5823b0536404411090b50e360d2c16e4d07a10e1adc647c12330350cce30b854b04760a6c1998047008a00447098e0b2022088419a82b704e61c2c136872d0b6e1792199c29b004e1ee436a90ab03ca07ac3b782731c26179492e90290b6e0ccc80f4bfd8a962fbcc384bf38476063c0398bf3082231c49408e0d0322065c5fe4c71880a185c2a5823b053649cc70990a10e161cb42f285b717f70f94a824bf380e638745fd8bff17e638625ffc1a303362ff670f84c31c152fee20286171fb60f5c1ec85b7084645ec3b7874c97e738742a5807305362fcc7058199033a382470f847b097e5fccb8e82250a5a1c2cbf2874f07b2448a5f9c4c31c3e06847048bf18612385a5f7c003002246fa5efc04907e2445a095c065033e382423d9767021e04ac01a8d7a9633382458bd28320f52c1670c83191c112c0e34185049603142c2134aa7a32e385a537ca6f00711e8615583f5072e0e64238847b0a92387c34281a30bce4a943b687a094df04bc70b45558c2a185c70e8e15056244b20a4d31321da05222a8c5550aa11d461d693868977014c0c643279a0e323cb0b84a9094624b20b3c569081a0e7c25d8167036e06a435383270882147225dc56922a90c9e0b381af036e06cc0d480790ad20af4206861306360c1c1b78611064e12ec328846108c617447ed8437002e07b4206875114de2a8e1d7814094df00e4074933b1d06365474b8e9927fa00746be4751819e04f401c933b0ea2061c460c891112a126444e4751a63229ba25dc16706260c6cc3e8656864f116c24041cb953e0d141a58b1882cf15a415e840d0c2661fc7ff97f30d4e1a8c30885c31b06189c355862f0c5a042c2b4840d057a18442e185b72fe611c47ff85d51b464174147867529f60c0c32b92f725ea5c6422984751e660f64bcf81e502ce06941d0818f081a0ebc98c81cb03ba043c0998ddf064d072e0d2818f02d6072c4608ddf097636146d48de51bb609046e044bb8236389c7514167837205140b383bf26320a3c0c680cf09763c6c72a89ef160e2c14581858d1f8112ee14784bb162e2a9c3a88aa306b22ad23a8c49908d62c04343875089772f7c5f784bb17e2126462f835917f52fc65ff8c7089772fc423587510ebe12ecac84bf189324d9c5fe835918c12fbe5f98bef26ce30dc1ac8bf097df30d41ac8bee9b5f11d423c90569b5336a46d78e5905023ce26d4ce511bb602246d44daf81364d446d4cea3023600d435b86b90dba1b0c07980050172013c71a4da38ad25fcc91481f72f3d366e6dc811b1d512c5e58b8b0709322bb26c8c11b0242048c7364d838b5641742a34711812242c2193c10f0742063cb799319034a0c9c38898731cb6384c72c850b003635f61f991008e2336446f08da31b0636bc6f181730a1649a41a089bc864f1c4419380f70dbe1b9c853874f04a2019c03a82a3084637e2193cd891afa366c1938da88e2338ac9538711012a0224717471180464b047188e251c5e1c447164e2b8dbe1b9c80490a70e9e1af4128806700ea0a8cc0c84231e99377e7158d851bbd38ae8f58e431c8a38cc9538e279c4e09f413a8e2a9c4f389c13c8eb09c670a8c36f9009214e1af412a9819223e0cc47194e43a3d63a8c07b90090d7a606488f8e429d47008cab18ebd1d463b047618ebb053a01141f991069bbf37846ef8da31bb636bc6f1809b053a0fccbcd55638126025476248d1aac62ad2460c8c111a14d469a88d82b10711fc32b58819ef248a2b36c10b20a14e9e22c966c953f0d241a78343153d23c69d388f106922352c3fc569057a103435186110ba261f60fc979eb0f70cc412a471187e61c42c3cc11701ed61de2068569073d61d65158a0b8692282a4bbca2b069a25dac39c089258161c6154823d222d440604a83a5084e4404017586f86922d52c36d0c9084561ae95f92bb05255f7e1969228adfb17acbef4dc59b8a3d247b482351be93716b7e823d046e3712b7ecf2d04863742795c1cf0a393a56b5596fc9d1b08dc11e8dcc911325d44444e879b6a375e77a823d1b6536d612182371b69373e100938292eb25d40e181bf12e525d651481bd12e9370e45383411149222645788a7038222226c7ce951b1e366411c8e8c9b1f3a1c11d8d8e9b7f375c6e78f2b1b7e375c6e78f2b1b8561a61188328b0cf27fc9e68a2a9b9f375c1208243046e373a6dfc23b1b7d6196609834916ad260e1a5834d1305618e2e383ecb0c3116ca3c5247a48e3fc2b36c3c12cda12d2743c23d048a3a1a795c23d048a090c795585db0ba3616c308d7f04ea3612c30c27904fa370ac2fc16f038d61766c18dc10502376ac2dc5d92c1961667ff91bb07d9615e14991190529615602b94410525614e14382b1067a06bc042585187da))) (q (ReplayFast.packedGroup 6 0x383c70a828d04ea278a38ece0d035238640d58e1f034a382c03f88a504625e7c2a48e2321160fec15586e50e3a1dbc04987d0914b38340d48e19034a382c0dc808100fe07dc0fa8e13067e0cc4452949512e20d3450b51099af606e403f909b08e6387c0d881ab227a382c7068e2101224c6c870801d1c1d0b760878e091b5238340dc818f027a0c1c70c8e312f3e40447118e2126720aac70a80970c2e0ddc16e8a310e3618ec3708fcd08e203da0dcd1091af6426c0dc510980f2377a736c0791fc91f2e87f8e148373063c03f8d7b037238848cc905d04624afc70791091c2608fc7368e23008e0a9470a8e091c2e0c1c87f87cb1c3a38348df8095034a49bc84c519983721574710517b85564faa0dccd7b031e01e403f913d0486091470f8e0f1c2e385482e830d060e382470c81b91c1a06948198e0b24de0bac142908b14ee384c36f86e506621bac3959315029a441470d84b12ce2388a89ec1b5036e06ac70481b91c1922be7e98d7a82cf35ec0c781ed1c1e007488481671c3206a40d981af036e3834704926f1c3e0244239802d20f203ca0b3cd7b03da44240fa8e1303ee0d540b38e0d034a382c19f973c82cf07d470983551af607b48848e0f003a024401686bf0d6244f470a816718e2387c71081b5037238220b3c50d115e15a40b386a52fe144267078243047e38846388e14a13f426c6bd810f2185426e9418123034e38323e8c7d11c2941a61758e148f9706e47108d7b01223864040807f0f96383c11f8e1518e2388c155855d04624afc1cf8e1308e236bc0238e1f07f6426a638c0790ab2466495f82928f9706e471081ed221106e66bd81b91c461f2c121917b1c1d1f2e6bd8091031e1f2c707801d21c200b470586b703621b7470f847330f11f2e0dc917b1c450c3e8368e0a837335ec0488e19031e31c40dc8e0b0362387c342830f20d23852187cd7b012206e470581b118e21f2c1218e0f1c2e07b495d830f0606158c3f8c6570196005a3e5ce191c3e1a141fd8091031e01e403f909f0ede1f4417585490d464aec3f887cb1c1d41a60488377048a41a41af517b80fe15a482e41b9837603bc0a281b9008a31c404085d51af645ec0fc81ed03ea36bc707839f048615ac3e5905707f250dc70d517b98e235ec38e83f522f63872994c61705b945ee040850107563fae00b8f790ac65c641cb471d817201140c7871c98e3020403c8d7b00ce0a94155829f1c26386470a92ef036606bc7068e091c16045c6388e0f003a090c8704c7186ca4a525f9c08524e60a5c15d82b11c26384470a804703d63fac110809326521c2c5f9872d074e45ec70e85b918e2386aa77c2a9047a0fbc20583ff080a179c70f8e1d1c360e9c04a8bdf09b2109aa1bc5cd305d4ff6206839ea7d7378470c5353853a0aac70a8e23015e100c8885339814e377a989c0ab226d4ace1da8e20a31f3f4c70e5177a2ee03da8a7c3a107313fae2a5914f1c4532561f2844a8f43388c30c83f50136152414b808308e20e4c3d08e09004a067c79e8e11056a158c70992b30ede17942f385b90d0a386c70f8c9524e13cf60cf8025198e428c85790b50026089a663c00f00224ce264ac24d0bc6388c2388549008e0a5c03d847b09d2130c7048e0b004a06646638e15192a5c2cb148e1d0b6e186404d8f3c992b15242618e0b198e38540cc926f246612c4023829700f60f6464a8e1d1fd61a9c193810f26e603cc70686df0dd6052c0b5918e998f0a5c1578e1103d6331a64ac199004a186404d8c9526b61294bcd4cc7844e1b8c9894c958c3250da2f1ce2300f60fd41fd83f91c3a387c70d98330726406491184e909ea3fac3538c9b0bc632546638d5f092e3472960c19325814d460629720a58338240ca83191c3149860538d7b003a02bc70e808700ea0fc41f983f51c36387c711847b2b5a5fcc1d085691cda384410f91e98e0200c28dfc3f107e6386c70f8daf2fe5465e23d8e1e9fbf0fcc7ef4c8f8742021c70e928101520ec47068d7b191e38828b4c1b70d3a171c8b45035866a4c5c0db840b24e6021c81a8e15014e4a546bd8e0f022e465c8d88e10a32f4afc33983130ac6195a88dc0a71c2a0ed48768e210476441e6f08e10a1db029470680a91c3a029c70a8037076a388430d81190a2222dc35588aea06b0cd498b840b036e49cc8768e1b1ffa130ca77847902d2172481a50edae7e0cd498b840b036e49cc012833502321abc0b593eb216314b4b8e50aba4460e12814c7490e8a1b84bac5011876a15747f7d26107313d3605380849d870cbc760c16b02c13af60ca829d0e6d3a6602382a321453a0e7418e991d5304b470b4ea385360a8470a911b1c253a0e0818e831f9a3872741c12f02060fc41fa8e1b1c465fcc74186730ad2464274cc10307de35ec0a1830d1c223a64751823d1c3a38841fa8e230aae0e7a74ccd7b0206043c03483ef02860c2470c8ea31c3a0e9401a839f0d6e152474c4ea38206497a74cd0871dc53a0e1f783f307ea387c7118397006e460a736c2351cb3385c1868e109cab600c728ce0f1c8b07b400b4e43836a0432719c29705320a6c14f8e131c2260247114e3183da383c6ef89ef83ea080403e80a50152029c70a828d075e07d470982751c3a38342888397073236bc2ae851d1c4209044f74609856206a43044e2f8d0a) (q (ReplayFast.packedGroup 6 0x7e40fa97d51c46384c1528047043a01f4202838f1c36174c2dc86b3007a35ea359c50b07ea008c1d28cb30d4a474c6608cc91956109c26f86b2914b0e7cbf993fd0736102c70d8e230092426c70883ad03ea384c15281ed1c1e387c10e8e21075e35ec121801d114a06840d18b04a13701242058e1f074208740f2802705520eb47108615211635ec6d48e0d032e3f7a845c54b055208f4110870b0e9e1cb4a7750818baa079400a81670a9214bc17995950ce608b423b856d1c2204348eb82a9044e043c6bd90870d6e420470e821d21fa383c2a283ad070e3ff41f65081876245c2834c3f5225a3872760c117032602cc002926f1d82439281ac19f0d76009410e8e991c261adc0078737054e38442b492be9cdb067c012821d022e38c473686b70d761b74c3c80f108e2003c6d198771c4539b610e91ec9c63067c012821d0006001400e80f11c1e1b8495d85691c46368e1fa82ab2145360e70c81a3032a387c70680ab1c32067c704819b1c16030c0ca8e0d02ce04b4182810d03c20cdc2748168942f08e4bde431185ea031c18849c1881a059c1598f4c8d5f11cc08c80270092065c1f98511043a059c14d86af0dae4abc84b816b0ee2601c70548af88e212c427047cb8566420238bc09109ef048c01744298b72368a0dcc2a52ea106be2058da91c1a5cfc1cb847108f638240d78e110ad215747118e21061e463c1fa81b8861f059c14b829f061d06e60c98025043a144430a83a32052109a0d7c40b072e11d4b9f81af1c42154cb8e41af835e3f4c70e840b1b5238340b3817103720a5c14d830f9e9a38520dcd73f0a92102c1cb847108f638240c9818f1c3208746ed979b1c2640d470541af9fa638746d48e0d08160e5c23d8e09032611c4b9f854900ea0fd471193871c4205c48bb418fa72e3b8a0b8c23b1fce38520b3c1711af6059c1d08079007905c60b3830f074a38720b3c30f1c3a059c1f98e1f036e38640da8e09035638340d8926f07e2386c1fa8e23043a144408c91d513821b9c50b874f0c2610a41ec95051fb617ac27b93fc82cf0c3c70e821d0e2e38340b38e19036606bc0db8e091c1649bc70f811902e243320b3c30f1c3a08740dc87cb0e2e38340b38e11004e063c15380770df222bc70481b51c3e143c7ef8613142e427c0e44a1780f201fc1bb9068915f059c7088027061e387410e87cb031e0a9c85190b5044e004c08c90988f970c3c70e821d02ce3844022806d1c1606b40d781b11c12386470f84731e791c5e1878e1d043a059c708818f1b52069c0d281a91af63824705926f1c320114153909b2131087604a8099142d06e62a481b91af60ebc040839883731c5c0b38e11054e087470c91c5254e06e238bc54902ce3844040909b2352388411e8e6d000646fa187c8af061e38843e58e19035206cc0d78e0d1c1249bc1db871720121ec423891708e2f0c3c71087cb1c3206dc70f91c5035e06a47068091076e360c705804502ce3844013818f0d7a43f4707871700ed360e1fd93871c451c5e0b38e1100fe0a8414d87168f970c3c710807f0f96426c7188e09034e383404881b51c3e059c708818f04720ddc8a0909b1c6238240d38e0d012206b47058045036a387c0b38e11054e009c0c786f50de61be485387372f3a422c2a48d831c4538c684d81671c22063c71890dd01ee382c0d884731c3d38c60b38e11061e388403f86e520e238c411c87ca9c63059c708830f1c42063c03f934b272a44740498e0f0e2f384c70a828521dd0c3e0b38e11047a38c40488e0d034e06940d48e091c16386484d830f237a1b94804800720e21af438b85491dc54aa6318844ea54f41e401a4e31a13638c28e2c1a90366383408b8e089c63471470d80491c6239b60b38e11047a39b470f83a9006a1adc35d86dd255238640d981af1c12382c239926f2f8547161d5936aa37f426c0b38e11004e063c84780451c1606b458c5199847a0aa45fe513da57209c2884c52d0b8e15b2718c1671c2208f4040807900d2422c7118e6d1c3e0fdc70d8e3107423ffc1f296092f32112a718d08b1c4601a471886b7213600d2736c1671c22063c0da81b7035638247368e18a11701a403a81671c22063c1fd8e1f036a2c62718d08700ea059c7088e310a920892718c6dd0e1e01a40b38e11031e38c470c8d831c3e06d40d58e091cdb4ebc7064e31835206cc0d781b71c1a38249378e1f0f620fdc23897f31c35360e034807502ce38440c7808109a20fdc70d97f3163206b470592ad26f216dc70981eb30f522961d388a498e3025c0498a179c1a36a46bd4971853e4ca238ec09330051c5e016809506bf140470e430f834e0694704908b1c1506e60d481b3035e38341878e0882cf379438e8e6d1c42059c711807f1c6208c499c86730ac6385430b8e171c460a7c6d48e0d0372063c04083070606386432b83770f7a1c5c392835f0d0a387c23a83af072d1f462ae82308e3b38240dc818f00fe35ec84d871d0122442495390090d7a00d401683a9003a388498d8e0e82cf059cbcf42dd9b5207de08c8e0c82cf01e40b382dd0071059e6bd81671c1a07dc6c141679af638240dd81170276059a0fbc1ed1c1e00740fa8e13008e07dc0dc818f00f238340d281a91c160cfc70c833105461f4463891c51c4238741d38095114b0fcc36847d19c26) (ReplayFast.packedGroup 6 0x32423e456b818a0e842b590090d7a0ebc6bd86e31c220cfc70a9283154f31c4c0d8a6fafaa388219fc01502ce03e4157833e8dc70ebc6bd856b20121af4372907107420f1c50b86e31c2a01a407c46e387420f1c371823d11491b8e3718030942f08e450b86e3800e087a2b5c3a1018a38240b38a6f1c321b8c03280730342064c0cc80f91c3e38347058e151b5203240658d7b0ad6384411c8b03073e2a9c8e38e1d2502388c1d88bf31c412c0e0628e09016611c494180f4954f03e470a83c702ce0e7c2a491c7044a388c38586190e9e1cb421385e70a122c0a2b5c2bb0ad51b8e0628e0901661b8a537c0c51c1202cc0cf86e381e20b7616e92831af5170e11e8bef0f9903e60628e09004a0f1c05985c305660abc15882ad1c46384470c8e13033e011c07c90a3043a387437183b11c42152c985907107661b946bd928323a91b8e1cb839908e2152498486e32615170e0628e09078e02cc0b38085225a3d3404380ab1c3a35ec7068117032603c484c9009008a000c35e8e0b005e032406583a1074e401c710456b82ce02140628e09002a06840c981991c3e383470591d9019211f4118433fa0d2388c2b4823081f31b8485a80f922b64c2a109c40b080a387c2598e1a818b0f1c05980c3018a031c70580450426426c19f8e2305660afc15c82bd1c2a38647098e1118e20cc4013856b1802387c2e18e1b262a0fdc841456b867e388c06380c5238d0cfe10980c7018a29bc70a82ad055e384c7088d850e060cfc2a490a1154e35ec11e90051c410cfe1098a6f1c2a0abc70880272136030c7058045078e36142b586cf043a38741588e19055a384c19880c5067e1754041839f073240748f883b11c3e3884342854b180936160618e0b042629bc70a82b11c320ab47098331055e38440f5909b01060f1c05990a70dd609540a685b70b7212c41eb8e1a94df3964109807b14de08e411d909f1af529be638909b0426020c0618e0b008a0f1c5378e1f07f636146bd90dd0a92152c9598398a1bb36a4706802718e21b54358807b1bb6384c15b8e190f7a185c84fd2b30079361684d80c31c1601141e382130106031c0628c8f0742401c1d48e20991f445c8cc85490e7529be53783f52f963872537c02718e2426c10980c31c16011406380c5078e1b543588a6f1c32323c6bd8da91c1a1ef430b86191b0a3882647d09b0186382c02283c70426020c23d839f072e15241d0911694df020c03d8a6f191e35ea84dc213010601ec0618e0b018e0314039819d0322066c70f8e0d1c32460c6d4929d0576388c6bd8e151c2208e4647c16717e611ec7109005073d1cee8d48e208427084c2e2cbf11c31084e109840d0426031c06291c70b891c4e0b3823b047a38547a68d7a8b8b084c60082130e26030c7058de51c2203140638c8f0e7642341aa80b3002a387c84d8e1b262a0cc470985670b8a195c23f93fca137382c84d84c907ad426e01385b70b8e5b447094c8f9802387c1fb8e1b0b874ff42e19882980311ec9fe473b84261c4c0618e0b033637947088027008a031c06283c702ce1af403b83ef010a300470f873b07e2386c23d91c72fe51cee06280c704261af40618e0b033601141e38de51c22009c389807702ce0fbc0428c011c3e3874894873a8d331a6432b4c0187e63874057873ba38e45546478e148e27059c043821d010a100c70e421382ce084c378c087043a02142f4c3ff1c39084e71180c31c16066c6f28e11004e01141e382130ad601dc3b685e908e2030c705819b02ce11ec70f868509ce4a9425884b31c3a386c8dd94a51fb517a60618e0b008a0f1c0cd8de51c22009c2b586d50ede41c48d58e1f0bd2152c71083ad073517a634283551bca384406280c3078e00542f485b70ace4c2c709456b818a030c1fd83f91c3e386c80e97f2842719cc2a48e230186382c0cd83551bca38440138045018e03141e380b3002a195c29685270ace384c19f81eb066215ac127825504e616e470d86f100ee376c846814d042612c47078ffb040a387c34f868518011bc606280c302ce0fbc1fd83f507a6387c70e94a5203a45c22b5c045078e02cc38990a7211a1b3c0a683f90962406470d4567867209c223ec5630ad6195a1e3c3c727d60bd423e83c705560a8c7118e130ad21714b8c93fc88fb0f1c23e917b1c4511f620683c7052e005423e82711c260a8c9f5447d852e0f1c00a95cd08fa08c42b0856688fb0f1c14b8015019615a43088367264655e21e3c067052e02cc00a81671c220aa4153829b0542388c70c8e151c26426c94e80851e9a38346bd909f065e573419a8e0b078e09ac9d091151c1e49943058e1f238e031c2328e0907ae045c70d90fd2ef24c521e3ce110542384c1538e19213e0cd4ae6909b0552388c00a81670b8a0f1c70f86f108c6511c23e80cc8de31a748b484650a0d0f1e70882a11c260aa471185c71c3616dc1538e19213e0cd4705832f053638540b3829721363d346bd929d1c1a3a8c70e807500e202cc28784b3262a1bb437886bb0e761dc41e384e1001211c4ad683a10e2d427e7088167052e0a9c70c82a11c260aa4711801504e2171490682f52e3217e49fe509b9c220aa42068e229d470aa4711816708063a8a2e1c4090b864ab2659cbf1250532ae0d18b0586123862452c3ad1c41174e4528daf1c3e))))) (q (q (q (ReplayFast.packedGroup 6 0xedc64a431da16a4c2a187c7cb1c1905c62a4835f006638840b882ad2359088e1d28b0082e308740198e210446388c0b88e110a920c3c7ff8e1b00920aa40378d7b1c2616e41cd973f1c3e173c359430f80662292111c62b2d7d05c62a48167055e0214c359764806701bc6bd80330a9205c47088c01055e01bc6bd8aa70bd105c601981670a9604bc7114065844600748f4403380de35ec0628033047a090c187403382e2388c0378d7b02ce0ef4708831d2232021470980330562428470c8707210e1ca43b686b700ca01bc1d48d7a877b0ef4062856b845a005a1dec06f1af6059c1de8e11055e44b45538e1c8aab415c11843bd82e2388c0378167063a44640428e1300660ac48508e190e0e421c394876d0d6e453c0378d7b00cb00d4087806525050c76154806f1af6059c041856b225a102c2028e1d1c3e386c30a83a717be422c0ce81a303d6382c70c8e13066a4a540f38e0e82e3059c097c2b3229901be0b88e23063a01bc1de8e0f025e38444f796fe825f04bc71081711c46270470a83bd1c1e09042aa8749216a0a6c9ac43bd80de04bc71081711c46270470a831d0152387430d807b18e210346d48e0d20ba3844013829b047615543a686b10f7a0ef470c8e090326446c7ff839d007e386c238810f07e240a22aac06f025e38840b88e231382385418e80a91c3a186c2068da91c1a0e649fe83a121da1f14199d1971c1101be0978e2102e2388c4e08e15018a15242b48e11053608ec2e281711c46270470a812f1c4215a4708823b063a02a470e861b1b5238341de8e090a2201ba18ec1711c4610340b380851b5238340b88e23057e386415c8e13138238540978e21057a384411d8fd31c3a186c3de871b216a44720b8c12f1c4203140b8854b1c2239440978e2102e2152c70885491bbe01ec4f78230835f09d416d417182e201f40d78171025e38841ff8e1d0c2a36a4706840b1c3e143c18e851d1ab50c760b883ff1c3a36a4706840b1c3e143c355818d18c20d344eb41af872200f20b8c12f1c4203140d781711c2a08ec120830f9ca238420b8c1af025e38841878da91c1a059c05391191e9a444470982b11c22011c0f58e19004e05c40ca83b31c3a089c10e90b51b4506be0b381af1c220c7470a80a722210c760d78e111b5238346f08e19032a0ddc7e98e1d07ea04bc71086170586175470e863b0fde1fb483141af825e38841878da91c1a06bc70f831d1c320ccc70a86170d5e1ef2199c1af1c3e0c7470c86851b5238340cb83fb061e059c05391191c2642846ed87070e1608743b6872d1c3a179c1d98613089e14248e68fcc863b0fec0978e211b5238340b38d7d1c2a0ac47a641af825e38841878da91c1a059c0d78073032a064470c8e0b0aaa0c720d7c12f1c420c3c6d48e0d2672385463886170d5e1ef41de8e191c120ccc1fa8e1d076606ba357c0c50b8b1c6c85a822103ca005a1decda91c1a1ef42e2406f80de36a470681930536009c0978e210c3631c41d18fdf1c3e0ebc0d7406f9b5238340c9829b004e31c40978e21009201bc0088e1b080a0e8c08c8e2b0e9240a485a847122b20882097c12f1c460ed49c3412fa3ae38547198da91c1a04bc7048193076a404470883bd0092386c7fe8fff08e2152466343bd876a04bc70483bd035e387a1dec3bd1c3a08741fa812f1c1200948eb8e151c6636a470681930dae1dc48088e11076a1864287935b07b21abc70d8ffd115e3f6a357d1d71c2a0ef470e812f1c1236a43578e0c825f0eec70b812f007d2c6670a861b18e210342028e231c3608c40f681f51c1e384c120927e954f03dc70f83f3043a4aec707801d154e103471185d31c420e9c1218615160300c4360874f1601174e2e987d0954f2c0c0b3808481ef059c2058b19074a102c70a839f08e211ec6d78e0925062a9c35b86dd04620aec07b819f1c3130060b38b1996064442393cb192582385463880c502ce378470c83770e4e385c1868e091caa3b0495e4727963231c4062832f23ca1c9c35d8e549633045c7124b03815638340578a179c3a1f2e70b8705861a0c1c7048e6d1c311bc614d86bb216a285a372cc711c56109c71086190ea2388a371ce09033e2c620c7c3ff235103c671084030aae46a2019cd7b18e238541578e11047a0acc711854b055a384c85087070eda1ca41588e19012238340198ea900cb03140b3810d08e211ec70f8685220a139c382832f09620f1a019ce09250631c470a82af1c220ac470c823d0566388c2a582ad1c26428484386b70e0e402410e8e1d00ca063c0788471000a00cc1d091708ad7059c37843c782d2382a19fc0af0f950b762618fce83ef1d4471040f985ba3822062c0c51c120f1c05980f907de102c20283ff1c3e386c70e81a10092087423990ae81f315ac0fb8e1d01f253346bd40f981f23854638856b073215241cb80c5078e4a0c58190090d7a6054708855d1c420ea4c0d40f983ee38742b58399072e059c07c80af225a1f2c88c85e283ef15ac1cc8549072e031470483c7043a1b8c70f81af1af630045819283074a38543729009067e41c435e8e11005e001c11341af9b5207dc0d74c018ad60e5c06283c716061b94804928320e20e9435e8aa7142e3842371c21d0ad60e642a4839708c611c40628e09078e02cc0d083f3215e01146638e0b1c22) (q (ReplayFast.packedGroup 6 0x3a0c019808700fa01bc6bd83a50256388c0788e15015638340a187050612384470c839f054e06542a485570b8638820a3c48d093230ba095c12b01e23852095c0c5006601f41cf9081002d03c60378411018a059c086803305863aa40584033828e00cc20581af1c3d00ce0378d7b044a4a0c0378d7b006603c47088239028e0894704819f1c32059c9398e130256084c35b908722b24282112c12b006603c4708829b00de35ec11c80c502ce043408782130d6e421c8ac8224842704ac0378d7b006603c4708823918e200d41d08396825704ac70e806f1af600cc0788e11047231c40b382131c3249cc709824f0a92428484386b71966459a127c2131c32051c13a806f1af600cc0788e110472059c1278e090342387c8c18e2317e61cea127c12b1c3a09d40788e11006601bc6bd847b1c3e0e9428586f10e921b92109c147033e068c1994147849e384c0958e1d04ea00cc0788e11053601bc6bd823918e2008c0b381472146012470d840524e6021470c82b91c46084c2a487a117de0e847fe42138092386c20280f11c2246a4408854b1c41051e1278e13025638740198167028e084c1cc9273010a0e5c70c82b90f41084e0a390b5080a386c0248213073615241ab421380de35ec011803318e209d40788e110536101470d80490d9e1bac11c824f1c26059c23882551c320b04341920d065e0cd410f8e0b0026084c0a642c188e200cc0788e11053631c40378d7b004609d42028e1b00921b5c3b8812b1c3a102c9528e1e84ab00cc0788e11053631c40378d7b004609d42028e1b00921b5c3b8840b1c3e04ac70e840d1c5e388a127c275006603c4708806f1af608e46389072828f01bc6bd803301e238441d086f0825709d401980f11c220a6c0378d7b047231c40b383ff028e021415c8e13025649ec6ed412b828e0ffc0b38085057e386415c8e1300de35ec01980f11c2208e417381a3033606541d08e1f1c16383488e87010255051e93d824f1c36388c1ff816705820c7417392731c2616e40788e1103d609d4019829b00de35ec11c80c521421c0c38590a70e721cb412a85e5065e184c22583d9078a12c40a383c6863b093c70d804906ae0c747108549031d0d5e13a803301e2384414d806f1af608e463887cc863b0b041278e1b0092388c1ff8275006603c4708829b00de35ec11c8c7102ce152c5f987cd05cf38641ff8167033e068c0ca8e091c3e383423d8fed0a2e4d02160c24f1c36012471183ff04ea00cc0788e11053601bc6bd823918e2059c1d083b10de2323c710871b0f3e185c2a58bf312e2179c1ad8e18849f388c13a803301e2384414d806f1af608e4638824f1c320b04bf98fff07420ec471086e317fa11ec0d18e1e858303c40b3909d00660b0c711824f058238641ff82751c220a6c0378d7b047231c42a482e707420ec45f78c8f0ce62ffc884901885cf03c40b3909d00660b0c711824f058238641ff82751c220a6c63880c51ffa402c2388f3d1c1211dc15ad2b9002d093e1ff827500de35ec01980f11c2208e40b3927317e638841d8824f1ffd09d613a8e1d056a140213ac2751c3e00cc0788e11053631c40378d7b047205c43718e1907ea460c71142b582ce0ad471183f91c3642741f7803301e2384414d8c7100de35ec11c81710dc6386493985e307563ff215ac2751c3e00cc0788e11053631c40378d7b047205c437191831c3109d601980f11c220a6c638806f1af608e40b886e31c32059c1f983fb07ee38747118e1b057e42720b8c0c502ce3a0c086847708f6387c1f98e1d1ef2560428040f181e2020cbea817101e20af4711803304ea387430c82c300de35ec710863b048a0e9c521417181e20af47118033056a384c15d8e19052e31c40378d7b074205c418e8e0e84eb0eac1734171808e008c00e823f04ea07a401886b70d7e1c3c358926321a605c416c83570bb61cda173c0f1056a384c15e8e23006631c40378d7b05ce38841228617063a383c38c85b708510c760f680c5002d0b9e2ae91ba849f0d7c53b8bfa81e303c470e8167225506be1de8e1681e300cc161816701e238840428b1900de35ec71083a70066186c1228411058615a41c8863b148505c614c81ae81e315742e98167229900ce0378d7b1c2a00cc71080f11c3a05c470882af0aba2a9a0b8c0f11c3a38540b382e702e20fd4711821d856602120b8ce1502e2093c70982a101e2387410e806f1af6008c2738047063a428a273c2e7049e385c70a816724da360a173c24f1c2607ac150806f1af6385c0788e1d043a38540b8802301060fbc2058405081a387c70d8e2305ce0ef665581a11c110b9e2dc80470dae1b5439687150bca06e4309827305cd093e0378d7b077a08d41278e0e877b03c470e821d1c2a05c40b38e17077a446412783ef081610142068e0f1c3e386c71181e700924c7c154907109ce1ee21dece1701e2387410e8e1502e201bc6bd802302ce384c02382a1214242d483883bd010a0fbc20586d51c3e139e65593111c110ef67098047043a01bc6bd802305660ac47118e191b06368a127ce1500664e4471040f19c2a059c0198e2107fe444470891191c2607ac31b83b101e2388c0b882eb05ca0ac41398e1926161c0c38390a70eda06e41278e1b1c163ff42388fff1c46154cc1992711a0e12c42738e1e86bf) (ReplayFast.packedGroup 6 0x1c2e14290e68e0b5f1c859871689df13bc1ff851c8e0344c4ba083368de302f40b146e5817a06940b146e3813e0172368c5d10526102498c46cf9a52358a359c47b23b91abe2c485dd27364ec234dc261052518c620d861c8c571df438f92f30a7117c62f88f731ea608d470345f19d1a37641218f348bd317a42f88dd70c56143c997462b9e6208f46e445f19b6a090c11b8dd50a1e374a2f4c5e91df63d442878f4e8bd317a42f882351e06143c7b845f19b7a143c70245e9a6563db22f3c593259e0b5486845e38cd21a022edc5eb2f71174e2f8917e8b8b116c91180df1ef256822e1c303045a5c6400b454b83ae1472273c4e701a603544d244e7939e03445bd4429a6fa10a425084a719dd1396c1d89308973101c94c4429a6fa34cc9be849b19f10f1e26a8d3086c30d844ab8937090625121dec2f124d50e761ce8e710242369a1cec11b022a36521b0c3612abe24b21b0c49927c50d7e326865506450d6eb7f85cc86af0f0492b84b8866715c429092d8863b0f04b1392c8861f4cf46cd42e98d4609ea173c2f1031d0b0622c869a8553125447a4275a4062be212ad40716e5093e1a48b82844b099c00b42138b1a29620fbd833051e175496e41e784f61ab20c7d2112d2e5dec5644171836e14120b3c2610ba104ae1e685d081f3194c325832081ef0afc8cd40f187d20f52062c2b30c620ba2039c099234d01be303860f08121742019c3cb23c5001e03980c51c224fac01980af1c3a031470880f901e238240378d7b01ee383408b800700ea01c404382ab1c62388c01686b7206a4d22062c0f11c1201bc6bd80f71c1a045c01980870256383c00e8007054e38641508e1301f203148708e0b031a4a82095c007054e386414d8e150542384c1548e2300663a8c70e80f901e238240378d7b01ee383408b8087252a0a1419a82e51c1618ac71083a7006a41e483640f9800e00cc03e807b00de35ec07c8e1105360aa41508713046a38547118e131c42383c315828505c903e607b8e0d000e01bc6bd81671bc2386414e9353142e385207bc033015601ce70a8007053a386414d9106800f001c03980f11c1200cc043807d00f601bc6bd80f71c2203e41fa8e23025602ac706811720f61c4c0fb412b800e03dc708807301e23824019808700de35ec70a8239162d03e60788e09006601bc6bd8e1d250202bc70687a71c2903de019806f1af603e470780f71c3a4a040578e0d1c2a08fc39340f780de35ec1f983f51c3e388c2b480f681f300cc03d931b1c4204ac0f680f100de35ec11880f91c2a15a471183f50c2e3874940928302760ea445b8445115104ae0f6803300f601bc6bd823101f23854122931b1c4103e6019807b02ce41a42b48e22800f001c7088de101f1001e0038e0f03ce04ac8d780071c1e01bc6bd801d025603c40198087250600b2003c0f100de35ec941812b031e001c0b886b7210e00cc0788e09032638340d08e1f0332382c095807d018a476400b81e52006088423c915882e300cc0788e0903263834940808700de459c6bd400782e2385409580f11c1200cc043807d00de35ec01187372146423c9aa86b7216a001c238803504420e842a4839c831f03c47048033010e01bc6bd806b20f505c609580f11c1200cc043806f1af602ac706819320f504ae0788e090066021c03e807b00de35ec01182390e2608d470a8e211c1e02bc0558e1d1c1a045c0c9812b0e6e1adc0b88005213105c6019808700de47b46bd40f99c3203e47088171018a011c70981f5002d05c60788e09033e00cc043806f1af6008c39b90a30de61b840b880f11c12067c019808700de35ec01180c502ce387494080af1c1a3854836837723c2382c761871082e303c4704819f00de35ec019808700fa03140b88e151c8a383c00e823f0da20e9c5374171806601bc6bd80ab061d03e60788e091c32067c019808700fa01bc6bd802301f24d2c8d8823d0472383c7108e150256428c84c90b50026089c2a491a88257011c9c88e1281f303e4078c03300de35ec09580ab1c1a048c6f28e1102e2084c019812b01563834043806f1af6008c70b83091c3206541538737008e384c6f28e1100de35ec07882351c1e08f47109391025503c66f28e1101e2040c10990870e4a00cc09580ab1c1a02bc70e808700de35ec011818f0fb6447435d8e13044a0cbc5f88e19032a3b8c1538da306c2152439b8e230d065c4c1f885c71c3508966f28e110426421c88e8e130ed200cc09580ab1c1a02bc70e80f108e2021c0378d7b252a383c0f391b1272a498403882a91c32388cb8f869d0d06387c28784e4842700cc0378d7b0256084c5818e1084271d6435b8033025602ac70680af1c3a03c4238806f1af6063c11e82351c42383c1d281230a2212ac23481af8a8a44fa0c7c033025602ac70680af1c3a021c0378d7b074a048c01a412b9c2a3794708829b00de35ec11c8033010e06bc1d283a91c3a4a04710812b1c1a063c37c81230a925e720d7c0f108f6387c0378d7b1c2a379470886f10dee1d240958e1d07e6142c372412b81e211ec70f8e1500de35ec0198087015a383409181970a1a072470b8377160903c60628167021a3a0c0878033010e01f40378d7b01e2387494080af1c1a050c70a830d0612384470c839f04720a6c0ca85491b8103c60628167021a))) (q (ReplayFast.packedGroup 6 0x33168ed92449967193c32a913c97ef2e141a18bf6935b26b45908347133126b61a88343135932b61a482b49817302c1a48b4e995734a46a84c9d81be005a64cc0fb1ebd2c5e0c88b16959702b4565472783221c9a64ac0933035323e0d591a0991b0fd48914c71802a5ce2602c6512c0d300611c92aa959b0e9c5664a17815e285a2a5c4430a95072e13981ca97ff02bc0624bfd8a5a607a5f9c089223d2fc600c8d6897df0ff491f4bdf88125f025e0c1152fa12efe0b697c88cc719dc3314bbd83061b8a372c17d0dc92ed60d69066975b0bdc7d346db816a1b6a5d1c2f52e452e5e3328cc48cc719643314913922632625c4c2f32b2925fe2db897e96f3327465684d719512d9e9ae975696b33ff48b883ec9687172c2e8840d27792cae1d5916a9633027c9bb4b178116617a582c199301d2c0e13c981095f307bc05d801695e75dac1cc4aed87d20e1a571c3fd19292b3600e82431c592b0e15c85c723f9268e08c90cc91d319349d6477381c24e22228c79f05290ad62288bbf056a2e8c3b9849916f11dce3b98b8913462b344744aa789ea541490449a388a22b8a3b9caf908a31a9c3b988e906561dcc4748bbd056a2e8c5618b9713462e243338b430d421a045e084d508a22eb45538bb50b4e2d6424b8aec8ee72ef435082b5174612945ac89a31712126c5bc837d16ce106c5a181c315862e5c5e084d51fe21dcc7df946516052b0e4d18b89056a2e8c3508bc115861a9c5de8af311d2126c5bc837d16ce0e0420d8bad122a2c0e1c98bb495e7268c5c48ac30d4e2ef4350866716860cac3408a9d0b5a2ed45d68aa709a22c0a561c9a317120ad45d18b59094a125c57688e893470ad45d1848316f2268c2478af311d1268e15a8ba3091e23a42418b7909162d645cb8b0516ce1a843538bc1056a2e8c5a18bbd08362b0c3e987d90ec21ddc86d8ff1028a06ec0e0904313452c1615a8ba309062de4245837d16b12c0ea2d8341251a2caa580c03700a602c257ccbbf056a12345d14ac397820ad45d1963d15862ed2579d75b28b52bb65bc903f27e92b8e15a8ae317452b9695f833695c7129c5df4a0f85e2195a228c2b5174615bc2d6859f141e2d645da82d5083e51942ee84510c452b3681f945a959308b40ff4ac386562a72553cbc1139f15c44e74a978bba515ca3242b5856a532a398d47d0671188633795a505e20d9ca3f42b5856a1a945e04431a50e19e215ac6ab177a2b3415a84d10f9e10c45958359168510c615a84d10f9e0d548608b4315860bc415a84d106720cdc0ac8155172e0b04a378b8908ae2a9a15ac6ab177a2d0c56482b486eb17747e042b5a8b60ad43528bc10d522efc32c8b430d560dd41bd87310f862b8c33c437583762d0c1a08b2b05e21aac5de86a517821aa45df8659056a2d0c1a08b2b0a3a104431085dd176a0dd4474843109522d62218c49507262e221bac6a9177e2d0c1a58a972a022e5cb81837506c610c45c4903f16f214747e1949088631a945e086a9177e1aac26d87cf2fda575a1bac6a517820ce419b814502b209745cb9523171219d40818ff5288d0ad65a1837528b62d0c3528bc106b22cac1aa82f1067205645cb815102aa0cdc3548bbf056a23a4aad81d315ca2de424e848716b22e2422184312f9a4d82572d03f01c62e240c684db21f20a1c78642b596861a945e0835916560d5417883370d522efc250849516f20ad45c446218d1211443104ae3977a2b362c98a0e9597100c07b4ac985aa283a561c34d13452a9e15a8b78953b169c7f94a9b953635bc2f08d74953717642ee8d6a94df35cc6bc85d71aed285e20192a893df477c1e797308d5f0b3c35749e98a5a14bc13849e186fe09ea4ebccfb0942251a4e7c52128ca5f7472e49c18bb251a497849a58ba2172c15c860e92574b5430e49158bba0cca489c913092224aa489c913092a128464649139226121c48a4971a78a4f9238fc71f1c4e38a215ac67508b60ad2498d75f01d523d62939478915f02ac0f047ef84ce07fa3f6c323064a0aec2aa47db9dfe3adc08b8dd08f970f04a9a85ba8f7b1ef445787cb09061f6c3f68acd0b5a2bca3f6c7db20761fb42d6963e8fb71a84241849b11ea19fc3f687db0fdd1fb624d88bd1562169c3f68abe8fb715bc1a48a87153a22e42d38a950cbe1774a2b87db282523d6ae18a8c8f9722bc3e587bd0ade2b2c2d685a715c62b9447a86a115d923d629085dd0c3e1eb43bf8e5c915f22bc24c8ab509325612457ca9b0a120d2446847cd89ea4f4a3e5c7bd0f961f3428488d10f9612643de87cd05aa27e23e6c7cd0b4e2ac416a89e68f9b120c3e689eb05aa2ada3e6c7cd294e2afa3e6c49b0f9a1fb416a87ee914b13d423092168fdf0d244f047ed8ade184c55885ad157a279419586a1158e197c2ee945715861f6ea32835509a25e1a3e6c8a105aa22f23e5c61313d22ad23dec4972a4d1ee628f863d25a617323d3c0f90ad91e860da85048f3f43ac10c476da3961742346c7af0d191cee346845125b9141e15f81b70d3a06241b881592756141c35590f68a0f0afc0db869d03120dc40ac840f0a0e19d40aa82f108ea4e2a396c193038d1ca608f916e8e4f0474be94725a0a2042400b471f8096389c75782811d751c6e03d95368e330054a8e83888e2b1764b4147138b56480a388c5ab0a8d) (q (ReplayFast.packedGroup 6 0x36ce919846f08be30626cfcd9f1b66046c7534db39b3e36ca60cd0a103152d768988a0091f31a8488888f90d4a40fc3db911111f21a9481f974d069244b247ccb5d183223e435284a7181d2d761a48b5c991312546444b5d8d4a2d7446c84a716a544c610489e6a25b57e45a9512b851e0a4c894c0a105d5448ebb397f6a23f471c8aa511d8502279a888c6a12221446e0ac95a4a22f5d9c19151118d4a5bda884d1cb1075260e4c189b306a62ac2883d0fd220b26cc1a88b32a1fb0d241a68992a1e7190c29b47098f820bec38450ed80b20a4a872c6b52f4a187a870c6a91c0943761e092e495432a841a2834115612a86550834b17911db6bf7815f079a0cd43b650d184c253cc0b350cdaa065a5a864c6552d2d430e207913aa16b16cc2a350afa396195a853c15f2fc932962fc97b8923f247c652418582aa0612850d6c30319427e5de818306fa03b284dce5104c2059c2e7865329f20cfa84cc0590526419c16f82e124a6062ca08842f2dde0f2c20383c92132507c74e5099802a0974b61508b81565002844c22d2d11420e05d810ca1034d44086507b85aa51da83cc121023639ba38fd85d02361c7a743ce871df636f411a8f02919b0d54466506d8af241b2839c4b107a141c6258814aa0db196c2eb8430a0d3104448a506780b20a52831c197038d40ee2eb861ca06b4d143289216a05314842b88536a03b0bc490e50118a8a16d27fbd2bf27693fb6ac594469fd75b7c236904a9fbf14ac0f685469fab573c578848715c13e9ea3a95989c7f38fc0b9816f1cf538fe003816d1c7d388e2dc8f82999757bc7118b90997327ac24889e6947b3ff48f146ff8dfe5a3451e8cb90b2e29b237fcfa719961bfc53e4fa7a73e28f42c48a449e4f3c9c2888faa9ee30c0c23e4f51a66a0e2279ec1ed075e00f403d807d1fd6417279acc1706922d6a71cc043009238e2798c4bf15d52c5658a82cd19093c962ec8cec96270b3416a8b1280a30fc41ed8421219201421b0c42906c13c46b5e86569e1b0e0410a4ee3ae8e4afc92a4ec3890e2e2a760cc3b06922dea75dc48709322962757cc4b090e30ea4fcca7d13f20b445194ea998de5a146414ea387ea18642134e8d8182499c10a4e83824e02ec861810c9537517c0418a9a936b0304075499f88da3fda3d6c65b251117b64cf85ed0a5a1eb4351941c8bdb267cab98991131e098441d85ed0bf21eb4a0e499faae626444c7826105e253ec19b8363136a4e0c34d80a1010a370429687ad283a174c4cf85ce9b83059c204883a936b26444c7957304c20bc419b835528e2461441d89b50baa521432c86890faa1f0c6e0941d259e25ba6e0d5731322263c2ed89a11b8225ba4cfd3831d5244523d6c9a12ae626444c782610c263a0c3d686530a520cdca7c899f1d1a521475185d50bba173ca38836922a208049c1869b01420214754c3cb308d3a8ea429573131e196c21891511b9f0b0c6e74e8d9322263cab982610c26268474187ad0ca60cdc1aa896f05aa3a3430f87a91f7e4a7ca9f94709d1b177435094709d0715f44b747ad9322263cab98167107610242ea89a104c25074746899f1d46187c3d587ad0efa1f0c9e7820127061a6cbb48fdd014202141b594f92a160ceca42815d1d053a8e4c7957305864e0c10090b9136a5212746d5731322263c13085291d1a0bc4a7d8673243a499ca338fbc9d1b2644a0e9573131e25bc16a8e110baa14a44d08e8d290a196c2184e8daae626d44c74e83869a0d244cd898f05f2193c32a814527a251f43509471217a12044cc49b582ce0984abf866905e253eca338fbd243926564ca8349136939c62548491128539b65df9779005937ae7368deb0c323802736c6150c2e37a272cc53104be173272ac11b254e03ca728c261052138ce2d697e69c63121cb524e2f88125ed2716c04521e5389e2398b049c4b01e4040844e8a771484103853a9c472ea426d8b829c4354846ac4e1f89aa134c6534e1da83e482270dd73f1fe92b4624e849915a13866286850b1e45061606e81849c2f1184240489b971e121c5bf40d789ce226c06b88ea930f0d444c34e159ef25e2a65ad267046100b600d8091023a00b2574c2e51f092a6e057844e923f11c478e8cb5091e247a3decae10f7a2ba2537ca9b14dd384e2d58d7a9c230984bdf4ca59e3a251465284a51a65383e32786530ad9383612f81fe8a7715dc29d4e0ba4060dfc2d94e098cbe13543454e059c123814b2c8b729c132364471849711b93816252849b169937961c193dc9bc35cfcade4ddb883618926eccc9d2445375e052803c9bab3de46e4c0170a624bda6e0c65b0b0219e26dac5a1266936a6278966c9b4f033c9114d89823236226d1c231257e0abc1464d9b94062dec6cac9c916ed361632986511b0704240664c119b0616342cb8c109b0756345154d7d8bfa478a6bdd4b3002d35de7bc8d769af3011425983f72a8535de33a9089310135d604492c49adf0e8401849d18aa646a249bc45b1fa9034649b89d101a603445be4937926e227406b88ec9ad73efc94f4d699cfa5eb47564d639ac63c2c30b8f249ac7186c30a8f108fdb194c3f647c988c21f226a8cc370bc230e24dac35113691f263e484c699f30eb42a342a3854e0a8c7aa495592aa242c0e0889a8f93118492291db0f9133be6378349175d) (ReplayFast.packedGroup 6 0xda308c611149a123452846118932121c696858114b100de127821312f20dfc2b78f790cea040c30885432eee00dc70994b319de118c3929361036e590201bc03717d91846081856f1ef2151c901951b0a023fd43d08931006e1842678cb3906822c82677d05d257e4aec8ee4bf9855e0a3a498ce9d052a0a4cbbd82e122311e8602e80a11e6d00de7bc867502061e84baf89310a86439c722977726c246bc1b1803719de04ea3d0c56f0a8e480c328920b0a021e84853964097db15bc7bc86110a860844bbb8fdf07a24d8485691a32e820eac31d4611820619d42b7854724061944905850107a61e841d7964130565c5475390330c2218ea528cd010b022942526ccf30b0229323d0c07f20fa5c22127c24f042625e4a8883811ef219dc6788360849f25e41098381072615bc293921f075e0e441bf8f791a12525491f80171af652247ef8a7707a607f41d5814724ce119c8ef87a1049e226c67d8343090e2fe2127c24f17d20d641a18f1b16e52fa65f4848d17d9093e24c8487049d48fe06e9714a43f19cc2fb822f0ad947b6bb78b38a3bf05c4a6784ca9a13084c4bc83810726051c8ef821307024fe267dcd09091a33ea8efc499069a477a0a3c1471886121c61951e581f619cc1928f3d1d1a04fa8f0c0fb064a3cf4b6f813ea3bf53f44e64d378cea5e4244cc899037a07044a849b5ac52507a4bcc9b50cee25e410946119d4e5c4c69b8610a3bb01ec92751dba1f618ea8e6c6530c9647328ecc13f1bae04f28e6c325239a0c8a4bcc27b12f12996157981292f3441c2cb857f14ca25e2217c43f085e02128eac35116a547367ef9746936b26d410991cd0a4e19cc2b78c6b070947364da867704260e0c3ba51a780fa34de04081de936b19dc1098527136a342e1c2845b2e3926d6a888f79136a33c6293867324ce5b5c72284772d2126d67bc85272eee0e0c2b7827b0206170c93396d7304626d4a4490890bee33bc09d803d00f253fcb8f4cef835253fcb6045c3820619cc90f85c3065131aead7822d234124be49796e919e12b961a08349164d298e1a4956e941740b4b6b49df993a48ca267d6bd099d084e67786ab042522ce1788ae48427084c4598213234e298c505858113be123469b49df93be084c8d38a0b0b0219dc81f8d0a95cb2b949b049df8426469c6358a0b0b02277a505c213234e282c63551a7842615cc2c69191945a0d245064a65869a28b2459d1910ae6163453284a7116546468c884a714c531ae63585811455387695f905d051d298e70e8a62a32322c42c0895a86bf0d7c2aa4e219c4235227a6d38f080e280270ec5811aa5383e230972899ff00f40a04a0188ba60aa4bed25b140d1e9e03c95508be707f460c456192fa0d4450a444588ba195a109c213140233bc1c985610be633fc0db8445036e47343d34cff9402084c2b085f31e9a157c67f81a9075e5bcc64e846d171133fe8ea8cef1402158410985f31e9a17d435585eb0bee1a8c339837105e233fc70e86571f7a3ee4707833c9e9b15bc64cd117131f42248d047a78ade1e9c219863b0ce60e442b6929d1e9a19442978c99193a04ea3d3c6730ade08bc88b856c8be728042b083930be6263c07f87a6931f33bc5008213072615842f9862d0bea1aac2f585f730ee157c3d38c9923423de4767919115aa59d44c75191866e33fc707c25d2ae51e9ec3b8f79306d17ce2b08213239a19cc2b7856d1c1e0ca407d93888ac333bc3398a01042619dc1c987a70bea17dc2b085f3065a61dc2af91912e3e46947bc8324a3230bc4c164561842646441168fb90f4e46442b0971ca32319dc196867323211e9e500839119de1a8c3d3867719de28041098393065a47348d351d5875628028d3c6730ade5bf42b68e0f0a5e0c94bb381b3075618ec8d390d48f4f19dc2b7832d0f4e084c8e6c22d0ac646867dc971c8f4f19cc3d344458be617d43558504886710cc2228084931f263c8d04cff83fa2c06a4a8085222a2c02109ccef14020e4c3558213238a163457acaf519fd4716526848d14a146fe54f95ea842754a4243849904251e8633986a30f420ca28d7c363235d46f61b28338a363433c15a51af86ca02128d0c9ab234146b650a83491469469e88a901ea34327fc2c68b3ea3373ee460851178a5e445a8ccc4fd0a0a06c426651858ca21dcc23751178ca2304664e846e96ab0bc488b4a0198222d548c284a314012d563558cee940328042c68b5498230d2460851978942127446c518f8952329a4ebc9d711ba12545b749d7890e128446f493993ae121c24a8938a30b2d4c2c58b9e89e713cc69a84a7128d13ce24684f2a2ff117410b516983664202754c6a52d310876207821c99df33bc2c2867722d23aa28bdc1d701ed24be24a8487125d1cc63988328a2ef590c2a55117a22e0ce28b4c34924a1459e17883392ece0ca2677d16719dd180e30286030109459e2c9867724a20d24515515b869a0d4459f51598ce615b41c8860ca2a32e8c5a449df869a277a073c0bd01cd41d60889074a29f23e4b724c9f96f2135426d8c9ea29b01640c45141870e01646d9513f8baa60d2898c5d921c944b62fd85fd010944460e9818d030e4c145da813aa20b4ae413750a185e206c419c4ad3869e2b4a7f4cfb908dd23e647c910511f243f2753c07b1fd1076603e808103b1)))) (q (q (ReplayFast.packedGroup 6 0xac47f14c8f815a323a71cc0451c711b4636885cc9d7b008c8474223812a088a663c58928ad1dae0ce876a8db7006c36d49ef88c227ba54bc589152d01ae0358cc695a3025c75e4073832e01ca032c23500c927562c097da91a72b4446949bf8682235244bc9bf112e070c4ea4ae1a7de264446b81bf16792b46b808ad109462b8245dc34b068222ea8acc88f06a622f285bcab506a626da853c4a9092225027a6c2c118ad280650083d30102490c7a64feda18244c43e34fa58cae11b41c24f33894612a4c12436986d60da40424f1b8bb258c275dcc49090e30e2746d5fd2bd5298e53195872add38c688c83369c43242c1a488ea9a0b2e141a48c4497b752845ba4bd5a91e31924d7cd05135e0d345ea4b459c422f6c5a24e2186824c0a6c2c905069223926aecc5f06922e7a572cae517aa34661a18b3e8aff07f42bf4d0586820d1c4df4cfb9f4a569a67bc88323f221fa176c28b05d933ce12e81fe928738c467b84a1128533be24c9442997f2e2c24a88ea992f19dc9284b419682312a63bcba518d712645bd4c17a90e0d44a894bf9828602ec0a04bd7a2b654c44df4b4186922e2a201c4030c192cb6a6d8e209653582ca7b4b2796522d0257ac34317ad2b6667d849915b105760ae8af509961954bbd4af582ba1332557d115050a53e2555d41f09952a7ea948af492cb346425089649397346424c8d5c92db272c4b6834f12dd2a4e0fe81ca950742dc557457f8afe2c9c1a28a9283972a7c0e58a831509273625089cc85530aa45fa4a0d941a0394919498383fa260a554c5270ce2116c7f64a318516476a506c15f08ba4e3c26684eb07a527f632c868893cb19dcb7b49e386a225ca4e5c353069a27922cbd1d5139515fe1a1834f15510ef69c4856c86470ef41944213af7e45e42ff83d080c34afc5fc4037806e018451883670afd07c6baf821108ce400a030c06114622832030c06104262aac01b866f0cee15bc19681f129665c349338017018e0c8a0f8c21103e208b41904061806e1a9410985272e3a3de4518856f00c235ec06583390aff15fc2cb834113fa164c596459793fe164c5a2457f86925b6a030ca31006e2aac10985270b2e15fc7bc856f0cde0ebc1bf975f05ca0844722908919e62ff419083290c0a497c09680ff010a02c403081fd153e072c4f18a848b2f28c4aee83490b2d2aae5188c17141b31ac5064a1f8a4e56ba2cbc5970b22287a2bfc57f18ee28c450649e386960d044f1859315552836aed8a0c98ef0e4c2bf80370d4657722bfca310afe31ae1a48d850b26160463b4a318d4600da2bfc3930afd279e2318d368aff279c01b86a30afd279e10985272dae15bc51885910b260d3c6bd89e6946300dc35183490b2f287c2cb8a3094eb0bc4ae048adaa0a474a0e7d8391a0a129c49a4037806e084c0e788ad070215fa456c037039e22b410985270ce615bc1c08c6a915b084c1c0845b0afe170e293971c839f00dc0e78a75006e073c2cb85930b862d6c5bd83931d85170e01b81cf0b86165c2c98c97072622b4a584c97992e128448e45c38b86073c2c98037197e3b0c5bd4cbf839e164c01b85c3296200dc24383491895170e677803704260e4c29386730ade4cd485394b30b85073e01b81cf1d7529469b088abadae39120e7c677039e0cb445548ad890e128445648ab839e3c6c1098c170ce60ebc293803714a2005cb8e83932dbe031c1ce88ab090e22b2528cf7906fe149c339856f1fbe3ccc190832514a245a20e7cf1b0426305c7bc856f0ce6149c6779159197e52cc6bd8f111d1a073c8bb971c9d1b0ebc7469714a2ef0e4c8bb86730ade0e441d5905b010a08bc8c0856c997f00dc60b8f1b22b233bc1098f7906fe149c339856f21ce08447ef908919e60eac8e391811e6242b4c0b8cbea303152c28e812d01ee0ca28acccef04263de401b856f22b252cc8f28d7aa2b33de41bf85270ce615bc1088fdf211233cc7998321215a0eac8e3917b07a212fc28e50a78ade149c33981f121ce08441c28fdf211233ccad79361057e46048bd91c708ea538a78dc0371e365772819c0c101d13cdeb5c8a109e6719cc116908922b20afc1904f1b8692287c2c88a309d7728341a48d84941b28342bc8a109b0b28c42bc8a2c97f32fe41184cbf866e46fa53ac5930b02290e9e08bb6947f01ec041844c8aff15fc33b8a3f1486160465f457f8b2e16442bf8a74915b250c2c988ac9a133aec8e245c3872a005c7bc85c312f2478418398172d39305e10985270ade151a50fca1f0b26305a680c527234133ce293840d211133bea6b80378d5600da66cc0bd06712fb669b80e4949b140431d49798a525b5a3d0c1b70a05184624c848719b10d6e59283591679093e95f835a806f25e410983810f4225e41098381006e093c30848cb94520d245044037919600dc109897906fe3de433a810314a22934109897906fe3de44658a51049e00dc0fe91bf153e512a528c6750ade14a4b6b8d7b0cae42b48738f3308121732526ce1318e2118c06e97889263592458748cb806e093c33b821312f20e04308856f06fe480c1c088cb18e2151c3288109239a0cb4909838f01ba140c0d88d84806f25e41098381006e1e8612787a09197546c00b47a189ca16043d08a51094e22aa3d0c499119500de4bc82130702093c4bc8611071e) (q (ReplayFast.packedGroup 6 0x55ca826c9790a5241347924cc5a6a219d4274846119894d7686a828ea6ab0d9c45953538f821efc3ca8fbf28b651c49ed8a75182d4d464fc8016a69732ec24e8cbc9fab051c1a58fd4a0b3020c82c5105845a0ca2191cbb506451fb632887ec9a6f0eec2a34d359ef2482c7d24cb788b634dc9814a01940248ca653ccb7091a128c6534cb79a6a32da835cac91a01409e12e91a095930bcc56441fb8ce641ac813826f04da44140fd8083306e11dc1cb5349a7da151ca59975301f12fb622d8bed244547368e68546a683040c70d4d35892234d2644c2672c1d08a61148e229247248c2548c88a67b328c81f960311c54ce612e960ea66f09343d65333ad92005a154c34305514c7e9018713263d25ee1a8897aa6571064b008b529117222c25090b6a42f2e942518b5a9ce30d4c1a88a9099474cac25195f8923b39c465184951239437e35185b28da309843684699879a4d14095825f002e5af4266921701921a626bad0df1ae945e612f8e5922f217ec1e8532faae6611c9ed532bac0a2e0a994c671288d4c9e95f822922554c8e2ab8fdb24314c7e3138635243248dc14a496592ca128498f496badc206324b2c96512ce1eb44b5531f92ca347c3d68d22a6371c4413d5315a57e58d2662ccc509012d9e0d08b66a38701e4b2b4d2fa8be1314b7749f984be1b42479c8f313f134269058f109a07195c0ff8fb89187230caea4a3f947e517a66fcfff22aa173a589cfbd28fa1202479cb1319062c4c4794cddafe64ff42e74c5b985631fc1e08c5a958b400c8e146018b4a18ea2ffc6010bfe02124e9ca551a22162469049cd8bae0f04a3548c19182129c4e648f3859e2b12154c8f30551224e44984a713a52f765ee8cde8d270f34bf784cb0ca21a4c9a248f3894e123447949d3892a274a578d4f51a05231e1c085b29187231c253848d1185231e463849515e129766848a6914ba120c52a4bdd890633724e3cd2f092a254a4d8c9b1138e0d1c5ee5307885e18ea86cc43d07d93c9623094f09e3f4ccc99b4e9b8c961a3c2e549b1869a0d044d84dfbaec24c5c34f4d99802e509c05d848089f713ecb1b4be9a99e5be426449db989e121c61f490d97d2121c24c8bf4837b06f448681c313b535a6ab485e12f4e1f4a4c5d0d9158a43644c5490d921a06f44e3426b80fe09aca7c4d4f8a5207fc00b49a5a60e0f344d24969928625a268dcfff22aa172a672cf2519c922766a7889c928b35a44a28d98955b37ec78f811d1d350d16556834506962f7268bc1a92fe932ee98a8d171a3532be03d807d0c1d32466488caf19754c5669194231a3d262e1a6898aa2d334842ec8d24a2b3611414747c989d21f2285bd169216d43661a9956c837b06fc0de8c669a9f255c0e0890c9a8f174c6f7488b9116456244cc899120d34a686c8d4e99575d1426446cf9a521b3c65584d31a8d4c467c78f6d04663d3a73ac4770649333666692da9ad335a408e81171ce92d0e2948b429f5f3ddc00b4fa99ffe455490c4f1d87a22692660c52d30c12516bd68dac923f251448f4cbd998232f24a2cf1d12893dd608d8eb69c4701bc2e64e1f9ffa155c90c4defa396173213ecf2d1c9609f47aa4ccd999a08e46f74ccd9eea388c7c54c9f850a57125bccc9f16f2387c65b4007803600640034cc1998233327c0c091039116e67d78f810b723ea24a2d311094a122c4a2531192ae124c6994a6194960f045304ccda8a23332305c2b30c154c2626b8a9699935d1c1924cbd997a3322981d20b1ef24bda3c2c7850cf148e602f92392c861472979c5250bc215324b0cd3b092a258249fc4a9092224fa954c0e325514b9632d865913954b7632e86592bc54a0e8c2958298674a0c25384a11865088e1f98222a5b314dc235c64308d54b563e092d38efa43ccbeb52cf963e126459252c5a60a374225dc1d1097526ee59d835113754b063be92f0a57b17643e394150d6a1344a464b0188662c025e5c3431795334ea5b8b3a969f4454c188084969b2d3424e849116dd2d365a7848716993346669848d19a14aee03d85669bdf37bc6fb85b91bb9475e98291d705294acea7585b3296533be6778b6f091a2dca955c0e325563272957c5d925ad4ab61e083e0936f0d444db52ab85ee097419e94f90de14aa60e99253070d4a9e22e9737271d4a966568c48a5430d244eb5261a4c64982445c34d0696222a94cc34f16714a2659c9287869e2ada941c8fd0932240a449c895091a224a491c923092224424cec34d133926f6a8b89bca503237424c88e2a4ff00dc7e4527b869e0ad2938c37f05d149be1a4896ea4db149cc305265837a2712931c34b069222e2930c8bd069e235a921c2cd15ed484e1678ab6a3df494c8f2d067211643b28f0c6a528e1477e14994d5052946fe1a491be9ff73feca0f51dda87a4fe28edc34d12dd47561c082e89e1308e478451c586924fea8dfc34d1119468e1a89506926b4f34c3382051509139e60e83c11861035e06b84e7126940ee20f903a86b70d6c5d45181a8722cfa106c6fd041945de38d91eea2d30d341a58984a2b72ce4850c351137127667dc825d264d27164e281c313b1225e44b94ed27fe317a847ca932ae5386e2938e1aa1130d948504ea381363a8a54bc65f152d2c0e0448b0280d701b4035503388da40ca795c52f211113c62788f2a9fc7) (ReplayFast.packedGroup 6 0x33ba6d4d3b9093258425f1cbe50ca22f8a349c1590d2535b606e818689f313e4a404d6ba5be419c0f7821497cb0f34b4b4b73a50212842538b7297c70f349a2982102b205748614aa7ad6e306414496b4941b08041aa87b90a7126ee4dd960e937b55cc2ea85dd2f72305a4ddc26724a926862689034932f0efcaa249958baa5ee23f7d34717c64b8a3b6c3cd02ce4344328876c8c43492c6b5877a8bdb0bdc3f745338a6603ec8e280fb230214ce4ca862106920d3429989990bda12344ce45ed8d4a00dc24393f927b61aaca2c85ed28b6148c17894710bb238344cd8a0d13be2f92299c62106920d342f693db05e255cc07d8aa71b5226744cb92f7134254fc12e83930a652686a38847106920d342f693db05e200dc5f28549134118869ed95730c42456cc2389bb091a26f24ddd1e1006e121c9fc93db0d565164a2d85230cba17646b68e0d137628344ef92f3182d383626d93a6954f03ec1c34621a7b655cc6d489bd09324fe4c238e0d28e2128c8838aa707261882706d45b006e54e26d4d3db2ae600dcc2386a528b654e4a384d7991f2306a4efc45d1712277a4d0c999072626824d4c715292e58824cbc499132d26364c689a89adb4b043c34d35975212645bf4d2d8baa28f2679d1972d450d4e546835313311fbe29887ee959314bc5644cd9833a35e2644c2f919b10b9e88d82e697eb0284c294b09a5e24cfc6b64af194ca0ca24e3c2072f2d25064e3848d094e2502573d77b0a0926361a78351131925962ee92d6921b24342c296a0921b27c42c98b088f6f081c54c4663853e5a4a109cfa7029f08141038ae6820b0f3ca0f40fb81f604146da85270ce619dc0a78f79042624343318af12ba23e944b291110f6d2bc633b80fb020a149c6da9511029e3de4331890d0426259435680e32221259607d8105029e24349ed46638ce6149c1968662928f0bacb2193a4921b149c813906a8e4b149c10991791a01073e1b38b54820b073c07d814f020a0e049018bf51c3d073e07d814f039e072c33b832d0ce6149c1788663b05a08b468044ef88ba170a0e7c1cf0395084e22e971c839f03ec293814f039e075c33982f1088a55cc84780e303cf074c4a341d7a07e55ca0e7c14f01f6149c68082f3045a1fbc0e5414f81f636d41c241058d4a423a07dc1e707021c940a782130cc63de433b81051fea13bc33780fb06c2073c272832d064a042400b920b03fe09343d691b081f713bc33781d70426053c7fa87250cc63de4486801501f5243610981e7002e0eb4a5946638e4a04140a782130a523de47fa8e0d3046198a463c6750212118cb2040fb81f60ca41b6975305260a3c02982ea8e4b075c10984ef0e270d9c99c953e89df19dc08286ad029f075c10981e7020a19dc38987112a36384c32886530c9631c435184ef029e2bc41b0414f8e263a7435187110c96194c3288e130b5603ec899814f02fe018491f832907721a5486b863a89df583c0aa836522660d8408496408427079c1c08105211e13bc08281d70e4a084c0e5836719111c968268fd48cc7051c1a0890c89df19dc08286ad020a079c389908e83cf075c33b81e709de4acc1c241e78d46079a277c4ef020a423a277c1e70cee437c90141e78cee04140f381d6820b1a9408283810d56041427786772566075a277c1cb09de00dc463866289df075c082922301c219d469a41058d56231c33b838509de259439283ad02091c960eb84ef12ca0e1433b86ab1b5233cc00a815508c6583c392838f235e1464b67496583ae3eec1c244ef83961aac46380370cee13bc4b2893312862bec56f9597127125960eb82f1118e19d44b286512416055495a496599f20e12277c38503ae231c01b84ef0cc7198c33c82f11a5a5552277c1d309de22cc1aa91af0a9613443e79554820b151c90585470c960cb44b28ff5269203e4082935c9feb4c9c0304fbb83a60eb42a3920b075e48fa679c2f1002e482c9938cf280a3023c0284d2d8f7e3efc3e087952cc2570453148c78d4a14a490181d70cee4c6c4638d2d240536a69508afa9a5b0eb41c24c3386822cd25f1c5d52f6d251e91c818c83af30cc5f181d72bce0d4444941d7a7b6251c33781d71a5a18861b382f10cde1882696c2f129ca482c2224be38d4a251a500d23314022f8c0724cc58cde0bc41b3984f0c431cc498a86209867075c1c08de117d92fd64bc93028f6f1edc1a48ca297cb43043e087bf28b64f6caec8c16928f51c44a380371b512f8e0af92a695e304244b2c32d0fd9251e0eb867724060e042d9852903ae3de497b83810cee55ccc2386ab0f6e328c4a3848d09220d0c5f2494786822fd42518be29243251c24a84911241251e8c78946918319bc1b38ff72a7d075e9fc88c103ae4cbc98f93db2a7e09343528499090e3eec57887ad1a5923060eb8663006e4cbc9bb41d7aae619dc98f81d712ca33147fa88c1069a30ca7fad0b526aa45647bc93ed26c20db41d696dc998b19dcab9931f03ae4b944b2c52912f21ab4826935083af1a94ab98037263e33140eb9159049a25946d4d3532181075e9ed957305e219dc98f90b5020600dc8ac825904ba005cc1184631fea0e3c1d78da909a202140eb813b19b20d549a0c7cf28e142d69a090b4998b14a4c23897919894c7e35186ab263e4b9601b92e526ef4d4c33c531fa63e))) (q (ReplayFast.packedGroup 6 0x1d4451e426baa8207f418c91a70a5e09aa536d61b16a5297e5368a5e83ff07fc2f9c6a903b90ae632a864d220907fe99885a70b4641f432a81ff22160b94845929d066e45020ffd3310b4e168c83e845b0caa3ee41c382b903fe0f9480f81cd0d4a10f42168d7d045614ba0ffd33108be116c22e86550ca21aa4b6c81fe857307bc96f821883ff168c8f281ff0ab207d42e685f283ff2e5c0ff82b930c62a6252fcc6f14560b3c55e42cd95fe0b3452f533188be116c22e86510d525b640ee86a10d4e36cc0c5815103c222bc03d933126f20f44a2285d0a6f3193422d865106fa56c4a7553318c1a07f45cb8e45052941f6326845b0ca20e042cf95af08be3914bfd5027a04e41f41ea83d12406020c03e84092eaa4cc431d507da04e41f431d92fd2eee10241e985eb073d4dde48f935387020d829a8d77f16654a56a5f81caa0fb4d4c9a886ab0d46465483e96c902b24a54a5f976507a614a431785cca0fb41f4c2793daa0fb4d4c9a8937720fa5d7c0b05377a6a21aac35191952a1e507c112862f1bdd4d66334832ca6a7151c90183d30a564d4426286ab0d464654901807d2e6a612c02e91df2ec92bc6325865315e25df29a8d35326a2151a9a9c5292fc94d463179350821b5ddc0865351a6a2020c03e8407099211946bd82e2a6a30f4c29485cd26424a525eecbdd19ad409e1d59026a4df017c02e820f266549969378972a04f2fec9a886a317f614a490183fd07a20e1422e9027271e4994334827b2912612c9ed53518c5a5efa932c6572006032400b502787fa0f4429490270d461aacbbb9772a22f024401a502787fa0f4426181ab0c5a01fc90185290b9a4c84949828903124f6a59fc34317cd2a4e14d823326b124d649a9867167e080c55e49c585260a5415693a2931f27140df926518c912ee01b81fb8a6a263c81381fb0d562a4c88b84bb29d60974b0591af07220e1a88bc98f204e1aac7d98a930a6a12ec8a091170b4a53ac795921f0bea0ebc04294952de5409e7d9898f204d4d269789171856a0d241038a2ea04f1a8c91186ab09e654e44a04fb388da2a3a54cc1fd04d907ee54c918503f65c725aed02716b907ee4c785351f6640641be8fb92dde5a2c0fd821915913ece22d843722e12cb61a48fb2931f17ac4c790b10b4a2cb24c7c52d0bd6263a596c45b1479233e4678b2d1a7536f608c811b1b794b3e23a900697cb4874329816680ab0f345f2982102ba194428a8054a487148c7e387cb0ec61d943bc87410a6e1854a974d9d8b2a609a4d2c0e303a60632452c8a51349364623c847520051fbe3e087bf0ec23efc3f7424f8aae4a5a114d2bf0452093a6c5c0ed1cf122a60a0830f1151112635584489a53027c0ee81e102fe383c0d597f30995233e5968d28917b490c46788bc94b701fc52d4d899b22362408a811f1b3936266c88d891b15233e16a82cd119d490e16782cd1215296e03c82ea93d7484c4f58a2505a2296a909d2432426312a297c52f03fe4f845cb510b8106442a6d2c18d259e062a6d0c8af00fe3f826c7cd8f269204540908da5047636829a4c115024236b280fd6d928f509ae1358163203d490e16a9242a68f39ec6dd81131d554d1698e80e900765b4a99ed3a121a94cbe0c6818b034a5fd2817c2f5205d412601b8fc09f4313f43038cbd16f23e82794d20d21aa0a42536ca6d059a4122536c9f105a229b26b1cd631e463ca430c8f0e914322dc45082d1114d4c9e2d083af247e35ea98fc25d2b951fb632587eca637097456452f39aee005a972c4070a0535de0848be31aee08c2967c1a5115d2f8e33a8be2a56b03740ef4d8385ea360a959d7f3241125962bd8964a54314a4711525b8ce61674a8897e9143d432e21783ec9bc31edc6f046d38bba1b4a2d7ca6b0b5e3d0a6b9c2e51ae5079e1be975b03cd35ce37f85b51e852a0654085771ae5265e0ac833d132e432a813c207040a2a1a54cc45d151f2e24a754a398906125c51c40ff8d4e19a434085b1222e277c350846f0caa117c8ec80ff1f7208b41c38321209a0dc481394ff09760bac96f4a1185aa0b3454c49f5856a081c4fa47b788b62e246ec420984121edc4fb4209840a0824508497d92fa496c1028a8ea503195417982f508de53ac07251e1894a125c47e4953a89e254a4fac2b5041227d21afc66906be0c7a888d1111142081c45c47af8ae21ebc94f518f8b0e463a26cc5712496177485492490ef61df41538fbf0f56519430e861f09b241925f1c2f52f1926965f189a4a38b04246ea4c79aa9e2e9a5dccc7906922ee28d8d69b1879320e64183491785465e5d393df16f9463e20f97e2a3030bc41b39200a2f311746555111841259fa668d33d094e57fa308c61119a1073e33781cea1bf03846ea50d78cb2545249ac5351269430e89685cca16b513415a40f79bde174420480f6a0d7097c9994d8388c6360a553c37d1bc127e6071975b207a194422f8fb9154e27e25a4c22d169112ee07184baa09b020c1cb47878f0e39720f3c6a501c640fc0f350358f3e419a486d251069e24326a5c0591a96494a7fbcd3f1d193f5612f90ec80ab0fb42e585d100aa4efa7ddc15506792f8e8e581572fdd2c9e02c91e521da494c0c4825f29bd2bd657a8b268d271a4c5f14e1f9c3e3a7624c94c1298a4b3a70fd42f28564b3a0a3c1470692) (q (ReplayFast.packedGroup 6 0xc4360874f0e6b3a8c27bce2b15863daa1fdcdd11eb605840548f65180234fc1fd8bf30d821d3c751800c87f7030c08797670cea11dc8254051803205840548f65010e1adc3a280311d463004006c7511ed5000602180a91eca3d9c1f9816100f606ec1fd847109ee1cd40398023000200346e880a71eb6211c7b183db00a20f0c139828104f216dc79691fd1ea9211e0118dd101523ff4bf983b50a3a3da47f9803710f113de0b080a91eca021c35b874508420f6c7b18ffd075e374400c84f687f73d9c0cb804301523d941f98161010e211c39b95430e8a12c421083d907b60fea423c1bb02c202a40118dd1075e1474423416181523d9403e83a1074a0e8c6e88f69014e027405287511eb6392c77f83971ed618642888471053e05847b38f79032e401c5898477004a3ada0b0c0a91eca0e946e880a71eb60e8c7b487511ed60a7c1fa83a100fa0e5c23880a51dfe144404e8e4b00861864043807923a23adc012811903264d6c0b0916507b63a247efc8a91ec52c4e0548f6507e6010c043935b2a860f641ed84b107f73f6c7b1416182ee41fc9af40a9810e028c0548e4b1ba200641fd8f6b162605845fc802e82c30fec7b580a91ba22fe40b04fd5a08e3d525fcc3a915871d447b44161815a3bfc0b0819703263d9c127d7cb1d6d058635e86f90d721b0c35b86e9162602a46e880ad1dfe028c72580af1eb6021c03d81611d1205dc9ab91e7038a2c0c796827306ee3d5494981ef1ec20cbc92e91431dad05860b0824e915305ac0b78ed7017a4dd22b2d873011a09cc13c8f2d15863d520b0c3fb1ed602a405781611ffa4e1cbf38e951ed2110e01b8a4482c31ae436186b70e1e0fec7b580a91ba202b477f80a31c9602bc7ad80790762110c21c8e9517f638bc2db8f5505322c0c13c816b02de094c4448ed7065e2fe40b0424f87560fec7b5824f017e030488f424f8d7a1be458983fb1ed602a46e880ad1dfe028c72580af1eb601e42b2824f0a122c5c8a28ed702d6058c8e9925e8acb1d44600424f87f63dac05480ad049e3bfc4548a3b08f614347b3424fa52e093c60585650d0228ec2468a44962702a46e880ad02463bfa496d3631d110fee92f83ab00fa402c28080af1eb60a7c2ea80a91ba2028c7258019008602b477f812307f6474475b892d07f23d8c1f28fcf17f613a429684470ada16741c3492d832611c40438ebd26e634fc0598d91002d0fee0548dd1015a3bfc0918471015e3d6c14f80230146392c021808700f23d9c28683fb032e4594aa1816b02de12c45898ed6912324b40e088909f471d1437980930a22072416a93849d370164c2884111381182e2cf860a9baf0a7430f4d2f8c0e3e8a60cc7cd07260c9a602c1592039263eb5e9705002d255601b87ce8e371a4c0fe46ef8cd24c9234cc1ab115d1a3e835828e8cf708641728f428c1719a41bf85271ef2195c7888fdf180916ce2f8860b1b7d13ee0ec871b282244dc06643cb931e25520e6cf790ddd05a60e69253229a02f41e581cd24a6453405e94bf27560734929914d017a419c27d801704ba05a227dd067055a07348a69253017a16cc9d584fb02b234bc89e45b3a7560734929914d017a1934325868f2a3a19ec1bf971d0b6505a652d81688d1f0734929914d017a52fa1e5d4bf21d907361e581cd0a5213ecb6f80dd1bae03841bf8669064d13eea5f8fd5002d0f2e02c818b034a07341c18dd7275614a49e184fb0d5a1a6460c926b0196195ca78868f1d364bac1e5949506c1375e0e680590d4a146c97f92e904b6481227dc059031607341c193ab0a521aa41bf93af0186032c0648dd70cae199c33e813f12e1073602c84fb07da07340c591d9041e52fc0aa8157274e534c04192df27563f828ecd09923c907360e680dd1af647642d49270a3b3073406e93ae89f713ec8ec85450b5247928eccd7b039a13ec02c80dd0316030c1bf86a72576476227dd27125763f4c27d52bb839a074c02c813303164794a5f854502aa0dfca3d8a9b01065b7496f44fb89f6073402c8d7b01ba062c061813e89f749c49d841cd89f6146c02c83ed09f610140ea81cd07ae1464b6494bf30ad13ee9d580592db24e849d683d7276252cc6bd96bd02ae5b2427d818b0d2e22bc0f080bf25764b7a9d6d3ab0d5a4eacb6c93ad27435bbc05693a0a75b4eac9d796d9275a0f5a9d8c54523c94ebea5f91e4a75b5b6402c815708ca5b240c596d5035602fc33388af0cae150c83353ab8d4e49c29d3d73307ad4e86b77837f089d2af69e18abca49f5da4927539ba02a18bc884539784ba099c13b539184b20a423abd4a52ddd11ae29e875708d5437e86f9222a38b116c8e29050a71319842ec95a8a6fb02448b253798ca2194c066533191ca23bc48a88eaa327199c22d922320ae53a28b1c4890906238a8a0c0472325441630a8422a11712c427e476b816e12cc3b54db38cee36ca80fc3bf0baa486415a4db399a24f726bec1b724e52e5e33295be95ff1a941b3953f2c1e099c12e81fc957b14a43b682611076059c92a95cd22c64874a7c8fbd216104ae29493c304c21b4409598468c17442c3054a998bc2188251ed5a30f5914be680838484d700dca0141ff806e591a07fc0ff1b664f6a07fc6a903fe1a9c83e845f08b6117432a864d06561a843408a9d1bae03fc09f821904d6) (ReplayFast.packedGroup 6 0x49c2af8dd109c63ff22afcf631ece4824654947d2fb1138e06f8f65074a01c4234803908e211ec7b3850b122e12ac092875b16a63bfc37b819706923e02256d79b1dae05f49cc4071875a0e8406f8f6508d200e400084e301c601c41be805d1c963274256875d0d7a2fcc2a8c3af1ba112b62388039095612b428585331b223d9a038c4e301c63da41d080df1eca00e4000837d08da01741d78e4b1ba2023c5f986c10e9e1544bf993fd1ec63dac1ed80708aa32e2460844e39ed2037c7b2803900021544271855f0a22142c77f8f67035607822afc03712ad138e3508ff309c646ac959455181be0df47b284690aa2000402e8e4b08e20e8401c83af1ba22fcc35e875d095614442858eff1fae3d9a2a8d7e701be0df41c08f691eca00e407094eb072615442af8f6307b6392c5de8eff0a22253c4a8857312ad157ebf38f6900023f6ca828e0f13de09946a38a6a8aa324944948573124d138e01c84fd12763d9a06fc0df00022caa227c03d1ba102a679680391ba202a431b8f5b1a7e0a046ba40a99ba23da46e280a88887049c7e843fb960a3b5a0b0d79b1d6d037e0b080df06fa00041ff85012016113c319862d077905860008fd106fa37441ff844f0d4e18cc31c8f691d2a02a61d484428073000408781611dfe02a46e88f75034e07840b08eff0072146c7b2408782623bfa01cc039021e452c01c81611dfe021c744915707f500e601c80a907f73dd46e8403982c23bfc01c930f1d12021c054c10f0151088e1598409226d021e0908dd0807300e40b08eff021e18240e640399c96043c0008f5b0072374400c82231ed23a5430d80868447058477f82230002043c01c8dd102423a247ba930f0cea02ec1d28e4b011e0eb40b58e4b1ba200641fd8389070e11b41ec804f0d8a1aec5f8904b1a7d0fee7ad8e4b0a8a3cb469f82952239088e000810f007237447ba8121202e3a22043cdd102c23bfc7ba812104463a247b38087261d0b16047986d009d05d61fa83f31ed632847b34161821e000409180391ba102a60008038814b0f6c210408d8e4e3b5a043c47b1ee900067bc800080631444091910f0e2d00060b080a91eca021c00080a51ba200c472580a1013e3d6c77f8511024602341fd8175058a1c5c7b086bd06ee0654c0043fb87ea0fc47b58f6308ea11e41f49300858b02340188e4b014a374404f8eff024602a47b2851101423d6c0008161010e05d438b91010d82184c30c861b0e9e3dac7b4842121ee0f64958855082eb00140ba8f6b011a11c40188e4b013e3bfc05080a51ba200040b0808708f61d4475b8e95032639520bac0050006023423880a51ba200c4725809f1dfe048c0508f5b00020a7c9b9847b1d6d029e0918023032a2b447d1408d814a37440188e4b013e3bfc09180a91eca02847ad800102c201f48d583970a920eb47b48e950c36325435f878f006e166a018c0a700fa000403d808d1dfe4a6c7ad80a51ba205840548f6502ea2fccc3986c104e60a0413c874f1e5a3d5484a904723fa3dac2a285c700620a0e1f88f6282eb00040528dd100f2043c7ba81211d1211ec84140a780fa000403d808d1dfe4a6c7ad80a51ba205840548f6507b20f6c7b1962915d64c3476b80a7050605d43dd40a7814a37440878f7502423a2405380bb2395029e03c80bb021902360528dd1003200040b080a91eca144438b81230d721af436086c30df21d3c58b8ed7014e0f641ed808c814f05840548f65010e01e49b1804f08423a241f88fde814b029c7ad800102c202a47b2807d075e5cfc1cb92cf08ea3da48e3861b0c763cd204eced7011b4c347b1407187ea4412000c0a91eca3d9c2858000806305840548f65010e3da404e861b24f100362858f6680033d9c000800d1ec600c472580a11eb60a7c14c8f6b1eaa0fa471740319ece00040068f6301523d941f980710d8a1b2c35d874f00623d6c05580a707f63742038cf67000200347b180711ba2029c0528f5b1dfe0a7c14c8f6b1eaa38bc2e383d9203202349b18f2d1d126074a184071801a3d8c0548f6507e60b147ad80ab00e10b160b0829f053200c47b58f550e9238bc35d83d917e20b143d24071801a3d8c03880a91eca0fcc0b080871dfe0fec35b86bd0d821da437c874f0842109c1ec8fdb0962138427184710bbe5fcc7b591c7098a5f1c27bc16f1dad0fee77f801902c21c5a006c0a91eca0fcc0b083fb0e921d1c35d86c3001a3d6c05080ab014e392c77f8dd100321c5a006c16101523d9414f82991ed63d540068e4b07b6023479681ef0ea202746e880a509ee24b477f44f780fa0ebc00b83992016157cb6f409d98022fc2006cf55058605840548f65013a027c6e88eff001a3da474a8c95159a00b43ed8f2d15f23a221fdc16101523d94043842107b6392c0508f5b053e13da000c0a91eca3d9c1f981610002392c04e80a1013e3d6c39a8dd11dfe02a47b28161010e048c028403182c202a47b2808708420f64018405180461d243a286bb00e6000c01740319fb605840548f65010e109c7518e2b0c263dac7b4855725fa5fcc7928cae800302a47b28f6707e60584043804300023adc01281a10e6e1b5c3a2877108420f641ed8f631fb612c423984e0800302a47b28f6707e60584043807d00f6000477f80a5262637447ad8023003201447168ed707f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6640228025000a142401c800100e20e841d783ad075637447b48f6501122fcc03a86b702de1b7477f8e27160a3d9c23881ab081647240428f6b052e4632038c0bb1d6e02f476b8199018202fc05980050a1200e427180f30dc2402437b86bd162e3bfc01d8dd117e60e941d48f651ed20ffc803402980e2392c002800100520fac05341259fa63742014c0010052021e6ef8dd0805301c472581831dfe060476b8191000a142401c816b1eca02640e386fb0e9e1bdc35d8029010e445cc0c8f2d0d561aa404e82ed1d2a0eb4808409d87b20fa41418420810f0e947b24071800a05ac28480711ba2021c77f809d1eca0e94039c08900722fcc03986bd1ece1be4831409d810e3bfc0388dd1000a05ac000809d014d039e7aa8b031eb5029e1d583ff0d5241dc174844a813b006404483d9009e14543638f670df25f1a043c0711ba200640b580050072074c0be8ed7010e3adc05d930f08e2411404e8f65014a01a41ec83db1ec60f5457591c501d102967b283a51ba1027604480230a12145c7e78f671ec6336414b83ff2409021e01c8199010e145c7b38e270dbe1bacc0684b109663f3c7b14087810e3d946e880390d6e0e945f940878072440a03ac1990032022401c83a700d22fcc1ec83db0d6e1b047b186e90e9e603425883d12d660fbc7b58615084d01c60438071000a000402581bb0a3a06241d791d103b6038c0204071800a01c4000816b0a1200e41dc84431fa200ec75b80e31dfe1cb437b86e103b6138c1fd4071811e022c7b28eff03a63f42034cbf30112467a028ccef232d008614b8084800b00141d58020806305041b0400580e23d9400285111dfe039c75b80211eca00142888eff00d200c47b381ab00e200041d6840b00a211c4b6a839f0d4219ac30180a506c101a61d0803900ea01a41fa83f1082610540ba8f6b1ec63d6c1d683af1ed23a546e88c950d721afc36186b10aca0b6c8498e4a800b3d940108071000a039c75b809d075a0ebc7b481751eb63a5430d8a670d4e00dc534409d80623d9c00281ab004200e4000809d08e20eb420591ab2daa19acc128603014b4ad41de409d800a01460188f6703563d94010803900020ebc2058dd1012a021414b84ac800b00841d78f651dfe02640188f6700420e8401c8dd1000a0274725805117e601cc0a086c1036a1d3c4548f6307e2029204ec0990072000402d805d07b20fa47b1804907e210843a487470d761ce438b80353032002479683c3218a0a2496d8f5b2306029c7b040059ba23d9477f80311ece00841d0803902d601cc725800502826092039c099007200645f986b90d7a1b0c37c804f24fa2c5c1ec809c800b05ac6e880311ece3d9401083a10072060476b819122de1bdc37a86bb0dd61c5c002814b09624032018cf6500420e8401c80010a160fcc018816b00e63adc8928dd1012a049477f81972f8e45d437b86fb0d761d3c5f9981908420eb47258f2d07b20bb474a412580e201cc75b80e7817604940744073806205ac7b283f30a1600841d08039034211cc0f18dd100e61b7407380f31dfe001438241e3875e0082018cf6507e6142c010807100623bfc0f18eb701ce1544039c473074200e4039814d875a3da2073c473034200e436e87691c4e138476b84b10dc901ce04a83f30a161adc3a28759006a109c2c984ae80633d941f9850b00420e8403880390132065c0188eb7004a01cc3ef80e71dae0eb41d782cb1c4d01ce0dd8aa280a301c401c80e709ee2252018c1971eca02641f9850b00420e8401c8001224a374401180510f8a108430983d900ba392c021801917e600c435b814d00e501460cb809900721d243a580510d761be45f9803530323e0472582c71e5a43147ad42cb9ba200e4370900921461af414b8bf3006a392c74a826fa18e37120a6c29705960bac7ad40df8b6a1bfc7b4402180e20e241c283d901be3b5c01080eb002a02cc05f80bb1d6e05342938f772dbe19943ba414d833200e47ff839b07325cfc8aa8fa91ec611c404183ef1ece2c1425986df0dd61ce40a683c5065e09c496d402180e20e241c2816900425d7c13742e3a5b6246a137c00101ba010400a807107120e140b4803905c6150429485271b8a07f41378fff22aa4b6c45a42e3818202fc1c483852dbe151c2ad87510736346c7b594f10cce27849a58a6e804301c41c4838501be3b5c0008017241600f40b4847f0e321d447b581e50a6a008438c8f2d00020b8c03f8083055a0ac45d691a91eaa3d845cb833111a64f745f08203143900866e88f2d07b200e47ad8d3f0e3a00843608e4b0e9e0fac84a8f6488ff00040d78f69007a37441d4847f1d2a28dc51d849914725f9c522447f85c6020c1598af281bf01c405e80eb000201c41c48385017a037c0ed8017030205a45ac985908ee11fc5cb92b9209609f446941db817a33fc07440df817a05f407540718072037c7b280710abe076c48b80e30b2d138e2388473072e102c7b341db88da037c7b285731ba2025403884e31d6e157c01c80010a22142c77f8f67081606acb9f8397201611c42cd8ed7160a402435e8bf33032392c79681831b2237640ed459b82fa02f4acf938c8ae701c4000803c8abf00041d2844e89c7037c7b2800109c60e8c1d28f691ba2049c9bd44e381be3d9403891d11ece142c01c891701c6) (q (ReplayFast.packedGroup 6 0x39c7b2412f818a3d940528e4b02d60efc073c07307d24e4a039cdd1012a01ca062c0a51c960efc00083e7018a3d9c073816b2726374403980911dfe146c9cc40e781ce13140528e4b018a04bcb1b90fa825f00040528e4b213a43ec07380a51c9603147b383e707fa0efc0bf96c91dfe065c1e981271ba2024403941278b6e0a5cbc0801704e6096c0f28e591eaa0944b43816e81cf029472583fd263103161f3930c814b001474480a51dfe05dc062800b1ece039c16e8ed681cf029477f80051d1205dc00580b70322049c37a8fcf0dd641c2052c3bf025e02947b381ab0002374400280e71dae130c0a6800b02d63ef40b197c5019204fc27d414d8986145c806813f191d039e0028e8902e60674073412f800a04bc0028e8902f6002a062c3bf014a00147448177025e002a052cdd1011201ca047c00107560f9c2028449308101ce7b18073080a3d8a039c0731eca142c6e883a507e600e40028e89003600bc360874f08420f641e884b124660e14046cdd11eca0e940028e890072006c01786b70dba2f0475b808d0d821d3c28583f300760532046c0051d12069c0d6808d1dfd01ce000807307ca2caa039c3e5000a00047e7923300e60eac571407388820e12034cdd100d23cb401c80010c2618dc21d86291eb634fc7b58093053e1c7435f86b1214a0b6c8ae8e4a80d315141db9012809f002c092800b000a3a2400f803900d21eec1ec80731eb609cc02790770ade150c1d583ff2ed61402027c0010189002e01c819b01e637440058f5b009e3a5493b807384e60a0a027c00b1eb603cc6e8819b0072151405287bb04e609e47ea400b81e6029407981db04e637440cd80051d1201cc05b8ed7016a3adc00580b3009e3d94047801f007200040348bf307b20f6c35d8f63002e4c340f78f671eaa0fcc0f18eff04463f8c7b58f61034645020cdc0f3009e066c0edcdd1007202943dd4073800a3a2400f803900e606740798dd117e61ae436c80db08d21eec139806907b2013ca82819b0716150c0ed8f5b050709e48738f5483b70004bc9419b84e6012c00081db2cd609f2039c039000a3a2400f8f651ec60f6c03980f31ba101ce1d28068809f184c7b2808f000a3a2400f800100e63d8c1ed83f1009e0b1436583a1074a0e8c3a78dd11ed21094897850b2e7e3d9a039c6131eca0014744801f007206740398f670a160fcc162910107b23744043cfdb075e4da2039c19d1eca001400080871dfe14440398dd1075e01040cd813c810f0674000808701cf0014744801f00722fcc03483d91fb64c3425880e71dad076e6e88f2d00723d6c69f9694821b00149118001000a076c1f4838b05063d9402e805f05963d9c28583f31fb63d9c23880051d1200e425884611c1e5b242648b67297e482c0bf8eb71a6e050c08642cb80020fa402f838b00ba4c345759629275227bc12d92fe8507076c1f4805f00ba0ff47e78bfb076e48cc4f7838b25d618b4901844d0a2a49ba0f1c0051d1205dc287807283b7488c91b419d87423ff40ce83a1000a42aa0cec3a100020f9401e80a4833711ec7fe40e7800a3a240b980b70d6e1ae437486c3029600147448173000206740cd8f671ec2101c977929d01cd049e0028e8902da049c0978dd082df00e415982bf1eb6025c7b0412f87724daa093c0051d1206443948f65024e5f1cbe58f66824f06440028e89016e3adc0978dd101221b6c3768127029504be0dd8005027a3f4204bc0972241049e2588fce80e30f641c2402980520e5c2058f672b5a3dac1f780811ffa3d8c1cd8f651ba202540028e890036142401c80010a3a0e94880802f1816185436084731ed21d3c75b855b0aa6108484083d907b6074c02e8e4a80533d946e88095000a3a2400d8509007200041d083ad005e3da435486b70d7a1b0436e86f90e9e00a401d83ef07ea0e7c0428f6b0bee00dc1598f691eb63a5430d8a7c807700042138e2b0c2a3d6c0978f6a805314240028e8900123d9c28e8bc1034e3ada004c0051d1200e40da81ab03623adc77f8ed702da1cb2002c029000a142401c800100e200246e883af008200ec075812708d23adc271816f1eca14742af84ab18161d6427884e90dba1bc41fd416f801237441d780010082049c038802901d600147e68515126d037e0b79268801301c4014800500123d941d586a901d6076c21d838301bd076e1d583ff000a00049b240098012392c00c8071005200142848039074a2fcc360874f03b60f641ed8f63080a3f6ca8281e32202184c1418f6b0c2a3da41d691a901d60e1c1cb8aa90f910a0e28480010ea23da47158f5b0566296c04241e380020fcc1fa8f671ed613a4276912d073d076e01c83a517e61b043a786bd0df21ae4361808900520014284842107e60fd41f88f671ed63d8c9e885651dae3d6c58b81751dfd002601480390002016c02e90fb07d20f647b28f6307e203cc6e88095074a076c3a487470d761ce4c0c802f006a3cb400490c505120f0c74a8751199903ce0008dde80e300a400285090072000405980bb017a3adc76b8025008a06640388e4b00ba43ec7b2807509c603cc373874f089e076e01490fb1eca000402e80050a1202541d2809c80eb0fa47b183f100720e841d783ad1ba23da404a809d0e921d1435d8737006a0a5c13796aa80e302ec75b80bd1dae) (ReplayFast.packedGroup 6 0x2d40798dd100722fcc35b86dd01e900861f58020804714041ff8f69000a3a240798dd10036002477f80731ec6012401c8001034e47441d491371ece0a5c1fb80231ec2068c012833f1eb63a540498ebc804b03e4bb5402387fe03cc0048eff00e600048a492ef253a5dac96d8e950a5a2902006cf69000a3a240798dd10036002477f80731ec600e41f88095074e00bc360874f00463adc0d391d1001a00ea011c03901e637447b483a7000a3a2400d8095005e1adc36e86bb0822002477f800101de5d5c58281a11dae3d9c205973f282204fc043401f80123bfc0398f63000a3a2401c801b012a00bc360874f08420f641ed86e31c95004e207869d2e81002e19a9752801300240098f650a1e02640058e4b0002008c1ec805d02d6017c00f84d1037601cc0028e8900e20e1c2349209030e009475b907500364b12012cbb501865734a7594bf263d008e009800b1c96007c01280232589009600480131eca143c04c80731ec60fdc0cb8049000a3a2401c802502f24592012c0130016392c00f80091eca143c04c80731ec60fdc0cb84d10072000414b80251d6e00b47b5829f054a3d6c7aa804f26fe184c0b584252c5e071a016c40d2b5a021423b966c804b0a5c00080251eb643c4016404f852e004c0058e4b00020a949b78f54805b0014744801300123d94287809900e63d8c1fb84250e921b845e04025800a3a2400f800900263d94287809900e63d8c1fb81970092198c7b58025084a1d24370935f08e256b2012c0131eca186c561401f8742004c0058e4b00123d94287819700e63d8c02480051d1200041d78dd10046007c03a816b00b900861ff936522d5004e0048197000a3a2401c801300423adc027935f0dc2402437b86bd004a0a5c03381c51fa6374401682c71eb618e4a2f40258012008475b804f000a3a2405a8025074201cc7b183f7032e012401c909726e602447ad8fe71ba1013e238925e8043004c7e98dd1009e3b5c0d6802300e63d8c00483f7032e012401c80010a1a0ffc010937c809f374404880051d12006c011801300e63d8c00483f7032e012401c84b31cda2efc84686e90d8e01dc3798297038a0b1c7ad90ff284a09bc139804d1c9500960098009032e0014744850d024a007e00d871721664512009c0051d1205ac0bb90fb1c9500260dd80731ec600147448f6700120fc41fc8f651ed6007c0098dd100361c5c35b86dd0756474475b84e326bd004e0dd8f6700e63d8c00483f11eca00141d98012803f00141d08bf91ba2004e0738fd080133d9c0dd801f1ed600245fc8dd10026002c0938e4a8027007c7b5800917f20492004c01f1ed6004c7b081951ece01cc7b18049000a3a2400080251ba2006c0488717018a1ae435e829d05461b0c37c8f5b277e022c0048e4b0a220a1c87c8f64804b007c7b580131ec23d9c0dd800500020274012809705464efc0da813d1fa200147b381bb009d00967b381bb000a0094027c00b009e392a012c025049d027604c8fd31ec9025e7b3801f1ed6103c0098f61032a01cc7b18049000a3a2401c80010e6e1bcc04b816d1dae06c404282b31eb60ddc0e48511007a0ee47b24097832a01cc7b180490e6e1bcc01c9165012e45bc2848f5b1eca0ee450b408b832a0014744803902ee002c8f3809704e62ffc7ad401f80263d840ca80731ec601240028e8905560274725801f0116002c0538125018b008c06240a7800a3a2404e8e4b02ee022c0098f61055606547b380731ec601241d080a71ba2008c85186db23a23ada053c3a1013a392c00580051ece06ec00080412f9604f204ecf670376027405381271ba1029e00083a51eca43ec1f580a7165502760098f61055606540398f6300920014744809d1ba2008c00d8091018b418438b409d9ece06ec002804f875e0432009c09d024a3d9c0db8001013a10049398f5500e63d8c02480051d1200e4048801317f23dac92f97cb054a11c49968eb6802702440028e8900363d9c0db8001013a10049398f550e2e1ae436180131c9605dc0268b0304e609f47ad804f056243bc7b440138d721b6435b870f000a3a2400d81b7000210049398f5500e63d8c01c90f921f6460c893827302d63dac96d82970372094c00980d8813b3d9c0398f63000a3a2401c80011eca002c04c85111c96460c7b580c51ba2006c1d2871722021adc36086190e1e1d3c7ad809d00be4a8c17682731eaa3cb40f481b8818b3d947b3800b1c9606ec09385110002460c7b581b708160314042829705623d6c75186190e9a1dbc2f283af22f9049e00283a1021b4c74073d1d10279031603980011ff206dc93992da80170014744817700150296000861b0c2a3d6c10e8f6a811f12c41eb408780fe3d946e88095004600040438f61033e023c0ba91191d323d52047cf691eca00e47ad8e950c365e1445b40879ed23d9401c82bf253a3dac31d8e950c2a22da039c005014a392c03983e9010d01ce0628f67014a392c1df8073011e3d92062c0a51c960fa47988407018a029472580050002043402f962900ba11bc0c3838b097206ac28c92eb0bfe1412062c0a51c9603147b3840709864c62062c0c51eca029472583bf000a3a2401c850b00e604bc073817f1dfe065c04c81c70dee1b845e08eb7035a030c1f484050002021409383d281cf029472583bf018a))) (q (ReplayFast.packedGroup 6 0x48c41a088d50d2646fa038c2d5114501a632d87850a9d007e00f8a7880c337dc11c8f8a80bf0d64824403985ca0864027952d00be00e41a780611ae60eb47a1406185a20b3c4ff405f809e54b4b0a821905ca3a3402f806900e216bc6b9807306922a44246806080e72a1455d88d11302123481f8ab680e30b545428abb13021234468903f242501a602f96152a5a013c746821905ca0cb479d82d5117a129c55d405f809e54b481c961500be0d243529405158d017e02f82192c2a40e40278e8d21722a1454a8a8b142235cc243806187262a3202fc2192c2a54b481c804f1d1a017c0308a85142201a46b9406186922604352903f21ae4a3a02fc2e5065a3cec16a88bd150a12543208da72425013ea968935009e0b54746404f80be54b481c9615007201840278e8d040a01c46b2865b0cb22a5413f957303964a0c352821280e3585401c952d2072017c0308e8d009e01c47d386a504fe4304ada96470bba1f1c2ea89f514c61c342969835043609241c983a516b901c681c8e8d040a5854a968061083e106c5ae8a8906fa053a030c3491269017e49a83491d1a0184b0a903900be40e41029615091a121c7d38a8b00d3079cab94061ac2a40e42488b5c80bf1254888404f940a0814546403b9192239410188b080732434b0a402f805e00a45f186751af608447bc8e75200500be0178527115600a2017c02903da4bca014c0290e22544401791cd0212482a017c02f00521c442959511075e00e46df96ff149900e601495110e221944532800906fe03ec5dc803b075e480c01c86ab005e192c329920b02121404194838f2e824a742f885e11abe013c0db85e8809f0ac41b891152d16262a01dc37f01f60024a4f80398d4600a2017c37f01f60024667402980120dfc07d80292c2900b6016802f1c0e08fc7a9402f848a09046e6402d9f2237b41218f44805300241bf80fb24060ebca598547002e147c329852717720184014804b005a0a3c8ac80a118e200bc6e282eb065a0ac49b0402f94f629f45258a610bae48542dd402d809609341438dbf14f629f452595f70f361d0c1f083e3077e298420d91d314d100a6a5985470a4e018407d9203052a0a4c8ef82ad199e37142d98a6f1fc20cb40c28cc4804b386479340218a865b5a00fc5dd0bb229ca00dc13501d10026333801b003e385c92284610186008400480168043030ca5f90030421007e00d8393071e199c35086a70d52007c010848108c635ec847402188ee199cbf38109060a482c32b401f8a520dfc78e401b803611d433385432e21006e23a847b07260e3c33386a10d5200249018cf906fe194c00f80210036140a010c275002e057c9ed401f871e5cec0068503036206ac6b68016801b0eb435097e708f211d423d83930816003400f837f0702008c0048cf90042005c32988c70f420ca403f98128047150cbf540218012480cb9d401f801a0eb435086a708f211d423d83af0726102c268916d003e03841be94eb23264ae47bc8dd5065254140db87a12d2e596c79490d51b7e008438f8dc2804327ec4f989f7139e27c200fc00d0d421a9c23c847508f60e4c205838b2ce6005c05f96df205a2294463801b8f4201fcc34400d875a1a84353847908ea11ec1d583af072611bc9f381b1232a5904b4b898f200636bc004838b2dde0fb41728d291b7e362445d88a6801314ac67c400580f60accc214001800200e40028e8900e63d8c0048eff01e6374400d800d07420eac1d68f65012a00bc35c86d9003e0f641ed8e4b00be1b8c0b58b191dae02dc06d84690716008ca598f67131e0082011c00d07563d940398f63003e0f6c72583d900123bfc58c8ed701e6374404a84b3011900860048eff003e0f6400683ab1eca01cc7b183db1c961b8c01c80f31ba20e840028e890036025401786b90db205ac58c8ed7016e036c360874f075a3da41f880010356102c28c80850076403414b848302c1007e01c80f31ba200341d080051d12006c1d58f65012a00bc360874f00e63d8c1f883ad1ed2002477f84210846142c7b381ab014900360028e8901e6374400d80091dfe00e4006847124be0e5cad68f6501060fbc2058f6b1ece142c88086130c323f847ad400d8052009401180211eca01cc7b1800d0ea23dac1fc80f31ba200e41d2802d1ece142c6458917003e40fc038402d80423d940798dd1074a00a40128005007211ec23a813f122211bc0384029804a03cc6e880211eca02540398f63001a1d447b583f9000a3a2400d80091dfe00e400083d9074a00bc360874f191a10847ad850b1ece06ac23d840b2e7e04fc88c91e305c500960108f6501e637441d28c0a8047008c010807307da001428480211eca01cc7b1800d0ea23dac1fc80091dfe3a24012816b02fe146476b876b1ecd009628480f31ba20e9400f40238a1203cc6e880211eca01cc7b1800d0ea23dac1fc80051d12006c01c80230c264402011c023004200343a88f6b01e6001401492230d521a941ca81af071a3ea407d8a6e804700343a88f6b00e600141cb91a923a6488c35486a500e206bc1c680fb264654446728ce880430034079800107fe00848b580690895008600080211c96140492f83ff001a002477f800507b2488c0d7900101e6168c054400d81e637440008f69001a3d940118eb70042392c1d480051d12) (q (ReplayFast.packedGroup 6 0x1cc038808d11c901c6038809911d501c6039808700e61a940388b7280e701cc476807702de01ce0ca80a50cce01cc22d809911d623bc0b988db083602d4472838111b2170c473865f0da6134426a848111c23ffc359417380e6029404c88eb11de0df41c188d911ca107c05a40a580e6026447580a50d52238c20f841b11b20df446d40a580e602944728381032d029604c88eb11de029448a88e6814b02942d38196814b026447588a30b1223bc46f866100e6199435497ff204a1754b5382b50a5a15b42e681f5234101de03a88e500e6026403888ea80e70294472807511da1aa405288e500e6236c04c88eb11de238c20d891511ce01dc47840a582e633cc0528e0482e7228c04c88eb11ae0b54477817311da05d4b22417380120672039c07302e6275c4764173833a01ce04c88eb11de05bc0bd817306fe239445186a911c6235c03988e109aa2a5c0c84173914605ec0b7809911d60024472858902e505ee870816e82e723bc04c88eb056a05cc45c8e9b02f505ce477809911d640c445140098b5a00220b7c3d911da01d4472816f02e50676354819c82f31a9c13d409982f2236404c84a30d56238a0bcc6a711da01d447286ab02f1067e196802e833b23748b188de833714842b890290efa1e1a0cbc6a92be2238a0cac6a911c502d629a86830c26065405a8386832b4cc40c8c39311cd02d629a86830c260df446c85872662270447382b51982573447840a58d5223b2046c075010f1a8447640758cee01d4052808d11dd01d604388ef00ea460447840878cee01d404388f0811b1a84476808d11ce1a9446b88e316e657844789283237d029647680978cb20362046c2b50a4623b446b950b0f821efc3ca8fbf012e23bc2f0808c812f0ad429180370cb63f2c1008075014a41b4a8c87ac810f23b446b808726ce239a043c26111da176cc1988eb0baa161404b4077810e01dc4754087914623942c488d705aa021c15a85d90c3e4b043d54087914623942c488d705aa184c0438ddb0c3e238c2ea86a90169021e3d587a90efa3efc9318261010e1ee429b407780ee236404c88e507b2196424e80d911ba176c25d82190a6501de2d28077013106168c0953f2aba0ad2038c07102f746fc46b407180e20e0446c417987022dca0bbd2c9056905d62ee88e707260e0446f848711b901c60ba87c70d6a01c20bac591074236cc35290c111dd01c646d84190b22189403888d682e70e0c679417182d201d20b7c37f11b505b60f8933482cb11741c24163846e36020b0ce491c9e08d46c3415d85e21cc20a7c2b50bc22f1a0a6d473111904be131941680631aac018871b2ae5049e13f8a711616080c5d9403ba22200ea058c32126c20cb2018c6a30162049c018812f00b21a9c7bc833706aa13440a68037290905369a09484827b0c6c2aa412f81624fcc266865530525af2058c3c90062130c0589115036e4c82058c0b10062130c0979023002d04bea20828e816304bc1e680311bc60f2426186a7002a0be4c25977b067a49cc88a8057087e0a5435186ab027a05c4bbb86750212360c0588543158a5dc479e953c827b1aac17c86a303ba5b54a7297770cea150c5628393071104be01883c9098605a402c914d0356445481a40318eda507ca8786a7278e132c26392090ca2195423086ab024e015cc278017273204bc31a828b2ffa0c1c38c8319075e00c2097d3c70996613c0b283552a1e005c90486a30d4e0a3c107812f07120eb431d85d5290a4124a38412f898e1aac23092090d4e10dc3ba412782ba0fb4bb69391085d04960ac85d90e2a5a3c12683bf021b432419e40f9a72e005a062c6771c1603ea05bcb45014f02dc06280a7056a14a4a9681671b8203e455e83d081f354b40539181056903d61bf80fa814f029c63b80b717320314a9686a5178a0bc401b90c105822e2c3df8fbf0f821e54ae09459176e05a42938f7701e752fc07d40b7a8b22d1405b8ba5014e2decb3b8ec281cf083cc24801681b705a4815934e818b029c5bd8ec3175e031479a8393176e542c5d78c97018a3cd41c98bb70a424be2062c0a7093a2dea05bcc6b014f51640538ba5016e2e2c81f84a711d502de053848d1749029e05380c5175e02dc7548cbf2c7651640f389f901b102de05b87b7016e03145d786a5178a196406c92811981036693f82b4818b02dc05380fb0a4e031491186711fd502de05380b701f603141c08b5b095223ac6ec820f2a5903161c0963a816f2edc9b38bae816b5ee401c40a7814e516486f837d2c75029e0538bc5006e196415a83831f922eba053c0a70d4a31da054c1692a59029e3528ba50d422f0c284837d242d029635188ea813b02f40c080e481331a9c476409791da3f04043c35506b25ea446a407780ee0ad4043951111ca00dc351953911dd02364fe805f0b7a0d5446a808b849a4952043c077056a080404388e50a4609ac35188ee810f19dc01b832d114619cc46b85270d4623bc86087c70f7e1c347df80870baa27f402f835511aa4ed45aa82f103da3eba043c527040219cc795856d0422086cb8e94bf048e118c161925f0c7501de2f596eb14ee1a8c03b81ef010e005c10885db25d60a1431d83e51f9e409c2328be8810f01dc10c85db11e101de33b832d1146235ca8888e50b1a3d2488885db137d01d693188d680e7) (ReplayFast.packedGroup 6 0x36412e953f25b902d603a803706a20d0c1a48bcf189226e481e8fb91f920974a9f90d6810f123432e805f069249fc63140779aba12346824075816a01d41548361010e02d401b807707060e041ca892106d2248c8609285255d05ceaf9834f2b8501de03a836112c201dc0c28d0515ca12540b9436180ea02d435282a98cee33ecaf38175069e0d44461972f112501d603a8087856a0d244848495189101d6043852300ee00dca9c8075171e0d241b04075892a197403a894d0cf23f2c22c8708810f1a941d395e70cee021c15443a7806e54e42794361921e125462740b5adc6275a03bc0770cee0d843528939076e00dc1de90c10f7e3efc32c86772c8e49041b98afa80ef0edc1d3867724664a9c05e8077123e0e5435284a91242196493f893f02ea52fc05a88be80ef48cc1d392a7017a03941c083b9074e4a9c0ac8bf7092a01da1dcd233074e4a9c05e845d076e00dc9788f5f0f021f1c1dc80e52bce056415443b98d4a5b121dbc3a7128224cc85386a5072a0e041dc83b712ce12546a043b99a7212544ae43b7a4664a9c05e845d006e43047af87c10efa28040ac82b506864cfc60143a7874e00dc33b83b906fa247c35283b6877319dc1b089130d4a24e41dc837f125d0ee61dc867706c200dc86087c7111644c41dec6ab12d10ee632c803721821f1c35a83b91f9224ba1dcc67706c22bec355816912863c6c56f43b786fa0e0c1ca89212a7224fa1d3c933214e0df41ca43a3a57a43021cad74b092a302a1b4c6ab12390d6e9f89668867f16145dc4331a0f2364a167c2cf05aa2b0218dcf3f1eba08dc98843199dee36dc1218f0e85c73cdc4448d6285bb0da419b42db918a3cd4167965285a30b4416d8efd04823c0a16dc23704663c3a168cef71dea08ec77d42cb912223f2163c34900bd0b1629485cd254232bc927410d82b20432155d4a91761076600a919b071106760ce817f03b10a9601b867885470b546ed4297852e01c214fd18115790a5e10380a485070b540ff427f894a127c12a40a5814a01c213ec35113fd069612e812f05d60a3a0cec1a5033905c60b889b481b7015406d427985ea44ca082c4070209091e326824684eb15ec81d405580aa1a4a137c0b7178500ce2fd803284c70e0465b425187061c92127c3bb23ad09261819314848f032c6fd42238692468a102c32d00725d6c0e9903f134a1a941c192388407149ca599328830b00dc86040f9869228a2079d4c100bd025e29292cc80bf282402f8b9f04060ad404b8ba501f22cf42c4818480bf2cf4079820301f2025c5d282b51752267402f8ba12772282416a81ff174e167c11180091af631c4102422380be2e8404b8ba504060ad459e8a0905aa03cc5d481ff174e167c33285270bb203e45b28b532656111c2ca8f8f1f5a296c88580050c19081610182b501f22d945c883c101e62ea404b8ba51706332c92b92c881e71a8402f8ba10cd6080c15a8097174a03e45b28b3d27722e9c01b8185173e149c07d80f3141208043e382d50e1a1ad412386250c3e086c99585d52c55080e59e899d298e03e45b28203173e017c5d0852d2772025c5d28b3d1076059c2ea83bf1412162416a861f273a1eac100873f2aca1a6a101cb3d27724f0c0d740f9941203e404b8ba50b2a16245a9837f173d03e6a638203049e2e7c59e899d2a7e56940aa80f884072ea459e8097174a4ee410182b5133a05a474d8b9e8407080c2ea8097174a2cf49dc899d02d22c9c5cf8a0904020b549ce420380be2e849dc97b9298d025e9dc805f1742025c2ed94c6812f025c35393dd0d4e2cf41018b9f0d4608144ce42038d4e2e9c02f8ba1167a12ec4ce409784062e7c3518ba90d4e025c5d3420380be2e8410183931705080e1c08255090e088a02fc05f04062e9c504857d0d4e2e92101c581141106be1a081b480bf15240d78249174e57b43e0879517522cf402f82b504a241242ea94c727720bc441d921d0ca2192c4ce8155215d017e29285e10b7a017c7e0824d2ad606d20d7c2491752152459e86a7174a080cb669413036a094417882b52b821e543d58373035d080e3eb86b504921a9c5d28549167a080c15a8949035d080e5d48b3d04a2080a129c77d205109469dc83552f520d6a124c2490d462e92127d3b902d2502a124c6a1174e531c1248b9f0cb62cf49dc8a0905aa41b421882b50baa3842124c6a126ce2e9a111c6a7174d087627e8ccb1e81084e3508d2e840b0e0413d40f38a4e00dc33b86790cba2e0cb6b80f306fe3792101c9c9141106165b28203030a2672101c5d917521a842db8ba7133a080c5c1865d01b1080e2eb8ba1072636ca0c2c34b25e22a443bd90dd0f262e44a638185024a2ea20f8c2df272104ae073812a83d32c5453f41e3859e0b4451a41db928a0c2455641c9917a22820e3c267159107168d78e30815f442c52d80af28be4464a0b41b985aa36720dacb2506922f4a0d8c5dd0af256d20d7d2b70c3d06861968cc8833b05fc8bb4197a3ba26420cac4330c0105de5cd8177171906462ff910882ef05dc5b5417bb07e01c20bac38301f501de03b807082e70bc4160894a82e300c47fd416f8f723f2a05ac34f00e102961a488a681330d24482408d869201c2043c32d039d01de1a188f680e301c446b807711da01d44728171237d01de350807280e3)))) (q (q (ReplayFast.packedGroup 6 0x108619a9338881f104c2078415907e0d2440a4413808a0124021888710e2219c1ef91ff21b5103e024804307be0fa439e875f10c50f3e1e786a1232a103c26293330cd2400a207c0591fb5101e1f88828880b0d2440c43f7835e20d21e7c3f70d4246543538059080a0a3c1e7933322160f421e7c05300b2042c72c8153079e44b47ee440582fe097c2e480171f8a0324abe43f78d421a9c02c840707ea10141fb4407906a0d040da840582b20f52200c3f507ef0fdc1fdc83f07f30d0441343f787ee20941a0883c87ef0fa44e143f5809220a442a885710a64bb4427815907e30d0440e43ef90922134422884b1e6a0fa60248043008e489c1ef43e78ab25bfa1f1c45f08ba042c00b43db86862cda1e2c34316710ef61a48b6286c3126402f431986320d841de903f069e017c253807087870d2463243bd84e60d3ca49805e86c309cc6d4431984e655ca158c34d0fc5098eb6f801684133c7c9a341cda2da0a3a0decec7023637c20d0d0e90529042e298810a830308540f9810b84be5ad2058c0172b9a60a2010c6750042116c80181610429008600680b1207e0684058810308b60df4010846e8163003433a845b244606f4070801701621a9495c953f01e652f425388f0816306f422d922301c219d400b9057001a3de433a9691037a116c91180e1002e00347bc867502164ae433a80b126ba0cf40c08292837b039491141a5840e3d3a010cf7908b64144b9f845b25ee3d7c3b98020834314cca42400d801a05867bc845b11ea098a006cf790cea116c006810306560c9482b8dd8801b1a9c0b0845b0cea488c8b68f7901ca53ac95c90ed070e4bdc0fc86a9051e0a4c33f80a1230e28fc6d081a5001a03cc2f496ba82c33de433a92f72446116c07280e10d42005c0f992b903f2073414782932f560ac404e810b2315039601080e481a331fc6438c5b2ae902467bc92231b920384010404f81a239e2010c04f01221aa41c9802101bf042417a80150cea0684bef4091809e005401080911e1a03b2048c0910376013c0848675075a0ebc23183930902134401080ed06fa0e04299889700ae1a9c35088890796227c2c489cf00b62262048c04f021219d41d683af0756118c2408021017a03b41c081090cea00541c7846307260bd40ee96d7205e02440db974703423a1c35386a121ee3cdc89d8d630b920cf486a409183ba5b5c33a810908c60e4c00a82f5065248a4578832d2f3e4afc3538d63051e3cdc18c8a5f039208246cf4057837a2272027c04f004203b402b89e705ea49b41c34057802a0e0c10a404f8042013c1c48387007e042433a8bed00ae00546cc840b08c602f417a900508fa0ca40db80df01220ac46df832d0d4e0294354836100b50246084867505ea118c5f6847d0652471c802803f00ae02140488dbf260e029402d86ff0d520d8206fc5f321c50246238860901420cb435486a70d420dc4197836100b602940488e8702c23ad406f8ed486c30d8479b88c50b0e25da1b0ce87112e16241e5409180e2029410388971d0d016e6de836080af118c17a847d17c5013e010810905ea19d407683831c363e92010c015193a0f140278021002a0854027c1090cea0eb4af483af0756118c1c78481002a0e4c0278c9d021e02f41de813300520e2c02b82312f3e4afc03d82af00b618ec14a803880af0f6401483a102120bd405980150cea11c405881b707c600e453582731d6a3bec6e5805703260244c3982b12252058472a404f802a327405e846305ea19d410083c3065636641e2839307560eb4014838b07b602c41f1804f205e48749ed4057852a53dc02b927287c7102c23186ab0d461e84bf78a0a87b7080400a82312f3e4afc03d82af0c76016c14a804e878b118c17a838924ce279a1e1c201077b0bd45f18015193a19d46cc840b2faa5d241c98f50876f150cc1143a782d24f6a0cfc6a11ef20e9c1db854314a2067a1dbc6a106fe0e9c07d83b6877361340fe43b7a90a5854a5e933924a90e9e1b383a72dae1a8494a837f01f652f21d3c5430a8200a20cfc545033d0e8e1d185770afa257a1d1c95b0b12258a0b1c3ad22e505860b081631afe08f472041638486058a1cac23713b90da6076914b0262564a1b0cdad02463ab202dc28f00b50bfe10382ff0e421c8c3c0846a86b709fc658849b19250d4e00a902d288d0aa680a80e8828f15c42ba8f34825f051c352807506a6051c154849103ce0d6ca388b3103a640f4071975b2086054405a9253070e466c0978fc320b6556a0f3d57303ce599a1adc35300ea0d6c1b4817486b701d41a9814706b640f4355975b0caa00dc32e867906c20ad41a48f4d219d0d8601b865d0cf249fc1d18ae5058235321adc35b17ad0aa61b08659254a0aa493f8d04855301d41a992a5028e00dc355817516820e8c1548369841e466a1b0d707189d0d6e0a386a528b6051c01b94711fda1aaca2c435386a60d6c1b08351069226e21b0c35306b626641a68b3886b7121c9fc835386a6051c03a86ab006e0d6c15a889b074602da1adc353028e1aac03a803706c20d6c1a48eae86c30d2475d435b87460d244ed43538d4a051e03b814685530d4c1a78986816b117ca5f8174810f59a4251835a80ef02d4043838100ed02d65968ca2810f423c03a810f010e02d459c834d06822664590903d1f72) (q (ReplayFast.packedGroup 6 0x4f2c441409d80222044007804710fa1eb4351887e8023000c3e082b10022055c123809d2b4a0ac4178926708a61d84022804901e2134426084bd035d047612e8fb881e30bc493387950ec21a94a4585d5023a05641dc8fb901e104769038812813b003c33b88f1023a499c1968ecf27da027208ec00f056219bc33b804905e60bd408e93ed1966359c352807f055a50a434f832d0cda0ddc27a9018823b003c33b832d013b011402180471db6394c0ce809d1e0a3a3c8a5811d1bb9091e293866f008a010c023836706da23c41239267227a0c541808e531db6067404e914b2675091e1b6836f06ce09b41f78461048d09b60078677008a011c0ba8ad5210a0cb476d4247825e003a008c00f002204ba113c349056108361a982b081e30ac4035c349079d004635283931bc2003c15886772de9000e00782b10cee0a9432d812f10221a94008800305e20e4c035926d2de901ae158800f30de128c43940118cee0e4c3e68c1909de2462001c00f054a196c408824700062b24008806b00db003c01b8049008e40643e88f7e80d7003c152865b0cba012402380f1176a406475f806b1ead004600782a50cb6204433780450092011c03f836d045e0c8c80c8edc800719bc9f68003002201fc1b6832280232ed49f6827119660054bb0832880074fb4123800f054a196c1f8826d203209cc008800300da01140248e391da63b6414382271dca1c0c119820c87e3003c152865b102204bc32e804500920db430291f120323b64035847b1d49091e337824703de4fb4bb190852ea60a2403f8323203238e2123c00f054a196c40880370092011c07890191efe154c2ab82472e3903c602280490086011c71a80f11db90f86024804307c10fbe3b0804500920f3c1f8834307dd0fc63b0881f06860f3a1f7d1f310410f3e0228049079d0f5e34494130baa60cc40842c584c20a7c16243cf901247cc40642b1900a3edc15883ee86f3003c024804723ee0612158c2b1107e003c024804707ae1f043df87951f7e0fc4421921b107a0f3cbd483552092504c1bc43f187ae1f043ca8761056220fc007804500920f3c17891812a7e446c41e8a3d04ba20cc8fc881123e620e44168fb924cd0f5e0078037030a19e4421865d105e1a940108835093220b2158c6ab106a0f5c3f283f1001e0ac43ee8499025e40fc41643f1906a0f5c3f2800f06321fe4402834310360bc43518c052402210c419835509aa2552158c4a7001f003c15883ef8fca0f5e1a888048563003c1a482b086f32654408400f801e205c00783491081003e354800e86ef3e4c78983771f0503de06a8254801f003c07b835386963edc3f940f7801e3edc40240638cca5082007c36b06a603dc1bc86a10d4e0fc403192e5001d018e35086a707e2011402180470102054471a826107ad003e07b835306f21a8435383f1008a010c023800f1c6a45340c58261008a010c71b83d702665b62007c37901ee05ac031800f0086011c1fa833525be396c1f78e53115e0c2471d89a31c510fd6c26972c87e305a40248043008e0fb472b8e392136097412c81510016100c3ab8e651cd63f647338685110e2214426888123f2148c2c3923c87df010c023832b1ca50de61bc80f71c72012402180470842395a1bcc35301ee0f5434d810b278608521a9c0f706d630140ac8e39008a011c0218e3504ba09641a98159008a011c0218e3504ba5cea1a9c15903121a840b483c9292a0de41f796d50cce005c1c4839306a50fbe91596c901d10de6010837887d30a440748da486f306249c781ab22f10dae9dd88050682200a07bc6a101ed0d5e1bc82d8858f487413082f906760dac0c840f78d4e03da0d7c3491019055e1a4880e81ef055c02c81af06ae0b1c07b83f70092010c1f7873d07e90b1e022804910f621c442b841323f6008439e943310b903de0ab81af06ae014c02c80f7058e20d207bc045008e0fa490e8be504c2194c17c8bef1bde3b7c19d80f723063b342878ee087d301241f4884f25da214a1abc045009221dc443886f07f6483c3b287670f321f641789321067a48741aa828919ee3824bfd8810835f055c0d7805908020fc441f83f902ae01641ab43f180b20114024804706ae0f3c20383f11dde3b7c7768289050e0adc90696f901021a3c1e943f188360fc2203c059080e106c42b83591039101e0228049008e3bbc76f828717be3b9c77986171dd219fc778440197de470cbba43cf90360d0c4024357980a31c405841af82ae01640d783f7180a5404bf28f312afd06be41a84cd08ca02c40d741578d421a9c1e7835702b20fdc0a98157080e056402c8400880f014c8e585cb0ba2097c9df933286af1a9c35080590092010c1ab83f707de1cf41fd83f587be101a1f7c3ef10660d0441043ef8ebe0114024920f13850d5e1e786a70d4201640248155084a103c26884fd00420d5c1fa842707d2220c42d84972aea0fbc1c9881087d30114024804307be0fa439e975d10d9109e02280490086221c438885d07be47fc9484357808a214443a887710f60d5c4344425a396059a207c3cf0d4e1a840228049008e103c43a887710f621a490d85d90f3642f43b3885f23e6108e0108254881f0164022804900860fd420780210846221c438885d07be47fc8f94423884621b41f4886e8847012402384d51efa) (ReplayFast.packedGroup 6 0xdfc0738bcd090e2f3a128c34900cb01941c08065070609441a58b3909222cca128c2ff04a22e3c2488b5e84a30dbc180825105690dbe5468491150d094612880648603019418080b702ea003c3e386b5006e0dbc1bbc20f1a010dbe54492af150d0c063558ca285ff1a9465141d798662c72032ccef00ca16845a64065969a1a940eb83550a4e19cc01b8065060e15b42ea8fc11135075e35281d72aaa075c18082fe86430cb40324301aae64d3c0e542ff8d5602dc00787bf1f7e1f043b0955905fe57ca0ebc00f0f821a940eb889b0d5602dc3df8fbf0ec20c045a685270b4235ecb8e80cb2642275c4d681d3264d0c0617f848716e10bfe26d95b72712407c7da41d783ae03ec10785270ce63de478840dbaae6036c0e542a5940e0a0c15a83412f522c8a0ebc37f1699003e17f82a50cba003c09781d7033d0bfe0cf800f025e0a9432e834f06920d0c150cab723022f3a0ebcb392be60d048c08b20833f003c01b90c1054a19745c7834921ad003e01b82a50cb643040078021033e1a94498800f033e1a9401b90c100422a0c941898c833f003c01080372182067c17f81d7033e003c01080372182128c1c9830083af067c0078021006e0a9432d90c10641067e00782a1033e00840eb8f332ccd075e007802103ad0a86007802105420dae33b8038801f0dac007836d87262792007c6a5001d0dae00786a5001e0a9432d84e526aa2bd21a9c4a304a9003e152865b006e43040078c7b06920d4a007c03721820e4c0079681093a574a1a9c0372bd90c8e3958138845f0bc41b1822f26c10a8635586a3006e0a8409782a50cb619748608ca715b213cc69e85a50bd63262150c6a30542008401b82a50cb6430417f84a306020e4c190c319161d0c0618c8ad685ff0c6458342a1806e0a9432d90c10cee326c1c989ca83d312844784003800613620bdc0032a8505b600190648273000c36a4095a67604e40bd406580ca16843398527006e3fcc6da83af1ef2499c17f94bf2c29019600183010b42149c3398549072615a40008ba3004e0194901838107560ebca5f971d21ce3e6c6fa816d215a3dec04a84bf098a0a849858f9f21ea3baa032c5a1060219cc2938569174635ec2d08549075e37d41d083010ad200040f483ab1f3602540328f4907023fcc1c9852706421aac90f842914ba47f474a8f7b218e4c2c73190870d6e2fca190cff305ca23cc7c4430183d216843398f2b075e149c2d08ff32e3a005c17fc0c72dbe0e7409f817a83d3168401781e90baa149c33983910ad22e8c0978bfd0bfa0e047bc8d7b27164dc4a9d832122a242b425f91a506aa152c8248ad883d3149c2d0837f0ce63cac09792191ef23c447ed41e383d2078c56382d513f501d6187807502f50bd6b008b68859b081c17f86450c8e1e0c29e42b1b0662ee2136c68304d90ab6a568b9284e30b3462c426d8d422bba123d49905690836a5c8b22835f52ac5cc407795de083412386a5035e09b4138807723020d245e8407786921264618802100ed09c6aa581ae84db0d0c0d7424795de1a84a4d422786fe0f42106caef041a0d3c0d7420d95de55c40d7c6a1173606bcaac8499091a2dc40108b80835f1a9402f419d92fa19ea0c2d64f13da2ae2078c3a123d102761c986a71d821a842308009013a03c40ab8bcd09a248449fc40f181e20d541a48b1f269e4fe20abcc35187e2a5c61b40f1869236545bf409d86820f6a036c1551b0501ae91d946280af525c318404fa46a588a024c16925be4e6c876404786fe1aac193404581da077402b804e80874bec96340118afa592a007d6c716bd000e021800f00221f04152865d0d4a089c02f84990005010e00780110f82010c158400380062024048880a80230dac10680110006003c1589181008706142024011841a0dac11380110f7e3efc007804300be0084246880a8087000c130800f0cee008435586a5101609bc40c865d07ae0d54bd440118022010c02387610562011403580030eda0daa022c049008a1d848f98003109e201c1a18351103a30143f340478562011c158834b0ff61fcc02480450ec247cc3ff800306860d443fa80550fc1011e1a587fc80871cfc1f0401185620d2440440038006003c01b801129ba47e2001c003002332b415840038006003c0228049008600443cb879b0f861d0c3b38185054a220431f865b025e20440368857008e3f1c443887107be22b443d406d801e0dfc1c1884d093a2172008c003056200441bc840480230ac40018011102201b420a8157008f003c01b80490086011c29395110b3a487c078809d07aa3dfc734828923f903c600780370092011c8428f7f1c7a533c813409d8a4e1674a88800f0ce600dc024804705e23c444da81ef1efd01b60078003002220443398045009201b443f88870a4e06143e0876107f60bc4933809d10de47cc917885b24da219204ec00f08c21114432848710b501b60078003002220440248047013a147c31e82a50f821d84078806d0baa16fa078c2b1008a01244408341104600c443591f3245e2164ac18860813b012402385c080db19cc29395110b3a487c2b68f2b1ef20edc92f8f1100da327c31d40118092011c9e54003813a004440880030f821e5439f800f0562011c078834b0f5a20043528875069a47ec3f4816910a503c63518049008e))) (q (ReplayFast.packedGroup 6 0x287c1cd4013808e002ca5982f121124d84c11820300260d8c08180471c360e3c0148433155e18ea005c0472966002cc11865100ba52fc084905080bb002c02380292966608c29389e72415002e023805d014601140058673143d002e051805d283e1a8c063836505e2011c2a394b30d5652fc068800b067a055406580c3017a55fc70a8075025e025203ac2e12e2628c4148400b808e151ca5f836306ca0bc4a5986ab0512002c353827b21960e147dc83151c2a0334955803f03ba01d2063c2f1008e028c02e8547283e52cc990833704b20a24a5f80bd02b6432c7f48384808b011ca598ee3008e151c79e94b30d560bc4339806524ce340429780172dbe032c063816906720c1c353813f0089053ea8780168147028c02e814f0d4e011c2a395cd1c26055419e828904b21aac0bc96fb26ed05e61c88b010641053e023805d0a8e1aac0518e132b9a055419e82890312062c06e96d9073d028e35380a281a3057c26740a3870209fa02ec64b00ba028c29386510ca60cdc12c8555309e0572051c65300ba0ce4351817880bb028c35380d10c5e0174174812f29090176328807d008e52cc355837f1c26150c14782950016017413c935281a31a8c328941f098e1a9c05180810ca6149c023839b07fe0dfc709863b01a24cf40aa94850276003a068c5270a3e1aac07d8bb90d9e03441a4949b293e0ad45b5814f1c1a2e32051c6530a4e1a8c023870106ca445431d91af0146150c14a42d39e1236e2023c545008d025601e81df012904ee3df8fbf0f821e5460b94712b82516a023c2d3065e0dbc0b486ab0a820e0c12795cd06ee011c07680eb01824fa405d83391c2a0502023c2d3070616a402386ab05a605a4197836f2b9a0ddc127803106f251f409d43798d560b4c0b4832f06de57341bb824f2e2a02c21bbcea7234e50448de81de86df0b846ab432f874e0b4e2d480fb290a16ac2d482e884ff1aaca0d426bb09235ea0cfcc4706922e1a0bcc1551c2605e20abc34900d102d6128852730460192034c069186e597404e8c3d016a055c293806501f62cdc107834326522f320abc26b187602d460e809d187a003c3e386b50f821e5401b965d00d230dc61a93f90136095431885d5166e0d0c5e681572f7230fc61c953f2236093427391f481372cdc1358c3b013a30f400787c70d6a00dc4158343285a1a9461f81572b6a18748249415053a026c1f981a30645055eb2e8069186e09ac61d85d50bb20dda05ad65d016a0e7461a40b5966e027461e800f0f821df401b965d06862f349fc80590a7e4bc4100869b187102769fc965d144601a461b80b50d5209ac61d809d06fe0f6c5e68c350b12169caf486a100b230fc74d8c39164e098480a83e8813b01a461b80b50b4e57a447e965d14461aa412a826b187630743508c3f091e30bc04e83db18622f3456e8c390a5a5ada05acc09016a0cac47e86a904fd02d635086a900d230dc61f9727016a08b4b2e82f104d62cdc61d8a23181219cc12a8157186a081c8c78c390a5a1fc490e415780d22e5c61b40b58d520bc46048255091630bc82a91e1181101a6b08826b187602d42eb8c3900d20dbc61a40b5ae4e5844178819f187a19a40ab8c3f04d601a461a82d3253e1f543bf80b5065e30e205ac52901690cbe0ab8c3f0cbe09ac61d8525144615f42a642d385e20d549008c39065e0a74169432f84d630ec1788157187e004451142d3865e09ac61d8157187e0bc41aa92011872149419b824d0b7a1e643eb946503460d7439587950f5620ac09c861d0afa288a09cc09b07e604e20cfc157187e09ac61d882b033e41243e383550d6a50b419782f105a62ad49008337266e30e2169d483034606c4ad9829d05a60fcc191c32306b9055e3508c3d0cb61a8461e826b187600dc2188379166e09ac61d8343179a460451e8c3880d309ac61d85210ae22cdc1e78c3d001e196c85c9139069e1f1c35a815700d251dc30e809b15260a6c807415782ae30fc59b826b18760d3c55a85d718724604b9243cf879e055e1358c3b0a6a152434183ef07c2055c51143ef84d630ec32f85dd253e331c51143e184d630ec2ee857107c20fbc30e43e184d630ec2ee857107c2187c1f7c7ab0efa2cdc29d8a2287c30fcc0d1882b053a026c09c872b07b60d721ebc6830ae214840cf87c70f1639721e7c6a1187d0e760b493f886f3595455a4377af7230e2135c6a32cba1aac61f825504d6134426a8c31166e0d0c5e69501136d09ae3538c3d187e09ac61b8a230b0250543e785d51aa20d54bd1972686df50b49e193f884d71a8c59b826b18725c9c2ed952484d750b4b088c3f166e0ddc61a85230d4e0dbc1358c3c86ef167410186a700ca30f21b7c20714450c06355803885ff3ee4128c20f2635092e16a8c2c80cb0bfc17882510a4e19cc33b812f060201943ba969f0d5602d61308dc102ce0a7ca3383d080cb0c0417f85270ce60bc432b8251016a32e4128830105fe149c33982f10cae02d4032925b06de05d4100800f0f8e1ad438680372b1204bc24889eb04960e94696862286df3cd42488af686030d3c03242ff80ca0bfc1288349068650b45e7848517910bfe0e5837702e909461c082510a4e03d42d080650ce6072c17892672ebe119c17f902102b2260217fd0ad044a519a128c12f01ea0e0412880650686) (q (ReplayFast.packedGroup 6 0x346068949b03ee003c3e0877d006e0ad49788b9281a30614a4d81f7006e0bcc0bc80d100420d246298c57188219747e44179a956526c577865903ee003c3e183490686314c62b8bd10bb20bc40bc418580ee07dcb26949b15fa00dc0c2964683ef07dc19f82ac86b70d245c9433f85e6598c9e18cd306630d041a48b2283ef14d401c833105e60804593833f021601dca75949b07ae080400787c70d6a1f0401b835b040e2cec5ca81f706820984591435b940e4b4c527433f9e6e081c5cc4331a9360cbe00787c10efa00dc29f4327a5a633f20c0c29f03021a6a190c21b227d0c5629496b4856317542ee82b085eb10640064271a706098434d9417225106160c2827085e70bcc1a8945c85e751544cd42e78af20dd208ec2f10cde54fc08e865684ef3a6c13b42db826a03b213fc571067d09f6099909e842745a468e41478156077a035c25b2ed20a42021c0432585003613e86a9001a29b410995f10426302c536800d04fa1a845af84d70d4e3cd4599814716ae01ac19589df118a13f416a8f870682442c54d8a5b16363e641788511038a02ac78b421380d60084b33400d828e0bcc462827d04260bd416d806b001a0c9c79a82e706290036536834911f209f460d8c0d09aa01ac1a78ab1001a302c353827e84270d2447c8a6d00d609f42d188c518360c8460684d504fe084cb33432184fa0bd4035966705cf441c9eb800d05cd0bd647c806b04fa116c22e8c0b16f20bd42d188c504ff0d2416d96691e6a23e413f8c1b0cc2144c60a9667220e0d6c9eb42f580d6116c6058a6d04fa57a419042db80d609f4163c52720fa5c7213fc27d04025fec13f4213801a302a035ca6d11f25b9403583312d5e441c10983271e6a0cc4b3388c505b659a403583490b120b1c197421384fa1a9c88384d52cce084c17a85d52f724f5a17ac2db2cd24f5c79a82f504c25ea414f829106aa1cea198d66704260b6cb34806b04fa2d4426a8b3306822c6c87e83310d4e0d6e296883b04c20a7cbd482911e6a17544628355058616243464331966643f413e86a7056a01ac5a8966705b659a479a8add16960bd474d42f38692304a16dc14705b60bcc1ad974a85e7051c16d8b5715a609f4195806b028e0b6c5ab86a705e623e41a18be706a63fd4a298fa085e709f4350820f04fa0cac0a382db16ae0bccba482f1167d0bce16d814704fa1a9c0358b571f420d0c1a98be685b709f42cf95e912e209f401f974b0a4e167c35396d701d20bcc47a8d7b08ee0b6c172833085e70bccc11406b84fa1a840354315acd22d7446286130b120b6c33d406b84fa01ac109860b070901ae035816b220d01aeb3488c504fa01ac5af805f13261a9c79a858916660d0458d82f102b20cf4126834b150e301415a8e9b13522d2a035c3271e6a0d2460d89b32cce4f5c602831500d63052190c48f2e950c5613e86a7180a3cd40928c14858f3a6c60a427fa9b259a2109d865028f441c1939667229e3cd44628321069209f42a4966704fe23e43038cbd1e6a23142be82130d5230540a38447062a19fc7d6421384fa1aa479a82130b6205a42238f9d058e0d2418a432f982a30346078add180d051e79a914f2cce05a4b3481471d3509fe47c832f16be0cbc13f4353a7860b12197c3271e6a1774b33832f28261f4c9eb91070efa4f0cb3493cf1b9e1eba197d66706aa5ea49eb43278d4e09f2190cb330bba272416a835526a25ea4178801105690c56603841b181d0bd62c488c484fb5d3c00787bf1f7e1f043be9667229e441c13e974f27ae09849e196692f520a7c1aa869b0f72080401b8538853f014cbd482f1235e48746e08155239509fe1a48d7884fb5d3c13e800f0f821df401b92f104fd09f613e827fab3a0ad213ed10727ae5d3c13f829f2cd20c5413e82f4862b05a407d820f29d6057217ad74f04fe0a7c0978021193509f6ba7827f053e59a40058f3502d203ec10785d904fa4122163c2f500bd0a7e4c18aa084ff09fcba782b50d563cd435288c516be0a0c599427facd25624883974f001e1efc7df8349182a1aac79a81690d4a03ec1078c1b27ae1964920827d86aa583a13cc5d902f10126130804882eb05743378175041e3ee4b8841798f2e1f54af2416582ba1a84688415d81a205940ae853502f10646a8482b482bb057413c415f869a09f20aec6a502ca423c068866f03224f6c1b382f11182569419b824904ba05740af8d0884f303445eb41c1838225ba0ebd0e701890646068819103ae17e4ab98e1127b5075e0c880d10d4a423c05a93da832303440b28179806e003c3e0877d28b64bc45eb416581a201d603a957282b7014c163815502a20642068caff01a104fe24c80f281a350b43528e9c819b0d8400787c1006e4b4a065d72d2b49031e24e8352818759f405b40a3893250b204ac1d706922f2a03ad18127b5017614f812a808b18445ee4029a48e3822009d3db00171a9c02386ab0016004c1968021005e0c9a005c6a3001600a435180450015004e351800b00260174022c0750ca60be4709804480eb1aac2058ae680bb011ca5982031dc5004e00586a30d56004c27e805d1c260be4232815f2ef632aa02ec00b0d561a8c00984fd0062059402e8105099a057c905815f008e52fc2a3405d8d5613f40b283d3233100a602386ab08162b9c32782f91c26) (ReplayFast.packedGroup 6 0x8746228c4b2512015460f8a2529ee073c2c482c30f56376a10ed289043a456c9e191ec843b456c6248c4b2512015460f806b043a310c13a85ad055a01dc56e86a1189d0ab66388d7a84eb47b402a8c1f18960874621841b18924a24035800d055a067c292857b04ea175c4e687ab28d601dc3ca83bf0b7a0bce126810c855b167ca59852e80ab4a2402a8c4502d2456a02aca2516720a84627806b06860d3c1a881cf179e2adc4dc87ab00b21aa43538c431896162474d8055189256ec1308e51152e0b0c0cf861f0baa60ca150c6a100d50876354806b9672428459c82ad00d631140b4928680d7313415090d7055a08740068b3900d623fc2c5834f156e01641a18fc9179e3124024849d12d6038c03442a1855a0e443e0877d1672313401b82f3188a0d3c1a182a125e23122179c38302b90ab61c887c70d6a1f0410e800d1672313460f82f3006e0ab4627839d188a03ec2a186a318960d0c20c8bcf0c4a04744f5439d9672073c51242ad989a0874179806b11fe038c1c887c10efa00341ce8c452a56128c62182ad18910e763418c4d043a0e443e386b5001a09ec0328c4b12ca067a179c21d001a0bcc6264391801e313210ecc4d043a1f04007421d989a01ac47f915b07220df410e8c45006e2ce43be834f25e22adc4fc8c488723313410e8c45006e2ce4034815d189e4b54860421d989a0874627838102b908765129299156e2ce4626834306a22f3c4dc81792786312c62489d500ca067a0e7c77d043a14ec0cf406b821e19dc0358afa80ab00c402a8c4b04ee3122035c1cf00d631120e7cb3922b60d0c5e7810f00ca067c59c800f0f7e3efc3e087950cee0d3c55b93c3065a31240e783a680d719dc59c8c4d22b6043c0358319156e003c01b87c1073a31241c8862b0686033c5e78261053e3694148439d989a003c3e0877d006e0e7496843a794ea313a035cc4d00d600dc624800f0f821df41c892d080d70e9c626915b069e2adc3528613079e19441f1845d00b253ac0d0806b128d0f3e8ad834f156e11bc06780e10c820d0c8e58201179e301436843a78d56312a1cec391167108761ce8c4d043a16243538c4a843b0e9c621820706862f3c3b0877d25a20d3c6248ab70bb609842968ca51896174462792cb077e190c1a892e3043a26e21d3c39d0d5231321cec20706862f3c3be85350b1a4b441a78c49156e176c1308ca52f72312c62790d70baa3f04218835505862ca21c8c20714490de622984b686ef1a4432b4375a35e22ca1b7c6191bed0d6e5ac83ff2b8d0cfe35580c685e7127403442ada07a26940e992a90ca22bb487c81870ba23fa428e8267262d09b6010800d127e4aa4043421d980a01da0ced6bd0d562fa40a795cd2ef625e4282412b8eda04aa068c49f001901de0ce8077001a0344480821d094a3142068c19d01a21aa46288077001a0bcc136903f092e0272136c19d01a21aa46288077001a122c62041f7892e00320bdc29f1ca101de0ce826d00ee0e4c62a407781a209b4353819d18b20ab46298a270b1201dc41884710cbe177454b8cc7253e068c0fb8c21267e24543be83f3083a106c3d58dd702f507de17980d1033a0ab46298a2700ee1a9c62c86af1572177432f8cc7253e0d542c48e9b03ee315a156c0d1001209b6068826d07020674620809d043a120c628426d843a0ab403b819d01a209b419586a71882314454e8a2718b2135c54b8c5484db0674480819d188206742478c50833b0d241368b81033a003406886a90916017a136c19d001a0d2406882f3067e40fc136433f8692034403886a9033a00341a484a500bd06761a4819d172603440048349170206745c9838116e20874241805e84db2dc4354849700bd06761a480d12ca20d2450380d104da2bbc1798589033a42ec3d587a90efa3efc1a08b23067e555c13097a9053e2834149433fa5e20ad210ec6a901a1067606886a901a20d241368aef0bba2e540ce85a7001a176415a852d0baa281c16a86130a6a017c24b8b7106822c8cbdc958305ca08644be821c833b0d24068826d15de176415a85dd172a1754503858905aa184c0ce97b92991067629a819c864f176415a420d8af600320c2c29f0d3505be252800c81a305bc57786a301a105bea99816f041a05bc1a08cd282df03440c2816f0b6e002c193433180b207c4178976d21964b7c0d0815106ca159a193c2ad02de526c152c00f0f821df40d7c03725e106160b785b701a20bcc0c2968b154906161a08ab882df05bca4d80d10d560c64b32416fa93603440c281af004205bc69386ab091a3522123c37d29d6455472c416f835e0084123816f025e526a123c331035e526c068802118821aac2468c5083ef2cecbd494b8835f526c06886ab035e527403441af835e0614a4d800f0f8200dc1ad81f702de0c9c15a41f796464b4c5f5416f85e6526c00787bf1f7e00dc32c8261053e5ea41498355040205ba0d7c34329690616a4d800f0f7e3efc34180d105e61aac02394b302f2334ca5c8b23056a4d0c2949823199505e69e1800a81a307dc12380d102f206ba068c0d129360bcc0c2816901f62bbc2a1817482f30614068949b05e605a407d820f001e1efc7df87c70d6a00dc32c96472b724904b0f835502f20d0c152960f06610a9614e81a310620d74395813882f3526c0c282a51675))))) (q (q (q (ReplayFast.packedGroup 6 0x193404d845d0caa0f8c1ea803708b61944147832f1f72340c5648ff50d461aac31a862f09fa036415a8ccb0b710366053803708a6081c1a482fb145a4d345174095849a0cbc04a800f0156029c22e807702e6026c1f187c10f2a1efc22d845301b2148c8b840d9a58e0ad41a482fb00aa197432440a7814e0cbc00787c10efa00dc9a440a7815611bc0b980a7013614cc0c280ab0042038c4789367092a2a3c0cf40a7801e1f043be803728c1025604a809b015605cc01080a70b0a003c17887c10f8e1f0c3be876101b24b4412382010a66559cad2911b028a01dc87285d529161344820818081b3026c111809b015605cc01080a701b206061de8c1e81b319740b9809b0a6a0364602818081b3026c1178532814f029c04d8c29015605cc01080a701361aac611848d00a9029e06c809b0d46029a06cc0d901365bc20c7c45d031d036604a80ab02e600840978037015605cc17897a9243a0d547e085d51cb220ec32894e08157026c0b98535006e003c3e0877d0ea602ac0c881af01b24b64243853f05fa08042998185042e2c8204ac09b0129036606c8190848f196413c40a7812a5ac40534223995a309a06cc00f0f821df401b85370c7a03620d7c0ab0cee064404d8535090e0d0410b806a81b3003c3e0803725a603620c8c0ab1d824fe4a1681af032201dc0348cad00d2057400787c10f2a0494b3d4191a7f250b40d78223001e1f0401b92c10321088e05593f9285a06bc178800f0f8e1ad43e0877d006e057429a867725a214e49258d151a3e147c31e82c119ea294c034907b0642179a0d7c2f102e6003c3e087610efa00dc90e8185180a05141c8820100ee0efc9e48538815700dc00787c10efa518405540cda30e452c14a40ab8d5605cc04d8533001e1f0c70f82f1030a02ac066805f056a06bc24c82232b3601da111c2f1001e1f043ca8997286906be3e0879516c25ecc2418077132e2d8a055c0ab019b0d2406680688157057469a409b81560034111833f0446057433b80ab001a06bc356849d0692026a111c173048e088c0d7800f0f821df401b92f1138e5e5c100897b2e5643b2138c2f12a7e505ca7c843d085e1ab2123c223035e003c3e08037054a0d0c12397968447003c3e08037078a088c0b98b2702e6088c13893da844702ac29a83890cee088c055817300421aac48f4223815605cc11193db0bb60dd61308cde844743b484c825f0207037400b40ab806e003c3e081af2f2e088c055837d02ba003c3e0803702e619dc0818375078b0804bcb437580b242644b5410382e60df40ae81af001e1f041a180ab0f2a00dc29a8677019e0374315820121da040c1ba86ad00b2062421a851d07da005c68385c71cb10dd610090ed049a419c02c976d2f42005c1df8e59272e47d4123410383a6040c1a48055090e01a2055c37d035e003c3e08753006e05cc1ba83c50156033c315820121da419c12c83d7264245341b2929d02ae1d5c1e4971700ed0f5e0aa80e881570bc41be8059001e1f043b09253031648b40a2815100ee0f5c0558157038a07848f9842d1a850f5e0aa83cf80b2068400b43c586fa06bc00787c1006e23c41e2862b01ab03540ab43c586fa06bc1a188f1040e128450c4375835e0df41a4835100d212844474247840e286a0d7c1af048e0f1412383cf02e606bc1eb809102ba017c1ba947087af06bc12383cf02e61a8c1e9c05f07a60dd61ba83552f524f6a1e9c48d171d0f3e3558247035e0f161e293da848f06bc00787c10efa00dc0b982470d565184593424782e606bc33b805f079e1a0c1ba86ad06aa5ea4051824702e50f3e02f8173035e19dc24c83cf0d5a2dfc123c4bb048d0f3e0ae837d19a106be00787c10efa06bc15a43c5816e003c3e386b50f821df401b817304c20bc4a0b94fb067a1db48c08fbd2162388c28f853904020a3c1619477137a51c21bac00f0f7e3efc01b904920a650ec2ea83c48633131c03b41fba71e01da0b9c1730a6a079e33b830082e736a401b81cb001e1f043be81730632530cac1417383ce00340fd849102e5079e1d0837503ce07ec0b9849524c107eeab981cb0d4a59dc0fd807686eb072cab9908f05e20c6497b853129d50c660b9848d277107eeaaa831906ea4304ab9831906ea14d433b87c10efa4cfc53181fb00710dd62c2836d8d5654b218cc1cb277200dc00782f109aa1f04a37877d21e508be100928e842f19dc01c80210715040e10b810306d9085e10b800f045e0c648d383cf05e20dd404f80ab1ca204ea1e7c22f27b50c66081822f06320f3c7388499216d0f3e4c284991311040e10b81030cea08bc01095bd08b606acb2087b722fe2a9c29942178cea08bc0ae802108b6085c29985c5154d0f164d08076845f074c81f81d1045e1264a16903f018e00341c7836d06e908be81f81d304aa08bc1c7849d001908be1e783c5045e52521e7c1d303a20dd407943c583a603ca1d3d28d00ed0e760b8833087230554212415b82b61a6a17fc03728290586760838102c10b3e2a1811c82c30ab40b0839a855b0bc417f9266854311b41c442758692015210ec2cf1621073e09a803e80ab01ac353915b16720d0c5e7821d188a073c6248c4b00aa307c512858928c61dec3c982a1189e176409290dd00ed073e944805500d61aa462183c5179e0984602810b1672) (q (ReplayFast.packedGroup 6 0x17bc8844037801e007c1ba803680eb472c7114037806e00cc00f80750a6219dc01c86ab012a53ac6484075803e00dc33b80390d56025403a85cd04ce608c04340758066007c01b85d500ea0d544dd4075812a4124a0c40378066003c00f8677278609ec0eb92a12f7e0afc92a4033803e55cc09580370a66039c4d58032806f04ac1bf801f025655cc007838302ba01d4355803680eb00340958383018d01969828fe721d500ce00f809500ca00cc05b809100ea2e12048c033016e1aac246805e80eb02445ba86ab06c100ce04a803300ca2ecc0078bab2ae6007c17383552f5226ba032c01f2ae600cc03286ab008e52cc90193db01ce0edc1e940658066007cab9800f006f0b149ed403380ea007a007c00f05e202d2007c03700660dac0328037003e1aac339852d0cae5bac35183bf08a6003c3e08761012a026c22280ab00ed00ce01b801f0066036c05380a281b7007c2968673016a37040b380db07a102d604a803715c900ce00f8065006e025401980b5153d036e0b3826128cd02d6296867307c6195a055c8cf096900ce00f8065006e00cc04d837d072d026e04a8a9e80cb007c04d80a700ca14b4c3080ab04be608a055c01f02ba19dc53b86ac814f14b403d807f04b6430a032c01f00ca026c01b80a38066025433b8ae517ae5ee4bd48261053e481428382710a39026e00f852d006e618497a86730cae114c33b809b06020254aa9409b803e14b403b815d001e00dc04a87ef28310196032803701890196032801f0a5a4bd4c30801f0a5a5adc70f4065803e14b497a80650216608a032c1e7006f007c2968065072600dc685406d801a12a447840378cee007c032806d013600cc352839312f200dc2b580a301563de485880171a9e09943a88477259e486415c83e52d821472051c545013700cc4bc92031af60edc85890ad045a3cac23b936d07ca11d4474851d22f60cb2036c01f00ca0e4c00689792606031a01bc01f2a2229dc873859d2dd6544453b81ef002e17ac351825b050a18ec1fe83e51f9e0674813402f802a35da00fc02f0cee007c0538037211e002c07991d5014500de017801f014e004c847402f8136535c00fc037003e00bc053809b02d251c200fc02f014e026c01b801f016a2cc200fc09b003e00bc355800f0f821e54a518b9d00da02a6a1f8bba80db4b84afb947116620efc179401f814e01dc01786ab0136007c33b800f0f821e5403680650152036c13782b52c662eea06dc077001e1f043ca8349190a31ecb198c808153339c6758ce3049641b2036c0a701f600dc107802f00da026ca38406d805e026c0538677166202d400b80df01ba01b201bc02f01365552017c037005e55ca01bc02f27b6029c01780372182026c17880b5027500be05386ab003e02a406d802f001a04745a2849d02c1047601b811d21821f1c35a828313aa4abc6128b35016a2f2a08ec03721821f1c35a82b506860d24613896518ea02d45ec402f81b6029c05480fb0cee04bc1078545005e0ebc19681d3247e005a06dc0a70d56007c1b680db02720474c2d960d069631f209cc0db06da029c00f81390d5608740d8811d161904e606d836d014e007c14189d5157e04761c9806481b702a41b6803721821f1c35a801f001a047406d8283255e2aca06dc00d006e43043e386b5003e2b6c0dc8ac08153007c05480db023b616c93d40db8152029c0b480db003e00dc86087bf1f7e0474adc9660823b047403b84df09ba3d2c14181ff0fee2a1416b82c906860c8a08ec03721821efc7df865924823d2a054c0a70d5602a206dc0db014f029c09540c3919a01da053c09b012a31cc00f80a7023a025406182831959047632c80a7001e1efc7df87c70d6a025401b801f18da20dc63781ff2c3e4904adc82c9034604e4395835d0682025468c40a78d56029a062c0952071029e04d80c5014e04741ce800f05e21efc7df817302da01dc9a7815906aa48845554173812a31ca0b6c7c3012a1354160951f2ac205b40108cdb078234e20b6cd0d07823352062c0950afd026e062809b0d4a047604a8d5c818b1a8c352815d02da031408e809b059e03ca0b6c0c52ae504761c18532818b026c0ae8677018a0bc41b3833902aa482c08e81fd040a4eda062c6a501e5026e0ae80c5013504ae04a8bd6814f0254572409b8a12423a00fce8d014e5aec04d93c3003e46042b040a7818a029c24c801f02ba295a062c021025d007e04d96bb014e05b40c08173025600dc00590c11e6e1f1c35a819f003e18c406281910a16587a0c8ca5306fa292200fc16d2d76026c0b9812b00163cdc0c08683003e17640c8419fad76026c0b68173025600dc86087bf1f7e002c79b81810d060bfcadc801f03230ab452941738302026c0b696bb014e01dc26a819100160bfc79b85d9094605cc52941918a5237040b384a3044e00320b6c16d0136029c251837f0019060624c80a682e70e04006416d813603ecbaf96bb014e14244b681fd01b2057e112831481b305648b040c5801a128c053c15f014e4992055c529018a01940e39328814f0254c3a88cb0d563cdc74682730d4a5aec9e180a7001e1efc7df8349142a0ad432c924106e607fa053c00f0f7e3efc3e386b5006e1fac51a8a2f0cb256e492081ff2c3e068c14e816c813761d404ac32f0402029c0b980ab012a) (ReplayFast.packedGroup 6 0x1e643c487d705de2334920404f8baa5ee401c40478146013c06f819f008e09bc09d80d9016e00e40a3825102b65af403b415b812a0f04ad580fb0726031c00692d727665862023c19f009e011c135800a8277068c0cf80a30c260d4c05b80950bba184c09d82f10021053e292865f012e0f0422b87972cde51b483741478a4e19cc50740c78ade15f410181a2809f05a4027409b818e0d1c04d92511d35010e095925104ed002e095801324aa09340098147219a01dc35186ab0062031402f80b7001606e429180a326420cc40a2804301bd051e00986ab0d46507c8ca932081b3098406c826f002604ac86897a3067610240a8911518ba174a06cc12b01b2051c1df839117c9036606c814f2302028a0a7c7ab278606e413081b1217602520a3c14700ee1df43b0814f0146539c07d8021018a47cc0a2901c829f4f0c0dc8ca502b65ec40d14147980a04aa09cc4d109aa0e9a086c5870832028c4e080b7021a03641aa83592f52031a086c58708325f8431e892a820b0df40068383273d03d6291853725ce1dec1df8fbf244a4822056c45d09f202b400a82f704ba613c16e837703e66152056c14f0d2e612a04ed5770139013e04d834d01b101266c6823d1cfd01162ae8d3e80271a8c02280130d5600c2009c0450042004c53b8cdc808b04ac0228049030901160098049051e0a4c02582df05c2011405b86a3015a01dc1b2918b028a05d40b083c1009d02b68d7812b020a0432024c6a30091027e20b800c8093011400986ab06aa012404f804704d5027e0d08a77034606e429082010cbe027c1a4853d02561dec6028fbf02721a2a04fc52100be14f4095877b180a3efc70480768093002c095804902b246d2024c045040202dc00581b900ee01240a2817502c2115caa440498026012419e406b85f23eea024c00b05ee0852022c01302564b7c31c80488027004c1438335008a02b2009c12b013e01ac009409f866a011404f401384c2002c35586a300260e32056c1890255027e8a6812a80d704ac0358261016e002c0dc825d066a0adc12686ab06aa085414a80530d460d948d784330c7617548c185f52d065b2c0d187970f3205cc03b87790fae38240ce8b0880d70984005825d042a04ac130825d066a0adc35586a306ca15bc00581b9016e2d3c313819509a25b2c1c7815c808b1aac03581a9008a0b7c170819f05e20d9c16181bb06aa051c0bc80ad0372028c06c805f016e004c1bd818f018a1cbc19884830ec21e5406f80fb132e512403b406b83520114170819f06ce0d54355814702f206e40568013013e0d2407a809100d2120c2c7857700d600341c981a2815b0bc42e98e592e5a487204fc179037202dc0098349016a03d404880690906081c0358a9903460e4cabd4045833e01141968045013e0a4419a92750255027e35583670256027c14f805900260e2a04fc1a90d5602b40bc81df013e394400540ad8d56011c02281a902ee02b40f081df026604b456586a305d20dc482c8f291c260aec185817f1b064de42b6839e808b01140cf41778d2a18ea022c12b06c605dc35581a9008a078404f86a31ca205e40098049071505860b080dc808b05ec3558177035207443518179292a012405b8013031e06bc9e38077071a0e3c0ae8f97078201120d7c1b909a2460c31d856f071a06560ca81a31ad2068605183490169063e25c897e809301240b896ee82ef06a435580ad03be05dc0bc818f056e07c4147817f2369063e0d486ab015a077c0bb86a302f22b2c219842f213a0e3400982610b9d05de351817703520dc415d86331d2a06ba0bbc1a90d5602b40ef86a3241a416496f83b3212100c609580138042004c02c819f006213f4a0f976d034253aa0b0c34901bd004e0cf8013016e06e429181c700420bc40c7807702ba11640bb8349016a03740b08661259246e43b182fb0ef214f20bbc077016e05dc05180df0eca1d9c33083c10f321f6434592590b81071e01080fb069201aa009d1d5002502de65680b6801f003c10941b9801e0aaa0d8c00f056106be0078cce82ef003c0bb41a3801e2ee20cfc00f297906760078a808323003c1a24181801e320a0bac00f236105ce0078c7882db003c4c54167801e26c20b0c00f18b5057e00789d282bb003c367413f801e29ba09dc00f2d5904e600794ba825f003cb0a412b801e521208ec00f0b31042e0078d3281f7003c5c640f5801e319a073c00f19ad037e0078b6a81bb003c61540db801e33a206cc00f168d031e0078b2e818b003c5be40b7801e31fa05ac00f190d02ae0078cec814f003c69240a3801e2f1a04dc00f134d02560078a128123003c5194087801e295203ac00f1a4101b6bca80848073003c5e3832704dd00de19a94d080675b2403b401f88ba01da007c01f007200cc03a816901f6083c0078036803f007c007942c806f0e048cd806c803f003c0f4803300ea00e40b480fb003e00dc97f8289010e184c1078677020625aa043c00f168a1aac09f4075812a003c5724039801e072a01bc00f039600cc0ae8037012a007c136852902e900de0ae838102ba00cc00f837d13f21a94010809519f5003e00f80370d46003c33b91810072075ca9f40378066007c01b807501ea4f0c06c975f06fe057a03ac01f001e00cc06282f104c20a7c90e941729f639440aa8075222a))) (q (ReplayFast.packedGroup 6 0x1a402a84831451023e04796e712b1023e26d808e814f05f40ee409fa00a5e3a04bc6a7001d0246247848904a9023e26a893c8117027c0ac8c28810f04d406640858d52003a03acffd003f007c18c406d81f6037c06c94a52f060212035c07f209d003e007812a80a706dc0824021804211bc5c48017017e4012010c67f0d42168c005859f0b4e1994328865508be0a847dc80530042340c12789d904ae2d240a196c10ddd00867dc85a70b3e0a84005904d0b3e169c032801f08be1954332806b02861bbc07f96c100b20082035c00b1691014e72281f5045644aa025c35b088d00ce0ee82e28063365c0a38ea08043005417b902303de53e4c0240139bfa12cc6ff400b8042004c911800b0cea116c01880e501c2072c84782f1215d00c6af483ad1bc1004e354800b80420644010800b02d9003e0cf800b825e1c4c00986ab00620554007800b016e0d8c14f8e511fc20bac88485072749002e2db8031001e004c01b80a302a21aac1b1800b0042014c025807508ae00ca029c6ab00b24b7c86c910b011d012e0058021012206e429180310146051405585d902c20f04b3781748017002c13a800f06aa00c405181450692548c05a400f801e5cac92a400f8062028c00986ab012206e41789201066e02dc1268259001e00ce04881b90a4600c40518151028a004c355800b02ea0d2406387cb2cde03741df843d2ddd003e05b8457014e01a403a800f0e2a1e543d590bb010d00c6990803101620054a7540318062004c3558091037200cc02c914d0a36062c0e983ed019e03a41df95cd00d6487412680b723ea1e5c3bc875525e25c5c0af40338026012c0dd809106aa00c435581b905e20cf490e824d016e148c01987970f3a1e6c3bc87550e661d0c978928b01165c5c073806900ea0f041ee861b06f5012e0c48187019e012c009809100621aac0dc82f1053e0cf405b824d0a4600cc3cb879b0eaa1d0cb8b92ad01cd00ce2de92c701b500c600980530312062c0e98031006607ec07440318026014c0c4806d03aa00c2036c33b0672096432a9205018a01da029c01300a605c40628097015a01b204bc17100a600c600980c51afa025a009c0310146004a04bc0a3231100c60188013812e004c99040978302184c356408b85fa002a018c6ad028a00c40ce8013012e02440dc810b016e148c07a87650f32022c963410b80265ea207ac3c1241e539cb118423021502ae055811d014d032e130806b0c3a17548844097816a0d2400540918196025c0bc93c3016e05a404880f4818f06041a485d901690246005819b03020d2405a80912b5601541c980c705ea063a07ac0cb012e05e400593c3016e05a40d1813f033614941a480b51c1a053c02a802100d1032e04b81790146065435680ad018a14640c48053010a0964a0b40978d4a002c0bc8169278603d40d080cb2a7e522c1268097034636d41568384812f175405b85250b7a06041a481730f36037404b874307820b0ca8683de82ef05dc7ca40cb841e032a0d0c17909a21a9400593c3016e05a40d0819b078206040ba91b70eca05cc3a087a283431a949e18697077253aa0cec00b03370d2406e40f5a78605a405181950d2e0ce432a962901e906560518171806602c204bc171012e1e543d581812c7205ca0b8c5d7030100c635380132f5200c40b8805902d20fb421b838880631a9c00997a90d4600c20c7d52f2766587a0c2c09b0631036e06d85d9015505ee7308f8505023d1a0bbcf9909663ba20b3c01f08dd0596106815d1e6d03ee06f80fa823b115c9214035874200d2015c3a102390036015800c82bb160c006415b8b1e00320acc41f0019054e1d2800c828f0ea4006413d8926003209dc595001904962c3800c821b12c423341058962140a03bc4c900ed03ee265807681eb133403b40df879a01da06cc15300ed03162758076815b13b403b40a382b201da04dc46100ed025617881c4800b01fc002404788ba011a02bc1651a2501460dc86a11ab1011e22d899e80870aec09e4039a13247ba005c12b001600e43528043015a58740284043801600e4352805f01b2010c062804727ba4f54095816903724064b77842b087257d4ae6939705b9011e021800b0d4a0142021c00b00721a9402f802106fa57ea01cc0d9016e002c351826f01be010c02f841b0072015c03b8047004203ec269831c80af002c88d812a8073002c351826f01be010c02f841b01b202dc01c81b90346175c19940398072010c02f40398072068c0238021070257ea027c48b0019011e28480c500a20e4c0fb40438d4a002a01cc0df012a002c351826f01b202dc2be85d72a7e093435295f700ae017a005c03904de067c00580d9033d00e60cf804301be013c03b8613008e06e406c80b70072494486e40438146184c02381b9033e036402180b6809f013c06f809b0eda067a04dc04f01be028c3098047037202dc04d80b701ea013c06f80a3008e06e409582770b0e041400680c5072603ec3308455024903d602780df0146011c0dc81a304fe03d405b8e9b025503d61e6876d02ce41a4b77404f87b203d4027819e81eb028c0d18047033606e2027c10d0146011c0dc8613009e008407d866101b202dc92880f4821b028c02381b901be036405b8613009e04340068393018a03ec33084550256049629181250f2e) (q (ReplayFast.packedGroup 6 0x91411f83ad1e9d02ce0078005013e024c03280e71e5e00746b786b70d721af436e86c30df20444087812902661a8475c8f01235a064c014809d002e02cc3d8834909063e02088c0a501da03a40b580bb0d9a3ae4726811703063c02073c00f000a019408897470656039c0764111801e0014332856304c5039eb0796ba813f003c002809f00ca0b0c02481091eda039c35380091e6e185c7b781112392005a088c20f1d19039e10a8219202a0e2c0f792df01d5027e0078065048a0124033c67f1ed9012689a8543001e07b400b86692dbd01061a090d2800b003c0208004800f024c14d910d0415001600786a1001e1aa404b809f0092001c2388ea1235a044408e8e931cf6001452d85051d3e1434033409f801e0124750910b1d26044404f4049801e1a9c00786a90091034e1a489e28093034c01480071d42012474f84d701ce3a4c00280f92a9a16241e140e7800e012474f84d701a600a4750811101f1012634180d3013a001c2388ea100d61e9c1758e930222120c4654007801e3a8406980071d3e039c0888e93000a044c01481150d521a6473d86a714b6442c172812b0092225a095c1111d260b9473d8589040e0f2c85f8e84822704540078ea101ce044474980071d3e1aa4353869914b6442c17286a11cf6227c024c18d24a6406c88982ed0091039e007809f001e045405280d3005202743548349093628a2003c00f0d4e3a8400380e702223a4c00281130a124f6408ec1111d2601946d08fe1026e0abc6cb823d1d15044e08985770b1202146ad83931a61044e00781130d5235542be83931aa5044e0428d2a822308ec12282411d16365c79e8e8481cf003c35091ad01ce021446540e781a600a404e80650936143426a8343014a39ec0968e73023a0d4473b83492d76028c4b940d3801e001c005838102ce1a9c0298ea10d521a848458e9f01a60444089858901ce2962089c3c71a89044669d84d51a55034e26d84d3235a019e6ac85891ac1001e0078065000e034a018c545071100ae0078fe500fa46a41cb859f00160e22002c00f0d4e0012003c56f0062003c032832b007d001600781110cca149c00280070ada0acc9d18030800f0014bfc8030800b003c08885270cca152429a8ea100ca0b9488585471af600141d7870b218e3f846cb8e91000e00ac745830724aa0cac188820911e100ae11e81eb00ce00aa088c00f0222442c004839e8223442c1cc409d82ae00a6007806501be00a4195807102224fdc04e816e8223003c032832b00e203d624d80de81a719fc750407793760ee2029c00f008319fc032402980ca0c2406f807701a603d401480a3285900a600780df0a12042c07a835500ca0cac038848f16de01a40e18053005201f4b6c8b7704120e4c02040f5801e0194195849b00e1034e08580df0a124fdc08a807103ba034c4c893ef01e901de08a80770216037c284807103ba123c08840d3837e034c73d411180e208242848ae1229639ec7688eab1c7e065c1a0814880ef042c06f8509022a01c4247811300a604449f380768223142432a809b2bbe33c2029c5090d061354029811082275b648e0820882233a7c764811102263c8468b8dfe822b003c19580648217003c0328115021504760cc8b0501724e0208ac0df022a123c08e411f9b3601a208ec00f06aa05bc24d806916de1a9c5bd8a0313920e4c5bb411581be045408780ed02de126c04ec48f16de003c3538b7b00d2280c00482d516ea162404e942d2f524c8431282b5028a028c3d485d90d0d0456007806502170cac03841098cfe003a082c23b1e5d03d607a8eaa81fb019407b8f6d048609046e980fba30e0c6a07bc065046e08d41198e01230e3e3a07ac115023239ea06fc08500bd0326103809880cb019406483ad1f350326007856f0bc5027e35091ac80cb003c04f86a7172e03249828065138a003c04f8b97019201947a393050d523fcc35382e51f4e3e140bd81f7009e1ef400589ea80cb019410c40c9801e027c5cb8ff301be0764064800b00ea0e5c0b18ffd02ee0204c02903d01c65d0c07f818c8193003c04f8b970711027e00780df01b23ffc7f78df1028e3e6c1cc839b0102102c333818502ee03d423180fd0192027a07ad8052e860fb41c240e1881a183a06fc00f01be03d406c80e11be24c743549345265d038600780df1ffe036435080e1028e3e6c1cc875100fa020420586a90d4e3e740f08f991e2a0e242868b4312a5037e00780e10d4e3fcc5cb80df071200841c340f5801e038403880f51e2a03dc3538ff3172e02942b786a90796225c103803f2cf21574ac740f781ea3c540708071010a036407682cb1d2e07dca0440f5810a0772073c4d523590396068816f04a903860728df101c2048c78a40e181ca37c408780e701c2002c084812101d23a5a070c0e701ca37c498780e081cf06f4072d1531e2a043c08c811f1d8e3a5c05d8e83001603a2070c1211d2d037e0e48ae881bb04ec0ae8d7080eb002c8b9807481b7028cb1240d980160e6a06bc9072612240a058c0d70161033607b805e811302246b740678f1a1e4484386c10442019c6b74049872a0122063c6a1001d03160478faa816f056417a8a46816b003c1a181b51452199cbf380090b4e35746308207215249241aa821b276902c60ee83cb1b1502b6163800e8157) (ReplayFast.packedGroup 6 0x424063809701ca00641c4801b22aa0e64b9f8fa91f5a5b64012895280370e24055801a8033059409d815b0032257c00dc5272fd5006609d80dd2782042a009c0c7000e46b400980a50032034404e4019801605bc09e8a588027025c79b800700ca001409481330026002c071839b003204940568976803301940848f231d96008c8b98faa8027031c8d6809d000a042c00381f701f1001e0028065000e006c009801f010a031c08491ad1c02042c04f83930031007e0098005006a0192009c3af06fa001c002801f002636aa00fc0070016006c0028065010a0084c3b8e03003e031c6ff91ad0d0a0c1c6fc401f8016007c0298097018e3cdc3d3806b05d637aa010c065004236ec08c80410149008e239850d14b100866e9808501de002c032813303ba029cb6c816b1b624d6404b94eb017206649408da103ca0ca46f481a90536087c38187070dd640240a591cf09fe37fa00dc007000a00840758087010a006a00fc40b01f9006e1be80131b56011c00d8dba8027002c03281290176420cbb38e43010236c40fd90730025006e00580650232006cbf980fd081637fc00f80c70082023a00dcdd300360194029802301ee371c049804d005103f6005839e808f374c00d806502664d6404b8da11bd208cc6e3804722d9021e00280070036019409a918722961e7c0108065000a04d49ac80eb00163a0c940832922be452c0988085230e001c00d808701fa031c082971e81fb021407e83bb05a10416a7581890bda00dc14681fc81fb2b8444b83bb034903ae0028065006a008400380eb00ca042401140eb8042001400380650212374c00d80f71b8e4054154821901d6043c02640c9893601a2043c56f063603f4082407b839200ec79f4021800a001c00d8065226a008409a915f230e452c03d808705b603a49ac96732dbe0c1c118960f13d20a340e5408780ca0014010915f00fa001c00d800b073e00140428065226a08b47dc80872162423a010c005000e006c03291351b8e00846f4824102123802010c01b00ca44d46e382af00820c3404b8dab1fc236ec08c80c900e1003e010800e8207597c00740098012003a07fc0ff001d03ee5cb800e81e30d7c00740e79c66003a060ca9d001d02febfd800e817b5f9c00740b39fe6003a055c67d001d0226334800e80cf199c00740638cca003a029c5a7001d01262d6800e803b1a04007401b801e16b41c0801b0092003c353801d1c02371c1208de9055e0b9489494b32ff6368a00ec06522be01ec09a80e92ce6030405f8cb48037003c2d68065003603f47978f4f1b8e08ec07d401b801e0e042d686a700ca0074172975f0036008a00ec00f003a01941c085ad0112008c01ac13506d1008e7008dd3047637a200ec00f00ca0e0407585430cfa5b7a003c00f000a0194029801d000e008c01a80670112024c35383810012442c075839f0a8647240314093801e085480a81f301d619f47f5408985160194049810f26b20224819916c8113003c35383810111024e1458097009a0e0410781030113003c3548da12b25019e07e8f2f047a3d3a026c00f012e0194026800b07260cac15483a301fa3d3a026d10b073e3ecc00786a9071601046d08d4a80830cac0074035800e00a604b82e48047001c00e8005001e19a4354806506561a84353903314b6442c1728da102223de432b802301d202ec05e832903122fd486a402380161dcc1cf4019801e1a9c79b8009069228ac2b88a2c800f003c003801d1eba014c7c7823d000a019419586a9014a00d40b5802906123b1408b8f0b1f6205f48f58e5f00463b9c00c86b70d72066405c86e90d8646ca01ac0a503ba25d47854029801e3d747c682a700ca0cac052816b005247ac72f802300321adc35c90870d864e5410f804d1e7e07948a340298306048c7854023a3d6397c00c8d6e803b001c032802300520c3400e40298046043c0028065060600d4819847c8047003c0298007000a0194011832b005200d68198a648053003c0298005000e008c03286a7001e0cac1838303055e44a4172822d2066005c8589267202a32248ef4023801e3e3c032832b014a090c0248f3e803b046c7624007801e019c11c803500461a848d680290472024c00e8d6f0d7e1ac435c86fd069e001a011c03500ce0014007823900ca0cac05280852ce603b4334804100460aa2020c00f02d6019419582390126010408d827d02fa50a47598e4706120c1400c80890d920ce435c8f390d865eec134409f869202aa01ac00f00ce08e40028065006a027c19580a4813f002c04f804102364c3c759409f8472024c00e80f1152501060918ef8806b0e040028065042a07cc01a810f26b23faa01ac00f07020194002821904e608540f781e500ce08e414d8093014a00d409980e30d6e1afc354870f0d620b64a0780411e0e0d240e0406781260014032809f00160e040598215226a08640f7811304e63d6414c8067014a00d409986bf1e021ac41ab4067801e0e040329135048a019a059c0b3013e0b0c02980e68227048c08d8f01261e3ae2088c00f00ca0cac0528889233a077408d8eaa81cf003c005800500ca11b4334832b0d4e1aa40528f372502195c07391c70ee600ca073c39f27fa5b640918d62813f003c0028065013e0cacb3940b3801e0194122823f0cfe3d3a04fc09f0166)))) (q (q (ReplayFast.packedGroup 6 0xa6013800b00523412013c00b070256b40134029801e031c014809900e500a6042848f1ab9009e00b800b07020e6c7958d00804b126c5bd4023801e242a010c49b0199007e005800d073e0214b6c400183b6000200ec2490001006e186800080330c24000401782120002006c0010212003200ac16905524792006c001002a021404b80411b42077400c80010036021402081dd001a00541c5800100c6021402083932966149c7bc8017206e5b7caef88f1004203ca00dc001001a021402081dd012e368400a801907090036000808500825b64006801a803305a46b5400d800200540318097010a01040ee91852db250a4063837d2502195c7dc83e3001900560318085002a003c0ee9185003a0df494080192066195a00ec01d002b021400a961103ee4ee200ac3930002021406380412db25b540ee9429012e007c00a8b892ce63cac08691230c1a0ae403681a901b61a52010c09109365aa200fc001010a0104001809705ca007c10c80211ee236fc74640218002007c10c83ab012e0b940208085018e40cc8918021014a22f401d807b1d623d04740850b011e0fcc2398b668043000402080852066448c00f82190756000c04b82e51d1a363cc3b802d004237ac090811b012227ac7374021812e54b200fc211017d0076000808500825b6400d401988de58940bf80fe8027126ca16400f80820002003c48300d1000e8a58369265d00060448001075a0072000c00300020e6a001c001012e02cc029800322160e5a001c0850166014c00c8001800202f4033855d00060c5c23b85550cae020c4e84003817a00042ae802f0006025c06387ed0452001cb8780f0800f4afc15d80430626417c1b8809b1fea0cf408198048007000405e80812fa9000605e800300f23f9400380970006296c05e80850002014c712801f00c90006009800f0001004e06380030102025c03f860f0042004c0788085001604040d381ad020e0294b0989751e31004e00380130bba4642010c1a903660c3c0a080a4801f031c0018081012e01fc307800714b6004c0078d3f00c2039c10c85dd0bb2008472c821480430ad41a48c74800f025c0018a5b017a021479b8001000e003c01082d3008e14445ea4021812e3cdc00783b50179003e04b800314b6020403c803d001e0e62003c0030352069c18f4003817a00941dd8007004a039c01080031a7e40540148085012e002c0118027079e02c2013c02501ce009c6c280e7010a3574073800b09362f6a015c05f09362dd2013c003004a02f401380128047000c005802501ce025c042802300563554687849b12bd00ae7608e2109360334166805e8047000c01280c1017a004c0118027804e012454b8021000634fc005802501ce405407482010052030405e856f018e02140338013182e2bd4ae493b5014605141aa803719860de40e64027810a0134009402381ce02140058bdb1aba039c2b780490936256c492841b2f5d001e7bc9054800700940609191012e3cdc0148273004a039c01080bd0ade021400985dd30ea008c00388cb04024924310802706e6000a003c023000e419c12988cb0bba1eac3e9863128260dcc5104029804a039c01082191fed009605e802b017a02140058021006234fc04b8f37003e00a403283eb052a3a3200fc0bd0822054c00f875106dd008604b80210016442c1cc80fb0711008604b8021168a008404b910b010a002c0638025012a368405880a12b2500860228021058602f40428013249a1ea47df94650092013602f834901690126285804787620192022c021058602f42b78097010a004c79b80238bba187c3d48fbf2d76001c465813928c9008604b80c11486002c06380c1010a008402f8b77093600940394021818202140098349016a002c03480c7093600944834013818e008401180970182296c88582e500260114042800b2a8e0094567849b2d010116889986a806b0d240394025adda514c86a40138026008c06080c70152025c0638b9d0046025c06380850ade008416191ad008a009402f8b8f09062dfc1be803508362db2022c0850046012404b80c700a234ec241805706fa00d420d8ce0804b081c9e7877d0f5618941a48046804700840638097010a551c54d804f00ca0564011800b1a89008606380210166014c04280190016551c0fb96808043004c1d6971b018e008470e823120ba07e40448085003a025c012822903c63e2c79d812700920064aa3800b03ee32ea010c01300420eec022404780aa31a4241841b00d20df46164045a60a011406382952aa9011604b85450b6100860108097018e0382010c0c7235a3a540008061012e00841d691bb003d00860638001235a08e404280210a020192010c0890c323584288850b1b7237cc0d58021081611ec282403580ca111c1d88012803300d400c803c806b025c1cd80351e6e003e05980fb001e011201ac0b30aae012c032801f02a60dba014c0b7088e0192007c3870432003c1c44025818e4afc1f382bd03f201ba011d54703ee348a010c325063e0bc4b60401f80ca054c6f3401b80160e5a00cc07d072d004e044801c801b18347954005810a0012003c0d323b627fa002c007000a0194009804100ca04240638097039e0064005839b001a04ec0ad80ad1aaa05bc4af400d801638040069173018a01d200cc0650156) (q (ReplayFast.packedGroup 4 0x39f478780ed015e00146a5841b09362d82009c019010a002c009805e804f002c00c80850192017a011c00b003203d45bd401f8016584404280190936017a00dc0850016039200cc08500160d24034849b2772002c1a48069145200641668c5e8033002c1a4940d00d205a424480550012006422380048033022c61182f518c9002e00d801906fa003c01f83830112002c1508f7922da195c00f8773002e021404b83972b5a012c23e910b1b7e00ca00fc01906fa036200dc01906fa002c2378fb90ca20e6c00b80892b61006600d8019012e002c5a0401b8036025c00c8085003e123c632401f8062006e00c800f018e025c039834900450066042802d005e123c02f8349005e00b40428019091e28a200cc02f005a123c0148589005e009c007808500be081c00c914b2036114400b8085012e58b433d4019810a017c2c4800f002e0224005801f0686016c0da80190036459a018c0850692123c02f402f801e031c03994af0052003c0528589052e00b40428661005e240c47d80d709ae106c812851311e249842ea97b9121100be007808c805b003c063800b00aa00bc0168034805f01540639706805b002c02a8029010a00b402f8a0516c6070c2c482d508360a8c1a683410f6a1ecc4cc8b210e661ddc178837b1fe2030a016c00b04e9) (ReplayFast.packedGroup 3 0xd6458f82f100ee5cb419c400380160214001805e8003002c042805f004a002c042805f0002000e24d93f68003002c063808500be00b40058005010a033c087802101ca00a408f8a03000600342c48000800b021400580130056001400f801900be006cbd483550936047a00dc00b0032017c00d800b0032001402f802309362dda011c02300320ad4002802b216a004c178801105aa009a015c00b0056031c00c802d89362dfa015c01901bd00160058019010a017c002801b8936280a002c0190046006c013808500be070c00682d5000a1624014c00b00be024424d802b00122dba002c00b021e007c00980230032))) (q (ReplayFast.packedGroup 2 0x2140008005002a45341eb88f0801b002c000800d0006031c03880a5002601a4487890511f6162496987ab11e2498400c80851205006620d962101962422009c001011900360008e20800b016401c8da521d5000e000807106a20534000c00b00020354002400180160214001800106aa031c07a806916fe) (q (ReplayFast.packedGroup 1 0x294178805d121217640428903000e01541018009003a241c303813b007e3dcc00882391c0d001e0058006800b0004930400380024984005800d0006) (ReplayFast.packedGroup 0 0x12e005c007800100e20d2400280c70002000c48588f1121e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39023 : (runProg 6 (evenMask 217) (s39023,get4 s39023 0) p39023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h66 h69 h84 h90 h91 h96 h98 h99 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4239,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R Z5076 u84 84) u90 90),Z864,Z864⟩,⟨(R u71 Z2012 71),Z5576,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2866,Z6876,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z331 71),Z4691,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R Z5192 u84 84),Z1088,Z1088⟩,⟨(R Z2238 u108 108),(R Z5649 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7084,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z526,(R Z4830 u96 96),Z526,Z526⟩,⟨(R u91 Z1368 91),Z5290,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2450,Z5769,Z2450,Z2450⟩,⟨Z3498,Z7418,Z3498,Z3498⟩⟩,⟨⟨Z683,(R Z4924 u96 96),Z683,Z683⟩,⟨(R u98 Z1752 98),(R Z5382 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2675,Z6718,Z2675,Z2675⟩,⟨Z3780,Z7685,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4391,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5116 u84 84) u96 96),Z940,Z940⟩,⟨Z2052,(R Z5600 u96 96),Z2052,Z2052⟩,⟨(R (R Z2902 u54 54) u64 64),Z6899,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4751 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5223,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2258 44),Z5676,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7165,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u44 Z561 44),Z4848,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u91 Z1389 91),(R Z5331 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2509 57),Z5786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7480,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z4947 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5398 u90 90),Z1818,Z1818⟩,⟨Z2695,Z6751,Z2695,Z2695⟩,⟨Z3822,(R Z7767 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4463 u96 96),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z983,(R Z5134 u84 84),Z983,Z983⟩,⟨Z2073,(R Z5617 u96 96),Z2073,Z2073⟩,⟨(R u57 Z2941 57),Z6946,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4774,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R Z5243 u96 96),Z1177,Z1177⟩,⟨Z2334,Z5700,Z2334,Z2334⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩,⟨⟨(R Z597 u108 108),Z4872,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5347 u90 90) u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u98 Z2589 98),Z5813,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3675,Z7519,Z3675,Z3675⟩⟩,⟨⟨Z774,(R Z4986 u96 96),Z774,Z774⟩,⟨Z1879,(R Z5414 u90 90),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6794,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4599,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1058,(R Z5170 u84 84),Z1058,Z1058⟩,⟨(R u121 Z2121 121),(R Z5633 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R Z6996 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,(R Z4791 u90 90),Z473,Z473⟩,⟨Z1224,Z5270,Z1224,Z1224⟩,⟨Z2423,Z5742,Z2423,Z2423⟩,⟨Z3425,Z7340,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u69 69),Z4893,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1579 u27 27),(R Z5363 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2652,Z5851,Z2652,Z2652⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5057 u84 84) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5522,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2836,Z6824,Z2836,Z2836⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4275 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z5081 u84 84) u90 90),Z882,Z882⟩,⟨(R u71 Z2019 71),(R Z5588 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2873,Z6884,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z335 7),(R Z4733 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z5197 u90 90),Z1108,Z1108⟩,⟨(R u44 Z2246 44),Z5654,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7097 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4834 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),Z5300,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2454,Z5773,Z2454,Z2454⟩,⟨Z3505,(R Z7434 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4930,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z5386 u90 90),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2679,Z6731,Z2679,Z2679⟩,⟨Z3787,(R Z7695 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,(R Z4427 u96 96),Z141,Z141⟩,⟨(R u91 Z954 91),(R (R Z5120 u84 84) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2056,(R Z5605 u96 96),Z2056,Z2056⟩,⟨Z2910,Z6905,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z367 71),(R Z4756 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2262 44),Z5680,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7192 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z575,Z4857,Z575,Z575⟩,⟨(R u91 Z1393 91),(R Z5335 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2538 121),Z5794,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,Z7488,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),(R Z4951 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1838 44),(R Z5402 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2703,Z6755,Z2703,Z2703⟩,⟨Z3826,Z7840,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4487,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z995 u28 28),(R Z5144 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2078,(R Z5621 u96 96),Z2078,Z2078⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6957,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,Z5247,Z1189,Z1189⟩,⟨(R (R Z2344 u110 110) u125 125),Z5704,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3378,Z7284,Z3378,Z3378⟩⟩,⟨⟨Z620,Z4876,Z620,Z620⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5351 u90 90) u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2613,Z5817,Z2613,Z2613⟩,⟨Z3691,(R Z7529 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z783,(R Z4990 u96 96),Z783,Z783⟩,⟨Z1899,(R Z5509 u96 96),Z1899,Z1899⟩,⟨Z2764,Z6803,Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4623,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),(R Z5176 u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2136,(R Z5637 u96 96),Z2136,Z2136⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7025,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4795 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R Z1232 u96 96),Z5274,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2428,Z5750,Z2428,Z2428⟩,⟨Z3441,(R Z7357 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z651 u69 69),Z4901,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1594,(R Z5370 u90 90),Z1594,Z1594⟩,⟨(R u99 Z2658 99),Z5860,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3750,(R Z7595 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z817 1),(R Z5063 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1957 98),Z5542,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2851,Z6834,Z2851,Z2851⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4295 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5085 u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2030,(R Z5592 u96 96),Z2030,Z2030⟩,⟨Z2877,Z6888,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z339 7),Z4741,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5201 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u44 Z2250 44),Z5666,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u128 Z3244 128),Z7113,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z547,Z4838,Z547,Z547⟩,⟨(R u91 Z1377 91),Z5307,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2472 44),Z5777,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3519,Z7443,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4939 u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1797 99),(R Z5390 u90 90),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2683,Z6736,Z2683,Z2683⟩,⟨Z3800,Z7732,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z164,(R Z4437 u96 96),Z164,Z164⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5124 u84 84) u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2061,(R Z5609 u96 96),Z2061,Z2061⟩,⟨Z2914,Z6914,Z2914,Z2914⟩⟩,⟨⟨Z386,(R Z4762 u84 84),Z386,Z386⟩,⟨(R u71 Z1163 71),(R Z5235 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z5688,Z2295,Z2295⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨Z583,Z4863,Z583,Z583⟩,⟨Z1461,(R Z5339 u90 90),Z1461,Z1461⟩,⟨(R u121 Z2551 121),Z5799,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3616,Z7498,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),Z4977,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1850 99),(R Z5406 u90 90),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2715 u84 84),Z6774,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3830⟩⟩,⟨⟨⟨Z270,Z4527,Z270,Z270⟩,⟨Z1046,(R Z5150 u84 84),Z1046,Z1046⟩,⟨Z2082,(R Z5625 u96 96),Z2082,Z2082⟩,⟨(R u121 Z2961 121),Z6971,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z452,Z4782,Z452,Z452⟩,⟨Z1197,Z5251,Z1197,Z1197⟩,⟨Z2401,Z5708,Z2401,Z2401⟩,⟨Z3385,Z7302,Z3385,Z3385⟩⟩,⟨⟨Z628,Z4884,Z628,Z628⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5355 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2640,Z5837,Z2640,Z2640⟩,⟨Z3707,Z7564,Z3707,Z3707⟩⟩,⟨⟨Z795,Z5019,Z795,Z795⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5513 u96 96),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6808 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4647,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1075 u69 69),(R Z5182 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2189,(R Z5641 u96 96),Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z7043 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4813 u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5278,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2434,Z5755,Z2434,Z2434⟩,⟨Z3449,Z7390,Z3449,Z3449⟩⟩,⟨⟨(R u30 Z655 30),(R Z4907 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1603 u96 96),(R Z5374 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2667,Z5867,Z2667,Z2667⟩,⟨Z3757,Z7630,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z845 65),(R Z5067 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z5546,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R Z6843 u28 28),Z2855,Z2855⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4311 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5105 u84 84),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2042,(R Z5596 u96 96),Z2042,Z2042⟩,⟨Z2888,Z6892,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4746,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5205 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2254 44),Z5670,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3254,(R Z7134 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u44 Z553 44),Z4843,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u91 Z1384 91),(R (R Z5327 u90 90) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u128 Z2490 128),Z5782,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3546,(R Z7452 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z4943 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),(R Z5394 u90 90),(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨Z2690,Z6746,Z2690,Z2690⟩,⟨Z3806,(R Z7760 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z4447 u96 96),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z976,(R Z5129 u84 84),Z976,Z976⟩,⟨Z2069,(R Z5613 u96 96),Z2069,Z2069⟩,⟨(R u128 Z2924 128),Z6926,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4768 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5239 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5695,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z7222,Z3352,Z3352⟩⟩,⟨⟨Z593,Z4867,Z593,Z593⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5343 u90 90) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5803,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3663,Z7507,Z3663,Z3663⟩⟩,⟨⟨Z754,(R Z4982 u96 96),Z754,Z754⟩,⟨(R u98 Z1857 98),(R Z5410 u90 90),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2735,(R Z6783 u28 28),Z2735,Z2735⟩,Z3835⟩⟩,⟨⟨⟨Z293,Z4567,Z293,Z293⟩,⟨Z1051,(R Z5158 u84 84),Z1051,Z1051⟩,⟨(R u57 Z2095 57),(R Z5629 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6977,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z461,(R Z4787 u90 90),Z461,Z461⟩,⟨Z1203,Z5259,Z1203,Z1203⟩,⟨Z2411,Z5718,Z2411,Z2411⟩,⟨Z3413,Z7326,Z3413,Z3413⟩⟩,⟨⟨Z635,Z4888,Z635,Z635⟩,⟨Z1557,(R Z5359 u90 90),Z1557,Z1557⟩,⟨Z2646,Z5842,Z2646,Z2646⟩,⟨Z3725,Z7573,Z3725,Z3725⟩⟩,⟨⟨(R Z805 u96 96),Z5039,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1924,(R Z5517 u96 96),Z1924,Z1924⟩,⟨Z2827,Z6817,Z2827,Z2827⟩,Z3885⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4665,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R Z5187 u84 84),Z1079,Z1079⟩,⟨(R u99 Z2232 99),(R Z5645 u96 96),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4826 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1280 121),Z5283,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2441,Z5759,Z2441,Z2441⟩,⟨Z3472,Z7406,Z3472,Z3472⟩⟩,⟨⟨(R u30 Z664 30),(R Z4916 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),(R Z5378 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2671,Z5872,Z2671,Z2671⟩,⟨Z3763,(R Z7649 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z5558,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,Z6851,Z2862,Z2862⟩,(R Z4203 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4259 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R (R Z5078 u84 84) u90 90),Z875,Z875⟩,⟨(R u71 Z2013 71),Z5577,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2868,Z6877,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z332 71),Z4711,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1090 30),(R Z5194 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u44 Z2243 44),(R Z5650 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3211,(R Z7085 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z529 91),(R Z4831 u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1369 91),Z5292,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2451,Z5770,Z2451,Z2451⟩,⟨Z3500,Z7421,Z3500,Z3500⟩⟩,⟨⟨Z689,Z4925,Z689,Z689⟩,⟨(R u98 Z1755 98),(R Z5383 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2676,Z6719,Z2676,Z2676⟩,⟨Z3782,(R Z7691 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4399,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u27 27),(R (R Z5117 u84 84) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2053,(R Z5601 u96 96),Z2053,Z2053⟩,⟨(R Z2903 u64 64),Z6900,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4752 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5225,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2259 44),Z5677,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7176,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u44 Z564 44),Z4850,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u91 Z1390 91),(R Z5332 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2512 57),Z5787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7481,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R Z4948 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1835 44),(R Z5399 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2697,Z6752,Z2697,Z2697⟩,⟨Z3823,(R Z7768 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4467 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R Z5135 u84 84),Z986,Z986⟩,⟨Z2074,(R Z5618 u96 96),Z2074,Z2074⟩,⟨(R u57 Z2945 57),Z6947,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4775,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5244 u96 96),Z1182,Z1182⟩,⟨Z2336,Z5701,Z2336,Z2336⟩,⟨Z3373,Z7235,Z3373,Z3373⟩⟩,⟨⟨(R Z598 u108 108),Z4873,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5348 u90 90) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u98 Z2596 98),Z5814,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3677,Z7520,Z3677,Z3677⟩⟩,⟨⟨Z777,(R Z4987 u96 96),Z777,Z777⟩,⟨Z1894,(R Z5415 u90 90),Z1894,Z1894⟩,⟨Z2757,Z6795,Z2757,Z2757⟩,Z3860⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4607,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1060,(R Z5172 u84 84),Z1060,Z1060⟩,⟨(R u121 Z2125 121),(R Z5634 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R Z6999 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z479,(R Z4792 u90 90),Z479,Z479⟩,⟨(R (R Z1229 u84 84) u96 96),Z5271,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2425,Z5746,Z2425,Z2425⟩,⟨Z3427,Z7341,Z3427,Z3427⟩⟩,⟨⟨(R Z647 u69 69),Z4895,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u91 Z1590 91),(R Z5364 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u99 Z2655 99),Z5852,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z810 u96 96),(R Z5059 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5523,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2839,Z6826,Z2839,Z2839⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4279 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,(R (R Z5082 u84 84) u90 90),Z885,Z885⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5589 u96 96),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2874,Z6885,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z336 7),Z4734,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z5198 u90 90),Z1114,Z1114⟩,⟨(R u44 Z2247 44),Z5656,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7102,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4835 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1374 91),Z5302,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u44 Z2459 44),Z5774,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3506,Z7439,Z3506,Z3506⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4935,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z5387 u90 90),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2680,Z6733,Z2680,Z2680⟩,⟨Z3789,(R Z7696 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z161,(R Z4429 u96 96),Z161,Z161⟩,⟨Z956,(R (R Z5121 u84 84) u96 96),Z956,Z956⟩,⟨Z2057,(R Z5606 u96 96),Z2057,Z2057⟩,⟨Z2911,Z6906,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z368 71),(R Z4758 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5232,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2264 44),Z5683,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7197,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z577,Z4859,Z577,Z577⟩,⟨(R u91 Z1430 91),(R Z5336 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2542 121),Z5796,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7490,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z740 71),(R Z4966 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 (R u98 Z1845 98) 99),(R Z5403 u90 90),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2704,Z6759,Z2704,Z2704⟩,⟨Z3827,Z7846,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z247,Z4499,Z247,Z247⟩,⟨(R Z996 u28 28),(R Z5146 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2079,(R Z5622 u96 96),Z2079,Z2079⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4779,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,Z5248,Z1191,Z1191⟩,⟨(R (R Z2345 u110 110) u125 125),Z5705,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,Z7285,Z3380,Z3380⟩⟩,⟨⟨Z621,Z4877,Z621,Z621⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5352 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2620,Z5821,Z2620,Z2620⟩,⟨Z3692,(R Z7530 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z785,Z4995,Z785,Z785⟩,⟨Z1900,(R Z5510 u96 96),Z1900,Z1900⟩,⟨(R (R Z2766 u118 118) u125 125),Z6804,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4627,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u69 69),(R Z5178 u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5638 u96 96),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7026,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4796 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5275,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2429,Z5751,Z2429,Z2429⟩,⟨Z3443,(R Z7360 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z652,Z4902,Z652,Z652⟩,⟨Z1595,(R Z5371 u90 90),Z1595,Z1595⟩,⟨(R u99 Z2659 99),Z5864,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3752,(R Z7596 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),(R Z5064 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1963 98),Z5543,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2852,Z6837,Z2852,Z2852⟩,(R (R Z4137 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4299 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5086 u84 84) u90 90),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z2032,(R Z5593 u96 96),Z2032,Z2032⟩,⟨Z2878,Z6889,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4742,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5202 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2251 44),Z5667,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u128 Z3245 128),Z7123,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z548,Z4839,Z548,Z548⟩,⟨(R u91 Z1378 91),Z5310,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5778,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3522,(R Z7447 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R Z4940 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1799 99),(R Z5391 u90 90),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2684,Z6737,Z2684,Z2684⟩,⟨Z3801,(R Z7735 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z165,(R Z4439 u96 96),Z165,Z165⟩,⟨Z971,(R (R Z5125 u84 84) u96 96),Z971,Z971⟩,⟨Z2062,(R Z5610 u96 96),Z2062,Z2062⟩,⟨(R u128 Z2921 128),Z6918,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z387,(R Z4763 u84 84),Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5236 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z5689,Z2310,Z2310⟩,⟨Z3328,Z7210,Z3328,Z3328⟩⟩,⟨⟨Z584,Z4864,Z584,Z584⟩,⟨Z1484,(R (R Z5340 u90 90) u96 96),Z1484,Z1484⟩,⟨(R Z2556 u97 97),Z5800,(R Z2556 u97 97),(R Z2556 u97 97)⟩,⟨Z3619,Z7499,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),(R Z4979 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1851 99),(R Z5407 u90 90),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2717 u84 84),Z6779,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3831⟩⟩,⟨⟨⟨Z287,Z4539,Z287,Z287⟩,⟨Z1047,(R Z5153 u84 84),Z1047,Z1047⟩,⟨Z2083,(R Z5626 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,Z4783,Z453,Z453⟩,⟨Z1198,Z5253,Z1198,Z1198⟩,⟨Z2402,Z5710,Z2402,Z2402⟩,⟨Z3386,Z7314,Z3386,Z3386⟩⟩,⟨⟨Z629,Z4885,Z629,Z629⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5356 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u99 Z2642 99),Z5838,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3708,Z7566,Z3708,Z3708⟩⟩,⟨⟨Z797,Z5022,Z797,Z797⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5514 u96 96),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2771 u125 125),Z6813,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5183 u84 84),Z1076,Z1076⟩,⟨(R u44 Z2196 44),(R Z5642 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7048,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z515,Z4817,Z515,Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5279,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2438,Z5756,Z2438,Z2438⟩,⟨Z3469,Z7391,Z3469,Z3469⟩⟩,⟨⟨Z657,(R (R Z4908 u84 84) u96 96),Z657,Z657⟩,⟨(R u30 Z1608 30),(R Z5375 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2668,Z5868,Z2668,Z2668⟩,⟨Z3758,Z7632,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z847 65),(R Z5068 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z5549,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,(R Z6845 u28 28),Z2856,Z2856⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4371 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5111 u84 84),Z917,Z917⟩,⟨Z2044,(R Z5597 u96 96),Z2044,Z2044⟩,⟨Z2897,Z6895,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4748,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5206 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2255 44),Z5671,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3256,Z7143,Z3256,Z3256⟩⟩,⟨⟨(R u44 Z555 44),Z4845,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u91 Z1385 91),(R Z5328 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u128 Z2500 128),Z5783,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3547,Z7456,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R Z4944 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),(R Z5395 u90 90),(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨Z2691,Z6748,Z2691,Z2691⟩,⟨Z3808,(R Z7761 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4451 u96 96),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z977,(R Z5131 u84 84),Z977,Z977⟩,⟨Z2070,(R Z5614 u96 96),Z2070,Z2070⟩,⟨(R Z2927 u118 118),Z6934,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z4770,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5240 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5696,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩,⟨⟨(R Z594 u108 108),Z4868,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5344 u90 90) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2584 u34 34) u58 58),Z5806,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3670,(R Z7512 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z758,(R Z4983 u96 96),Z758,Z758⟩,⟨(R u98 Z1860 98),(R Z5411 u90 90),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6788,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4579,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1053,(R Z5162 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2112 121),(R Z5630 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6979,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z462,(R Z4788 u90 90),Z462,Z462⟩,⟨Z1205,Z5264,Z1205,Z1205⟩,⟨Z2413,Z5719,Z2413,Z2413⟩,⟨Z3415,(R Z7333 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z637,Z4889,Z637,Z637⟩,⟨Z1563,(R Z5360 u90 90),Z1563,Z1563⟩,⟨(R u99 Z2647 99),Z5844,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3727,(R Z7578 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z806,Z5040,Z806,Z806⟩,⟨Z1928,(R Z5518 u96 96),Z1928,Z1928⟩,⟨Z2828,Z6818,Z2828,Z2828⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4671,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1081 30),(R Z5188 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u99 Z2233 99),(R Z5646 u96 96),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u128 Z3102 128),Z7077,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4827 u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u30 Z1293 30),Z5284,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2443,Z5760,Z2443,Z2443⟩,⟨Z3475,Z7409,Z3475,Z3475⟩⟩,⟨⟨(R u30 Z669 30),(R Z4917 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5379 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2672,Z6713,Z2672,Z2672⟩,⟨Z3775,(R Z7650 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z854 65),(R Z5072 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z5566,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z6854,Z2863,Z2863⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5079 u84 84) u90 90),Z877,Z877⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5580,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2869,Z6881,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4719,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1103,(R (R Z5195 u90 90) u96 96),Z1103,Z1103⟩,⟨(R u44 Z2244 44),(R Z5651 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3231,Z7090,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z531 91),(R Z4832 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1370 91),Z5296,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2452,Z5771,Z2452,Z2452⟩,⟨Z3501,(R Z7424 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),Z4927,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z5384 u90 90),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2677,Z6720,Z2677,Z2677⟩,⟨Z3784,(R Z7692 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4407,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u27 27),(R (R Z5118 u84 84) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2054,(R Z5603 u96 96),Z2054,Z2054⟩,⟨(R (R Z2904 u54 54) u64 64),Z6901,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4754 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5227,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2260 44),Z5678,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7182,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z573,Z4853,Z573,Z573⟩,⟨(R u91 Z1391 91),(R Z5333 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2518 57),Z5788,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,Z7482,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z733 71),(R Z4949 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1836 44),(R Z5400 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2698,Z6753,Z2698,Z2698⟩,⟨Z3824,Z7788,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4471,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z5136 u84 84),Z989,Z989⟩,⟨Z2075,(R Z5619 u96 96),Z2075,Z2075⟩,⟨(R u57 Z2946 57),Z6950,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4776,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1183,(R Z5245 u96 96),Z1183,Z1183⟩,⟨Z2339,Z5702,Z2339,Z2339⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4874,Z599,Z599⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5349 u90 90) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u98 Z2602 98),Z5815,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3689,Z7521,Z3689,Z3689⟩⟩,⟨⟨Z779,(R Z4988 u96 96),Z779,Z779⟩,⟨Z1895,(R Z5416 u90 90),Z1895,Z1895⟩,⟨Z2758,(R Z6796 u28 28),Z2758,Z2758⟩,Z3861⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4611,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1062,(R Z5173 u84 84),Z1062,Z1062⟩,⟨(R u121 Z2128 121),(R Z5635 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z7003,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4793 u90 90),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5272,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2426,Z5748,Z2426,Z2426⟩,⟨Z3428,Z7347,Z3428,Z3428⟩⟩,⟨⟨(R Z649 u69 69),Z4897,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u91 Z1591 91),(R Z5366 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2656 99),Z5854,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3738,(R Z7592 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z811,(R (R Z5060 u84 84) u96 96),Z811,Z811⟩,⟨(R u98 Z1951 98),Z5525,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2848,Z6827,Z2848,Z2848⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4283 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,(R (R Z5083 u84 84) u90 90),Z887,Z887⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5590 u96 96),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2875,Z6886,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z337 7),(R Z4735 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z5199 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2248 44),Z5663,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7105,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u67 67),(R Z4836 u96 96),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u91 Z1375 91),Z5303,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 Z2461 44),Z5775,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3512,Z7441,Z3512,Z3512⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4936,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R Z5388 u90 90),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2681,Z6734,Z2681,Z2681⟩,⟨Z3793,Z7700,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z162,(R Z4431 u96 96),Z162,Z162⟩,⟨(R u91 Z958 91),(R (R Z5122 u84 84) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2058,(R Z5607 u96 96),Z2058,Z2058⟩,⟨(R u128 Z2912 128),Z6908,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4759 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5233,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2266 44),Z5686,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7200,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z578,Z4861,Z578,Z578⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5337 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2544 121),Z5797,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),Z4970,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u98 Z1847 98) 99),(R Z5404 u90 90),(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨Z2706,Z6762,Z2706,Z2706⟩,⟨Z3828,Z7848,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z268,Z4511,Z268,Z268⟩,⟨Z1023,(R Z5148 u84 84),Z1023,Z1023⟩,⟨Z2080,(R Z5623 u96 96),Z2080,Z2080⟩,⟨(R u121 Z2956 121),Z6966,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4780,Z436,Z436⟩,⟨Z1193,Z5249,Z1193,Z1193⟩,⟨(R (R Z2346 u110 110) u125 125),Z5706,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z7295,Z3382,Z3382⟩⟩,⟨⟨Z625,Z4882,Z625,Z625⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5353 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2634 u35 35),Z5825,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3694,Z7534,Z3694,Z3694⟩⟩,⟨⟨Z788,Z5014,Z788,Z788⟩,⟨Z1905,(R Z5511 u96 96),Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),Z6805,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4635,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1073 u69 69),(R Z5180 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u98 Z2171 98),(R Z5639 u96 96),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z3056 121),Z7038,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4797 u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5276,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2431,Z5752,Z2431,Z2431⟩,⟨Z3445,Z7365,Z3445,Z3445⟩⟩,⟨⟨Z653,(R Z4904 u84 84),Z653,Z653⟩,⟨(R u91 Z1597 91),(R Z5372 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,Z5865,Z2661,Z2661⟩,⟨Z3754,Z7625,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z840 65),(R Z5065 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5544,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2853,Z6838,Z2853,Z2853⟩,(R Z4177 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4303 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2038,(R Z5594 u96 96),Z2038,Z2038⟩,⟨Z2884,Z6890,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),Z4744,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5203 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2252 44),Z5668,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u128 Z3246 128),Z7126,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u44 Z550 44),Z4840,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u91 Z1379 91),Z5311,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u128 Z2488 128),Z5779,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3524,(R Z7448 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R Z4941 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1808 99),(R Z5392 u90 90),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2685,(R Z6738 u28 28),Z2685,Z2685⟩,⟨Z3803,(R Z7754 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z166,(R Z4443 u96 96),Z166,Z166⟩,⟨Z973,(R (R Z5126 u84 84) u96 96),Z973,Z973⟩,⟨Z2067,(R Z5611 u96 96),Z2067,Z2067⟩,⟨(R u128 Z2922 128),Z6920,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4764 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5237 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5691,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3335,Z7213,Z3335,Z3335⟩⟩,⟨⟨Z586,Z4865,Z586,Z586⟩,⟨Z1487,(R (R Z5341 u90 90) u96 96),Z1487,Z1487⟩,⟨Z2560,Z5801,Z2560,Z2560⟩,⟨Z3620,Z7500,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),(R Z4980 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1854 99),(R Z5408 u90 90),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2718 u84 84),Z6780,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3832⟩⟩,⟨⟨⟨Z288,Z4543,Z288,Z288⟩,⟨Z1049,(R Z5155 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5627 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z456,(R Z4785 u90 90),Z456,Z456⟩,⟨Z1200,Z5256,Z1200,Z1200⟩,⟨Z2404,Z5711,Z2404,Z2404⟩,⟨Z3388,Z7318,Z3388,Z3388⟩⟩,⟨⟨Z631,Z4886,Z631,Z631⟩,⟨Z1553,(R Z5357 u90 90),Z1553,Z1553⟩,⟨Z2644,Z5840,Z2644,Z2644⟩,⟨Z3710,(R Z7568 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z799,Z5036,Z799,Z799⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5515 u96 96),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2825,Z6815,Z2825,Z2825⟩,Z3883⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4659,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5184 u84 84),Z1077,Z1077⟩,⟨(R u99 Z2226 99),(R Z5643 u96 96),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7051,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4819,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5281,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2439,Z5757,Z2439,Z2439⟩,⟨Z3470,Z7398,Z3470,Z3470⟩⟩,⟨⟨(R u30 Z660 30),(R Z4914 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1609 30),(R Z5376 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2669,Z5869,Z2669,Z2669⟩,⟨Z3759,(R Z7633 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R Z5069 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z5552,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,(R Z6846 u28 28),Z2857,Z2857⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4379,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R Z5113 u84 84),Z924,Z924⟩,⟨Z2046,(R Z5598 u96 96),Z2046,Z2046⟩,⟨(R (R Z2899 u54 54) u64 64),Z6896,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4749,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5207 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2256 44),Z5672,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3257,Z7160,Z3257,Z3257⟩⟩,⟨⟨Z557,Z4846,Z557,Z557⟩,⟨(R u91 Z1386 91),(R Z5329 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5784,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3550,Z7458,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4945 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5396 u90 90),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2693,Z6749,Z2693,Z2693⟩,⟨Z3809,(R Z7762 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R Z4455 u96 96),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z980,(R Z5132 u84 84),Z980,Z980⟩,⟨Z2071,(R Z5615 u96 96),Z2071,Z2071⟩,⟨(R u57 Z2939 57),(R Z6936 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4771 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5241 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),Z5698,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,Z7229,Z3355,Z3355⟩⟩,⟨⟨(R Z595 u108 108),Z4869,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5345 u90 90) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z5810,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3671,Z7513,Z3671,Z3671⟩⟩,⟨⟨Z770,(R Z4984 u96 96),Z770,Z770⟩,⟨Z1863,(R Z5412 u90 90),Z1863,Z1863⟩,⟨(R (R Z2741 u54 54) u61 61),Z6791,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4587,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1054,(R Z5163 u84 84),Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R Z5631 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6983,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z467,(R Z4789 u90 90),Z467,Z467⟩,⟨Z1207,Z5266,Z1207,Z1207⟩,⟨Z2415,Z5723,Z2415,Z2415⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨Z641,Z4890,Z641,Z641⟩,⟨(R Z1574 u27 27),(R Z5361 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u99 Z2649 99),Z5846,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3729,Z7583,Z3729,Z3729⟩⟩,⟨⟨(R Z807 u96 96),Z5041,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5519 u96 96),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2830,(R Z6819 u28 28),Z2830,Z2830⟩,(R Z3999 u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4679,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R Z5190 u84 84),Z1082,Z1082⟩,⟨Z2234,(R Z5647 u96 96),Z2234,Z2234⟩,⟨(R u128 Z3104 128),Z7080,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z523,(R Z4828 u96 96),Z523,Z523⟩,⟨(R u30 Z1305 30),Z5288,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2448,Z5764,Z2448,Z2448⟩,⟨Z3489,Z7412,Z3489,Z3489⟩⟩,⟨⟨Z679,(R Z4920 u84 84),Z679,Z679⟩,⟨(R u98 Z1749 98),(R Z5380 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2673,Z6714,Z2673,Z2673⟩,⟨Z3776,Z7675,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5074 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z5567,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z6869,Z2864,Z2864⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4271 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5080 u84 84) u90 90),Z879,Z879⟩,⟨(R u71 Z2018 71),(R Z5587 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2872,Z6883,Z2872,Z2872⟩⟩,⟨⟨Z334,Z4727,Z334,Z334⟩,⟨Z1105,(R Z5196 u90 90),Z1105,Z1105⟩,⟨(R u44 Z2245 44),(R Z5652 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7096,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z532,(R Z4833 u96 96),Z532,Z532⟩,⟨(R u91 Z1372 91),Z5297,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2453,Z5772,Z2453,Z2453⟩,⟨Z3503,Z7429,Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4928,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z5385 u90 90),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2678,Z6729,Z2678,Z2678⟩,⟨Z3786,(R Z7694 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4411,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z5119 u84 84) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2055,(R Z5604 u96 96),Z2055,Z2055⟩,⟨(R u128 Z2909 128),Z6903,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4755 u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5228,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2261 44),Z5679,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7188,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z574,Z4854,Z574,Z574⟩,⟨(R u91 Z1392 91),(R Z5334 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2535 121),Z5790,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7486,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R Z4950 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1837,(R Z5401 u90 90),Z1837,Z1837⟩,⟨Z2700,(R Z6754 u28 28),Z2700,Z2700⟩,⟨Z3825,Z7834,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4485,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),(R Z5141 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2077,(R Z5620 u96 96),Z2077,Z2077⟩,⟨(R u57 Z2947 57),Z6954,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4777,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1187,(R Z5246 u96 96),Z1187,Z1187⟩,⟨(R (R Z2342 u110 110) u125 125),Z5703,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3376,(R Z7252 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z615,Z4875,Z615,Z615⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5350 u90 90) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5816,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3690,(R Z7526 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z780,(R Z4989 u96 96),Z780,Z780⟩,⟨Z1897,(R Z5417 u90 90),Z1897,Z1897⟩,⟨Z2761,Z6801,Z2761,Z2761⟩,Z3862⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4619,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,(R Z5175 u84 84),Z1067,Z1067⟩,⟨(R Z2131 u97 97),(R Z5636 u96 96),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u121 Z3047 121),Z7024,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4794 u90 90),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1231 u84 84),Z5273,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2427,Z5749,Z2427,Z2427⟩,⟨Z3430,Z7348,Z3430,Z3430⟩⟩,⟨⟨(R Z650 u69 69),Z4900,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u91 Z1592 91),(R Z5369 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2657,Z5855,Z2657,Z2657⟩,⟨Z3739,(R Z7594 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R Z5061 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z5527,Z1954,Z1954⟩,⟨Z2850,(R Z6829 u28 28),Z2850,Z2850⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4291 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R Z5084 u84 84) u90 90),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z5591 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2876,Z6887,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z338 7),(R Z4738 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5200 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u44 Z2249 44),Z5665,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u128 Z3242 128),(R Z7108 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z546,(R Z4837 u96 96),Z546,Z546⟩,⟨(R u91 Z1376 91),Z5306,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2463,Z5776,Z2463,Z2463⟩,⟨Z3517,Z7442,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4938 u90 90),Z705,Z705⟩,⟨(R u99 Z1796 99),(R Z5389 u90 90),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2682,Z6735,Z2682,Z2682⟩,⟨Z3799,Z7725,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z163,(R Z4435 u96 96),Z163,Z163⟩,⟨(R u91 Z961 91),(R (R Z5123 u84 84) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2059,(R Z5608 u96 96),Z2059,Z2059⟩,⟨(R u128 Z2913 128),Z6912,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4761 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5234,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2267 44),Z5687,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨Z580,Z4862,Z580,Z580⟩,⟨Z1447,(R Z5338 u90 90),Z1447,Z1447⟩,⟨(R u121 Z2548 121),Z5798,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7496,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),Z4973,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u98 Z1848 98) 99),(R Z5405 u90 90),(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨(R Z2714 u84 84),Z6767,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3829,Z7852,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z269,Z4523,Z269,Z269⟩,⟨Z1044,(R Z5149 u84 84),Z1044,Z1044⟩,⟨Z2081,(R Z5624 u96 96),Z2081,Z2081⟩,⟨(R u121 Z2957 121),Z6969,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4781,Z440,Z440⟩,⟨Z1195,Z5250,Z1195,Z1195⟩,⟨(R Z2347 u125 125),Z5707,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7297 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z626,Z4883,Z626,Z626⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5354 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2635,Z5827,Z2635,Z2635⟩,⟨Z3696,Z7559,Z3696,Z3696⟩⟩,⟨⟨Z791,Z5018,Z791,Z791⟩,⟨Z1911,(R Z5512 u96 96),Z1911,Z1911⟩,⟨(R (R Z2769 u118 118) u125 125),Z6807,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4639,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1074 u69 69),(R Z5181 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5640 u96 96),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7042,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z493,(R Z4798 u90 90),Z493,Z493⟩,⟨Z1235,Z5277,Z1235,Z1235⟩,⟨Z2432,Z5754,Z2432,Z2432⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R Z4905 u84 84) u90 90),Z654,Z654⟩,⟨(R u91 Z1598 91),(R Z5373 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2666,Z5866,Z2666,Z2666⟩,⟨Z3756,Z7626,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R Z5066 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z5545,Z1977,Z1977⟩,⟨Z2854,(R Z6842 u28 28),Z2854,Z2854⟩,(R Z4179 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z4307 u90 90),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5102 u84 84) u96 96),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z2041,(R Z5595 u96 96),Z2041,Z2041⟩,⟨Z2885,(R Z6891 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),Z4745,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5204 u90 90),Z1129,Z1129⟩,⟨(R u44 Z2253 44),Z5669,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u128 Z3247 128),(R Z7132 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z551,Z4842,Z551,Z551⟩,⟨(R u91 Z1381 91),Z5312,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2489,Z5780,Z2489,Z2489⟩,⟨Z3545,(R Z7450 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R Z4942 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z5393 u90 90),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2686,Z6743,Z2686,Z2686⟩,⟨Z3805,(R Z7756 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z185,(R Z4445 u96 96),Z185,Z185⟩,⟨Z974,(R Z5128 u84 84),Z974,Z974⟩,⟨Z2068,(R Z5612 u96 96),Z2068,Z2068⟩,⟨Z2923,(R Z6922 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u1 Z392 1),(R Z4765 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5238 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5692,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z589,Z4866,Z589,Z589⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5342 u90 90) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z5802,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3661,Z7503,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z751 71),(R Z4981 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1856 98),(R Z5409 u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2719,Z6782,Z2719,Z2719⟩,Z3833⟩⟩,⟨⟨⟨Z289,Z4551,Z289,Z289⟩,⟨Z1050,(R Z5156 u84 84),Z1050,Z1050⟩,⟨(R u57 Z2089 57),(R Z5628 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6976,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z459,(R (R Z4786 u90 90) u96 96),Z459,Z459⟩,⟨Z1201,Z5257,Z1201,Z1201⟩,⟨Z2407,Z5715,Z2407,Z2407⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z632,Z4887,Z632,Z632⟩,⟨Z1556,(R Z5358 u90 90),Z1556,Z1556⟩,⟨(R u99 Z2645 99),Z5841,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3713,Z7572,Z3713,Z3713⟩⟩,⟨⟨Z802,Z5037,Z802,Z802⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5516 u96 96),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2826,Z6816,Z2826,Z2826⟩,Z3884⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1078 30),(R Z5185 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u99 Z2230 99),(R Z5644 u96 96),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3071,Z7063,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u27 27),Z4820,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),Z5282,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2440,Z5758,Z2440,Z2440⟩,⟨Z3471,Z7400,Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z4915 u84 84),Z663,Z663⟩,⟨Z1614,(R Z5377 u90 90),Z1614,Z1614⟩,⟨Z2670,Z5871,Z2670,Z2670⟩,⟨Z3762,Z7634,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),(R Z5070 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z5553,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,(R Z6847 u28 28),Z2858,Z2858⟩,(R Z4201 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4383,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u27 27),(R (R Z5115 u84 84) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2047,(R Z5599 u96 96),Z2047,Z2047⟩,⟨(R (R Z2900 u54 54) u64 64),Z6898,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4750,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5222 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2257 44),Z5673,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3263 u125 125),Z7164,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u44 Z559 44),Z4847,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u91 Z1388 91),(R Z5330 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2507,Z5785,Z2507,Z2507⟩,⟨Z3564,Z7459,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),(R Z5397 u90 90),(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨Z2694,Z6750,Z2694,Z2694⟩,⟨Z3821,(R Z7766 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R Z4459 u96 96),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨Z982,(R Z5133 u84 84),Z982,Z982⟩,⟨Z2072,(R Z5616 u96 96),Z2072,Z2072⟩,⟨(R u57 Z2940 57),Z6941,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4772,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R Z5242 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2332,Z5699,Z2332,Z2332⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩,⟨⟨(R Z596 u108 108),Z4870,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1499 u125 125),(R (R Z5346 u90 90) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z5812,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3672,Z7517,Z3672,Z3672⟩⟩,⟨⟨Z771,(R Z4985 u96 96),Z771,Z771⟩,⟨Z1871,(R Z5413 u90 90),Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z6793,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4595,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1056,(R Z5169 u84 84),Z1056,Z1056⟩,⟨(R u121 Z2119 121),(R Z5632 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6987,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,(R Z4790 u90 90),Z470,Z470⟩,⟨Z1212,Z5268,Z1212,Z1212⟩,⟨Z2417,Z5736,Z2417,Z2417⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩,⟨⟨Z644,Z4891,Z644,Z644⟩,⟨(R Z1578 u27 27),(R Z5362 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u99 Z2651 99),Z5848,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3733,Z7586,Z3733,Z3733⟩⟩,⟨⟨(R Z808 u96 96),Z5042,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5520 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2834,Z6820,Z2834,Z2834⟩,Z4023⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4683,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1087 30),(R Z5191 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u99 Z2235 99),(R Z5648 u96 96),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u128 Z3115 128),Z7082,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4829 u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5289,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2449,Z5768,Z2449,Z2449⟩,⟨Z3491,(R Z7413 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z680,(R Z4921 u90 90),Z680,Z680⟩,⟨(R u98 Z1750 98),(R Z5381 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2674,Z6717,Z2674,Z2674⟩,⟨Z3778,Z7676,Z3778,Z3778⟩⟩,⟨⟨Z859,(R (R (R Z5075 u84 84) u90 90) u96 96),Z859,Z859⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5575,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2865,Z6875,Z2865,Z2865⟩,Z4223⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39023 ok39023)
