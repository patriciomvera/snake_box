import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353386082332) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 7896026213243641315372) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263389532354) (lf 1103496268921569316) (lf 113263389532354) (lf 113263389532354)) (lf 1153054011731837136)) (node (node (lf 352267) (lf 1026940570868416602) (lf 352267) (lf 352267)) (node (lf 129753983303820) (lf 8265123228703135580212) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206673) (lf 666609713886167052) (lf 15101206673) (lf 15101206673)) (lf 1720444884563640382)) (node (node (lf 12013756563) (lf 9371900836136794882072) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 9371954912317672259668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 936859785516154954) (lf 121510733373595) (lf 121510733373595)) (lf 3260715)) (node (node (lf 828746454143238280) (lf 954875276826345500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 1103469878763061256) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918) (lf 3457381))) (node (node (node (lf 1204359) (lf 918828891043889196) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 9371954890327439704108) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 16443179056) (lf 114912724082829) (lf 114912724082829)) (lf 2023651)) (node (node (lf 253969) (lf 1117024657037197319) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 9150611980239078457396) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 765688909446594572) (lf 14698569923) (lf 14698569923)) (lf 3187075)) (node (node (lf 117110136283269) (lf 9371954879332323426328) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 9150566962934502342742) (lf 16711622837) (lf 16711622837)) (lf 69825498701911) (lf 3522871)) (node (node (lf 10477894764999764770828) (lf 1117009263874179100) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940565911115702276) (lf 1103472078054785036) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 66528037642343) (lf 3162479))) (node (node (node (lf 4630814725) (lf 1026919677798285319) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 7896026217641687826484) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 134702925938750) (lf 5302214727) (lf 5302214727)) (lf 8523800679)) (node (node (lf 1695903) (lf 6641602569237720039448) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 9371909859828724056118) (lf 12282388643) (lf 12282388643)) (node (lf 6376054855) (lf 828750302432985110) (lf 6376054855) (lf 6376054855)) (lf 3293453)) (node (node (lf 118208171548823) (lf 963864884028997660) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 9372026971011221946454) (lf 1564735) (lf 1564735)) (lf 140752589652128) (lf 3293511)) (node (node (lf 12819095707) (lf 1026943867054456860) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 134700106907668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941) (lf 3424633))) (node (node (node (lf 581639) (lf 1116992772206690358) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 5534689829625983565832) (lf 62128917192721) (lf 62128917192721)) (lf 2039929)) (node (node (lf 14026940557) (lf 810731502924365848) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1035940071595622476) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272537) (lf 101166210596902) (lf 6510272537) (lf 6510272537)) (lf 3195163)) (node (node (lf 18143619751945) (lf 1035926877187244060) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 9150621013826612281444) (lf 12819292319) (lf 12819292319)) (lf 55531981545509) (lf 3490133)) (node (node (lf 2617548835) (lf 139646433312796) (lf 2617548835) (lf 2617548835)) (node (lf 13356277897) (lf 134700510019610) (lf 13356277897) (lf 13356277897)) (lf 140203773452495) (lf 810731504870522904)))) (node (node (node (node (lf 548869) (lf 9060565020) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 8855355984270085161004) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 134702523793446) (lf 1679437) (lf 1679437)) (lf 140753663541456)) (node (node (lf 80999653353768227677749252) (lf 1117015860944044043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8855419039062914973748) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (lf 140754603131070)) (node (node (lf 29139004497941) (lf 8486466127796380549144) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1035944469642133588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960977551514) (lf 130854232637534) (lf 120960977551514) (lf 120960977551514)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 1035940071326973980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 134699301601288) (lf 14161600707) (lf 14161600707)) (lf 127008828350631) (lf 3424615))) (node (node (node (lf 1597587) (lf 981879282806915083) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 9150611975841031946284) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 134704133701680) (lf 121510062301325) (lf 121510062301325)) (lf 1859763)) (node (node (lf 647179) (lf 819738698689249304) (lf 647179) (lf 647179)) (node (lf 1369155862660497452) (lf 9150620987438333214772) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5704933397) (lf 936849886958714892) (lf 5704933397) (lf 5704933397)) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 9150611964845915668504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 9150593984532266614870) (lf 16711622809) (lf 16711622809)) (lf 105784551419033653416149022) (lf 3309887)) (node (node (lf 4228128799) (lf 1026938369496236060) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 134702523580428) (lf 117111747289283) (lf 117111747289283)) (lf 1621361844068098150) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1035926877187244043) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 9150404814656219037748) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 1103512763743715396) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 1140957193) (lf 8264916047727113371672) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 9371981917422762115126) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 828753601639006240) (lf 118211661586583) (lf 118211661586583)) (lf 3260687)) (node (node (lf 118209782210711) (lf 1035922479140667420) (lf 118209782210711) (lf 118209782210711)) (node (lf 1432213954964602910) (lf 1117012562409242714) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 1859683) (lf 3375437)) (node (node (lf 10625473221738958618640) (lf 1117015860944044060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736550504384708614) (lf 1103490770289606676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1957999) (lf 3187075))) (node (node (node (lf 1630343) (lf 1035940071326973963) (lf 1630343) (lf 1630343)) (node (lf 3020251173) (lf 954862084163272756) (lf 3020251173) (lf 3020251173)) (node (lf 14027448525) (lf 828744803935240200) (lf 14027448525) (lf 14027448525)) (lf 136905708437688)) (node (node (lf 936836693155217544) (lf 7822338305145354944536) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957911) (lf 8265105231896812109908) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120868889) (lf 909818391173873702) (lf 8120868889) (lf 8120868889)) (lf 3244321)) (node (node (lf 88520954929301) (lf 1144013269854748700) (lf 88520954929301) (lf 88520954929301)) (node (lf 17248542905) (lf 9372026978707803340900) (lf 17248542905) (lf 17248542905)) (lf 1603336999258325028) (lf 3342681)) (node (node (lf 11208532131) (lf 6715425585324827770924) (lf 11208532131) (lf 11208532131)) (node (lf 114362498449544) (lf 1103486373048336416) (lf 114362498449544) (lf 114362498449544)) (lf 1080995317645164718) (lf 1116976279532273688)))) (node (node (node (node (lf 286739) (lf 136347495137287) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8486457131592242069548) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 134701315244070) (lf 44535388872717) (lf 44535388872717)) (lf 974899)) (node (node (lf 95117487743109) (lf 1080989262411497483) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 8486511179185817124916) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 666609717644263436) (lf 6107619411) (lf 6107619411)) (lf 17249067233)) (node (node (lf 83417800140907063963435012) (lf 9371909843336049639448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639129) (lf 1080980466318524500) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 1071967769371410506) (lf 14832853205) (lf 14832853205)) (lf 3326257)) (node (node (lf 14698111123) (lf 1144026463994478620) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1103490769484300296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805189808295) (lf 3309929))) (node (node (node (lf 872488965) (lf 1080958476085461003) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9371981911925203976236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 134703329247300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007269)) (node (node (lf 1187975) (lf 981868287690506264) (lf 1187975) (lf 1187975)) (node (lf 1369155862660481040) (lf 1144013269855191092) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 121510330671253) (lf 828744804740546580) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 47832447000599) (lf 9371981900930087698456) (lf 47832447000599) (lf 47832447000599)) (node (lf 12013887643) (lf 9150611998930776129622) (lf 12013887643) (lf 12013887643)) (lf 6510338129) (lf 3195205)) (node (node (lf 6375596059) (lf 1144031961552699420) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 1103496267310956556) (lf 15369609413) (lf 15369609413)) (lf 1630363545429098570) (lf 3359091))) (node (node (node (lf 11074183301) (lf 1080962874132037643) (lf 11074183301) (lf 11074183301)) (node (lf 12349390984) (lf 8265060178308352278580) (lf 12349390984) (lf 12349390984)) (node (lf 16040730831) (lf 1103496271471706186) (lf 16040730831) (lf 16040730831)) (lf 16712130743)) (node (node (lf 2214731785) (lf 6715425574329711493144) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 9150539935839179931724) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254360342678) (lf 101166076461092) (lf 135254360342678) (lf 135254360342678)) (lf 3227925)) (node (node (lf 7896026205551422750854) (lf 1144008871808172060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564831) (lf 9150612004428334268512) (lf 1564831) (lf 1564831)) (lf 7181459491) (lf 3178833)) (node (node (lf 123705863954585) (lf 1080989262411497500) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777987) (lf 134700107366420) (lf 15503777987) (lf 15503777987)) (lf 69826438324327) (lf 3383707))) (node (node (node (lf 1188959098322862084) (lf 1144026463994478603) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 8043744285419708792884) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 828753600028393480) (lf 132506252353743) (lf 132506252353743)) (lf 2105565)) (node (node (lf 1812127763) (lf 7896161310237346398232) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 8855401042256591503444) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956272664) (lf 101166479114282) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3211559)) (node (node (lf 101715631349911) (lf 981884780365135900) (lf 101715631349911) (lf 101715631349911)) (node (lf 140750240546976) (lf 9372026979807314968678) (lf 140750240546976) (lf 140750240546976)) (lf 1099004218327990436) (lf 3490139)) (node (node (lf 11476983971) (lf 8043591158634331406380) (lf 11476983971) (lf 11476983971)) (node (lf 13960249480) (lf 134700912590880) (lf 13960249480) (lf 13960249480)) (lf 1974385) (lf 98959536390155)))) (node (node (node (node (lf 1106053) (lf 139646432673803) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 8412679162496524402732) (lf 12148056197) (lf 12148056197)) (node (lf 1495239061920055308) (lf 134702523826218) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023669)) (node (node (lf 112159850864772) (lf 1080990361923141643) (lf 112159850864772) (lf 112159850864772)) (node (lf 7449600047) (lf 9371954894725486215220) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 8781343810401557757964) (lf 14295916691) (lf 14295916691)) (lf 2105593)) (node (node (lf 117110136283283) (lf 8486511163792654336024) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 9372026969911710318676) (lf 1515701) (lf 1515701)) (lf 14832804045) (lf 3522869)) (node (node (lf 2214830107) (lf 1026937269984591900) (lf 2214830107) (lf 2214830107)) (node (lf 11953940565911115702338) (lf 134699302060040) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1108012517094375590) (lf 3441003))) (node (node (node (lf 1409392645) (lf 954862086109429812) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 9150666019036560490540) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 16443179112) (lf 5436465227) (lf 5436465227)) (lf 8523817079)) (node (node (lf 1302663) (lf 83569997479960) (lf 1302663) (lf 1302663)) (node (lf 1482931) (lf 9150539923744552026166) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 101165002719252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 810742494416699420) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11946770586) (lf 1080981565830152278) (lf 11946770586) (lf 11946770586)) (lf 123709890896033) (lf 3162439)) (node (node (lf 10805829787) (lf 119853881704476) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 1103464382010146836) (lf 15369543813) (lf 15369543813)) (lf 13355938164155175485482) (lf 3506547))) (node (node (node (lf 1105927) (lf 1144013270459334708) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8855355988668131672116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1103512764549021776) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 5436088337) (lf 8043591147639215128600) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 8412724216084984234060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 882806693175001126) (lf 6510272597) (lf 6510272597)) (lf 3277079)) (node (node (lf 1677910037) (lf 963869282075574300) (lf 1677910037) (lf 1677910037)) (node (lf 17114325175) (lf 1080987063388291168) (lf 17114325175) (lf 17114325175)) (lf 15504007363) (lf 3293521)) (node (node (lf 15100813465) (lf 1080990361923141660) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1103473178237517846) (lf 127008023044291) (lf 127008023044291)) (lf 132507192058063) (lf 3506559))) (node (node (node (lf 1187977) (lf 1080980466318344203) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 963869283418030132) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 5903624713299868942348) (lf 132506252353741) (lf 132506252353741)) (lf 140753864851676)) (node (node (lf 14161191059) (lf 8486457120597125791768) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 8412724220483030745172) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 130849266532400) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326247)) (node (node (lf 101715094446217) (lf 100062672109596) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 9372063014101892137072) (lf 4765294659) (lf 4765294659)) (lf 61029942616135) (lf 3514795)) (node (node (lf 15235113123) (lf 810742498040643628) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 134702523777060) (lf 120410416455883) (lf 120410416455883)) (lf 62129454063665) (lf 119852807454727))))) (node (node (node (node (node (lf 90117) (lf 125351036682251) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 7822338316140471222316) (lf 55528894275589) (lf 55528894275589)) (node (lf 119860593524939) (lf 134701181026340) (lf 119860593524939) (lf 119860593524939)) (lf 140753663541484)) (node (node (lf 614411) (lf 1035947767908483083) (lf 614411) (lf 614411)) (node (lf 129753983254668) (lf 8412697181293080428596) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174948497) (lf 828743704692031500) (lf 16174948497) (lf 16174948497)) (lf 1720444884563509310)) (node (node (lf 14161240211) (lf 8043744270026546003992) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 8486529211176512684116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 111063023206474) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 828750302635278472) (lf 963882476215304220) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886) (lf 3506533))) (node (node (node (lf 1335431) (lf 918828887084204043) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 8486529189186280128556) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 134703328297008) (lf 112713566560397) (lf 112713566560397)) (lf 2023635)) (node (node (lf 385041) (lf 1144046255204073483) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 9371972909123995729972) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 76972793659404) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 810731505810817156) (lf 8486529178191163850776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515673) (lf 8412724221582542372950) (lf 1515673) (lf 1515673)) (lf 69825498701903) (lf 3162431)) (node (node (lf 1302559) (lf 1144030862041055260) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1103473177566429196) (lf 13758931139) (lf 13758931139)) (lf 66528037642341) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1026919680147488820) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 8264961099116549947444) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 1103496271069052996) (lf 6375989323) (lf 6375989323)) (lf 8523800663)) (node (node (lf 1695919) (lf 7527046284777389129752) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8486529194683838267446) (lf 12282388627) (lf 12282388627)) (node (lf 6376054807) (lf 720658410730946582) (lf 6376054807) (lf 6376054807)) (lf 3326221)) (node (node (lf 118209782161559) (lf 981879282806915100) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216672815) (lf 9372062999808240975958) (lf 69823216672815) (lf 69823216672815)) (lf 1153045214430625952) (lf 3342663)) (node (node (lf 12819095703) (lf 1035951066443415580) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 3449251))) (node (node (node (lf 1122439) (lf 1144014369366392843) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 5903624711100845686792) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 206716307161192)) (node (node (lf 10805715081) (lf 8855247886883911794712) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 8855473095452583051340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885273) (lf 101166210678822) (lf 8120885273) (lf 8120885273)) (lf 3277083)) (node (node (lf 2214797333) (lf 98963160465436) (lf 2214797333) (lf 2214797333)) (node (lf 17114325175) (lf 9371981942711529554020) (lf 17114325175) (lf 17114325175)) (lf 57731139018789) (lf 3178841)) (node (node (lf 2885984291) (lf 1117024657037197340) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 1103472079396962336) (lf 14027382921) (lf 14027382921)) (lf 140203773452463) (lf 954846692946640920)))) (node (node (node (node (lf 155659) (lf 7113768971) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 9150503889449974857772) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1103486373450989606) (lf 44535388921925) (lf 44535388921925)) (lf 140753663525072)) (node (node (lf 81000833945388945089052676) (lf 1035953267681312868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (lf 140754603065534)) (node (node (lf 46731190542357) (lf 963853890255241240) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 8855473099850629562452) (lf 12416639157) (lf 12416639157)) (node (lf 990912328639266970) (lf 130854232637544) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211569)) (node (node (lf 10404368998033136959498) (lf 112157300195356) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 134702523547656) (lf 15235342531) (lf 15235342531)) (lf 135805726941383) (lf 3457383))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1035922479409578028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793800333) (lf 16442441776) (lf 121509793800333) (lf 121509793800333)) (lf 1728691)) (node (node (lf 647199) (lf 918817891967795224) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 9371981916323250487348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704818709) (lf 101164465848332) (lf 5704818709) (lf 5704818709)) (lf 3482023)) (node (node (lf 954862087049461892) (lf 9371972893730832941080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259563) (lf 8486529212276024311894) (lf 12819259563) (lf 12819259563)) (lf 105785658228184424395685918) (lf 3350935)) (node (node (lf 6375612447) (lf 117654858416156) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 1103486371706159116) (lf 125907840311491) (lf 125907840311491)) (lf 1621361844068098148) (lf 3441009))) (node (node (node (lf 10000375941) (lf 98965107064884) (lf 10000375941) (lf 10000375941)) (node (lf 12349391012) (lf 9371765743541136310324) (lf 12349391012) (lf 12349391012)) (node (lf 7449862223) (lf 1103496271203270726) (lf 7449862223) (lf 7449862223)) (lf 17114800375)) (node (node (lf 2214731789) (lf 8486276976612030644248) (lf 2214731789) (lf 2214731789)) (node (lf 3557187621) (lf 9150666024534118629430) (lf 3557187621) (lf 3557187621)) (node (lf 135804116066455) (lf 828753601907441700) (lf 135804116066455) (lf 135804116066455)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 94565113888796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732696719070564040734) (lf 9372063002007264231514) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 6913040483) (lf 3391821)) (node (node (lf 87046200935750735069642768) (lf 1144037459110920220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736550504854511622) (lf 1103492969312894996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 62129856929895) (lf 3219847))) (node (node (node (lf 1122313) (lf 112157300195339) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 8855392017465150701620) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 675614717875765256) (lf 132505178595533) (lf 132505178595533)) (lf 140754200461496)) (node (node (lf 1204243) (lf 7896125281440327368728) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8412679184486756958292) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967193) (lf 8781559997477323096102) (lf 8120967193) (lf 8120967193)) (lf 3277089)) (node (node (lf 84122774184073) (lf 918834384642424860) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248542881) (lf 9372063007504822370404) (lf 17248542881) (lf 17248542881)) (lf 1603338648727093284) (lf 3391835)) (node (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 1103489671583268896) (lf 114362498449544) (lf 114362498449544)) (lf 1144046262788145326) (lf 94560953008135)))) (node (node (node (node (lf 548883) (lf 136348502523932) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 9150539918246993887276) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920104516) (lf 134701315325990) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811091)) (node (node (lf 112711552868493) (lf 1144039658134208523) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 1008905279691817012) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 8781316788803793485836) (lf 14430150867) (lf 14430150867)) (lf 2105599)) (node (node (lf 83418980732527781374738436) (lf 8265123213309972791320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 1117009263874359380) (lf 16711622839) (lf 16711622839)) (lf 14832853197) (lf 3375413)) (node (node (lf 119857371898002) (lf 963886874261880860) (lf 119857371898002) (lf 119857371898002)) (node (lf 1613893) (lf 1103492968507588616) (lf 1613893) (lf 1613893)) (lf 1108016365720846534) (lf 3342697))) (node (node (node (lf 1409359877) (lf 1116987273641295883) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 1080958476085968940) (lf 11745419427) (lf 11745419427)) (node (lf 8707854107422429315212) (lf 134703463465030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007253)) (node (node (lf 1302673) (lf 1008889885857382424) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 9150666023434607001652) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 828750302298767380) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 1143997876692402200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752142506) (lf 9371972927815693402198) (lf 12752142506) (lf 12752142506)) (lf 6510338081) (lf 3227973)) (node (node (lf 4228112407) (lf 1008926169741606940) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 134699570413580) (lf 13758931077) (lf 13758931077)) (lf 1630363545429098538) (lf 3391859))) (node (node (node (lf 13221666949) (lf 1116991671687872519) (lf 13221666949) (lf 13221666949)) (node (lf 12349374600) (lf 8412634130898297126964) (lf 12349374600) (lf 12349374600)) (node (lf 13893198023) (lf 134703731245130) (lf 13893198023) (lf 13893198023)) (lf 17114783975)) (node (node (lf 3288473609) (lf 7527082313574408159256) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 8412679180088710447180) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 828755801064947750) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391)) (node (node (lf 1253401) (lf 819754091852234780) (lf 1253401) (lf 1253401)) (node (lf 2089151) (lf 9371972933313251541088) (lf 2089151) (lf 2089151)) (lf 15504023779) (lf 3211601)) (node (node (lf 15100813471) (lf 1117018059967332380) (lf 15100813471) (lf 15100813471)) (node (lf 14430101703) (lf 1103512760522489876) (lf 14430101703) (lf 14430101703)) (lf 110620845065368920025317422) (lf 3408255))) (node (node (node (lf 1188963496369373188) (lf 963886877550231636) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288702989) (lf 8265105214304626065460) (lf 3288702989) (lf 3288702989)) (node (lf 15101206733) (lf 101164197412872) (lf 15101206733) (lf 15101206733)) (lf 2007277)) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9150548947436481200212) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956256280) (lf 909820590197129258) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 3227943)) (node (node (lf 101715094462601) (lf 1008906378532012060) (lf 101715094462601) (lf 101715094462601)) (node (lf 17181425824) (lf 9372063008604333998182) (lf 17181425824) (lf 17181425824)) (lf 9003074083391570215076) (lf 3277151)) (node (node (lf 12013854883) (lf 8264952087519248678956) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 134700912672800) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 100064618266652)))) (node (node (node (node (lf 1204357) (lf 810742494416699399) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 9150548925446248644652) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082885) (lf 1103496269324222506) (lf 114912724082885) (lf 114912724082885)) (lf 2007267)) (node (node (lf 918828891648401540) (lf 1117019159478976523) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745452199) (lf 8486529193584326639668) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 738667311682322444) (lf 14698602707) (lf 14698602707)) (lf 17248952545)) (node (node (lf 99516071190661) (lf 1008889886529028120) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 9372062998708729348180) (lf 12416622745) (lf 12416622745)) (lf 1008927827197329612) (lf 3359031)) (node (node (lf 15944730714125) (lf 1035944469373550620) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 1103512759717183496) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1108016365720617126) (lf 3457387))) (node (node (node (lf 2483134469) (lf 963869285364187188) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 9372026947921477763116) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 134706147819630) (lf 5436465223) (lf 5436465223)) (lf 8121147495)) (node (node (lf 1433735) (lf 1080947480969052184) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 8486466144289054965814) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653250196) (lf 7453367392674450538516) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 100615582834835) (lf 819749693805658140) (lf 100615582834835) (lf 100615582834835)) (node (lf 434221) (lf 1117010363385987158) (lf 434221) (lf 434221)) (lf 141302345375905) (lf 3211591)) (node (node (lf 10805829783) (lf 1080983764853276700) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1103469879568367636) (lf 125908377247941) (lf 125908377247941)) (lf 16175177957) (lf 3252619))) (node (node (node (lf 73735) (lf 1144013269854748683) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 9150503893848021368884) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434573) (lf 16442523742) (lf 62127843434573) (lf 62127843434573)) (lf 16577781943)) (node (node (lf 5436219409) (lf 8264952076524132401176) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 1008918473831350348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120885333) (lf 891813892429758502) (lf 8120885333) (lf 8120885333)) (lf 3293463)) (node (node (lf 18143619768329) (lf 981883680853491740) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325167) (lf 1117015860944126048) (lf 17114325167) (lf 17114325167)) (lf 15504007331) (lf 3342673)) (node (node (lf 15100813457) (lf 1117019159478976540) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 134700241125398) (lf 127008023109831) (lf 127008023109831)) (lf 132507192058031) (lf 9059926027))) (node (node (node (lf 1253513) (lf 1035945568885194763) (lf 1253513) (lf 1253513)) (node (lf 130303739125925) (lf 8855401024664405458996) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 6051198665889813790732) (lf 123709085556881) (lf 123709085556881)) (lf 2089087)) (node (node (lf 10403111059) (lf 954846691000483864) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 8486511196778003169364) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 909834889216999492) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162411)) (node (node (lf 101715631349897) (lf 1080963973643681820) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033730115) (lf 1103458883646619656) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 8855247897879028072492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 1103489671851704356) (lf 120410282221763) (lf 120410282221763)) (lf 1657386792662138960) (lf 123151744991239))))) (node (node (node (node (node (lf 155653) (lf 126452897726492) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 8412634126500250615852) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860459299010) (lf 134701181108260) (lf 119860459299010) (lf 119860459299010)) (lf 132507124990160)) (node (node (lf 1155085) (lf 1035951066443415563) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8486484157588052852788) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 7010429357724455305228) (lf 132506252353681) (lf 132506252353681)) (lf 140754603131118)) (node (node (lf 7748434236364146507923) (lf 8265105198911463276568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8855464092651374805076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960977617098) (lf 111063023288394) (lf 120960977617098) (lf 120960977617098)) (lf 3375405)) (node (node (lf 828750302635262088) (lf 1008918473160097820) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (lf 131407143526599) (lf 3359079))) (node (node (node (lf 1597575) (lf 954857684640038923) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1026915280154820652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849485) (lf 134703462531120) (lf 121509793849485) (lf 121509793849485)) (lf 2023603)) (node (node (lf 647185) (lf 774702701744455704) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1035926877456089140) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 882806691430170636) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 954846693886673028) (lf 1026904285038542872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2039993) (lf 1008923971389489238) (lf 2039993) (lf 2039993)) (lf 69825498701855) (lf 3244351)) (node (node (lf 2214846491) (lf 981902372551442460) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1103475376589717516) (lf 14295802051) (lf 14295802051)) (lf 1621357445551800420) (lf 3342703))) (node (node (node (lf 10000343173) (lf 1026919677798285323) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 8486322028001467220020) (lf 12416508041) (lf 12416508041)) (node (lf 7449731147) (lf 134703328510020) (lf 7449731147) (lf 7449731147)) (lf 8523800631)) (node (node (lf 927837191354318982) (lf 7822194189957278826520) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1466531) (lf 8855464076158700388406) (lf 1466531) (lf 1466531)) (node (lf 5839052823) (lf 828753600967917590) (lf 5839052823) (lf 5839052823)) (lf 3162383)) (node (node (lf 118208171532435) (lf 1008900880973791260) (lf 118208171532435) (lf 118208171532435)) (node (lf 69823216672799) (lf 9150593986731289870426) (lf 69823216672799) (lf 69823216672799)) (lf 140752589553824) (lf 3195211)) (node (node (lf 1318945) (lf 123152416636956) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 1103486372243030036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15906480301) (lf 3473785))) (node (node (node (lf 1237127) (lf 1026932874287022156) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 8412670159695316156468) (lf 3288703019) (lf 3288703019)) (node (lf 12396716465226540220432) (lf 828743704423596040) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140754200477940)) (node (node (lf 14026940553) (lf 9150395792063801491480) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 9150621000632472748108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967253) (lf 1071957877524906022) (lf 8120967253) (lf 8120967253)) (lf 3293467)) (node (node (lf 1677893641) (lf 1080962874132037660) (lf 1677893641) (lf 1677893641)) (node (lf 17114325151) (lf 1117018059967381604) (lf 17114325151) (lf 17114325151)) (lf 1603338648727339076) (lf 3227993)) (node (node (lf 2886000675) (lf 1144046255204073500) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 1103473178908606496) (lf 14027366537) (lf 14027366537)) (lf 1144046262788341966) (lf 963853892201398296)))) (node (node (node (node (lf 286731) (lf 131950455947292) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 7896161321232462676012) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1103490771497566246) (lf 44535388921869) (lf 44535388921869)) (lf 974947)) (node (node (lf 81000834017446539126980612) (lf 1035953265466703883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 9371927873127721943092) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (lf 17249067257)) (node (node (lf 46732801155093) (lf 8855401009271242670104) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (node (lf 120410617757850) (lf 909835983359918150) (lf 120410617757850) (lf 120410617757850)) (lf 3244337)) (node (node (lf 10671579283) (lf 1080976068271767580) (lf 10671579283) (lf 10671579283)) (node (lf 14161633475) (lf 1103486371437723656) (lf 14161633475) (lf 14161633475)) (lf 135805726941351) (lf 3178857))) (node (node (node (lf 873787397950718084) (lf 1035922479140667403) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 8855473077860397006892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132676) (lf 16442523696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1108019663920054450)) (node (node (lf 647215) (lf 954846689523630104) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 1080962874132480052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 909804097522712588) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3547567)) (node (node (lf 954862087250813060) (lf 8855473066865280729112) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819259547) (lf 1026938369899003990) (lf 12819259547) (lf 12819259547)) (lf 105785658223678075989245982) (lf 3547567)) (node (node (lf 2080595991) (lf 1080981565829988380) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1103490769752735756) (lf 125908377182403) (lf 125908377182403)) (lf 61030076604459) (lf 3457393))) (node (node (node (lf 11074117765) (lf 98963160465419) (lf 11074117765) (lf 11074117765)) (node (lf 11141415048) (lf 7822338320538517733428) (lf 11141415048) (lf 11141415048)) (node (lf 14027448523) (lf 134703462809670) (lf 14027448523) (lf 14027448523)) (lf 16712130791)) (node (node (lf 3288473613) (lf 9150359763266782461976) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 9372026953419035902006) (lf 3557072917) (lf 3557072917)) (node (lf 135254360342726) (lf 765702103586127908) (lf 135254360342726) (lf 135254360342726)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 1080958476085461020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564855) (lf 8486529217773582450784) (lf 1564855) (lf 1564855)) (lf 7181475939) (lf 3457357)) (node (node (lf 10625756950164884619280) (lf 1035953265466703900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768159698950) (lf 1103496267847827476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574827) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 1080976068271767563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 9150539922645040398388) (lf 3020251149) (lf 3020251149)) (node (lf 15101206735) (lf 828750301493461000) (lf 15101206735) (lf 15101206735)) (lf 2105589)) (node (node (lf 1543675923) (lf 8265060162915189489688) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8486466160781729382484) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054145634328) (lf 1071947978162110502) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3195173)) (node (node (lf 101715094462613) (lf 954863182198259740) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752191648) (lf 1117019159479009382) (lf 12752191648) (lf 12752191648)) (lf 1099008066820260036) (lf 3440987)) (node (node (lf 12013838499) (lf 7822230229749414133804) (lf 12013838499) (lf 12013838499)) (node (lf 13289160840) (lf 1103492970118201376) (lf 13289160840) (lf 13289160840)) (lf 9372026984762097385646) (lf 94560953008139)))) (node (node (node (node (lf 548899) (lf 136347495137291) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 9371900847131911159852) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920104460) (lf 1103512761730449446) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 811059)) (node (node (lf 112711552835717) (lf 126450951569419) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 8855446060660679245876) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 693631311650439180) (lf 14698586323) (lf 14698586323)) (lf 17249018097)) (node (node (lf 99516071190675) (lf 9371927857734559154200) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 1144030862041235540) (lf 12416639129) (lf 12416639129)) (lf 15101305045) (lf 3391797)) (node (node (lf 18143888236565) (lf 981901273039798300) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1103496267042521096) (lf 55531042021443) (lf 55531042021443)) (lf 1108016365720846502) (lf 3359083))) (node (node (node (lf 2483101701) (lf 1144008871808172043) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 1116987273641803820) (lf 12282290339) (lf 12282290339)) (node (lf 8707854109071898083468) (lf 134703731900490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007221)) (node (node (lf 1433745) (lf 1026904284635299864) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 9372026952319524274228) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 828753600833699860) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 84023517438318590189256710) (lf 9150666008041444212760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752142490) (lf 8855473100950141190230) (lf 12752142490) (lf 12752142490)) (lf 53332689952801) (lf 3260741)) (node (node (lf 6375596055) (lf 1026940568519524380) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 134699570495500) (lf 15369674949) (lf 15369674949)) (lf 1630363545428901930) (lf 3424627))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8486421107193269551156) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 134704133816400) (lf 16040714443) (lf 16040714443)) (lf 17114783959)) (node (node (lf 5435957257) (lf 7822230218754297856024) (lf 5435957257) (lf 5435957257)) (node (lf 1098979476296319140) (lf 8855401037858544992332) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254360244374) (lf 101166210220070) (lf 135254360244374) (lf 135254360244374)) (lf 3211543)) (node (node (lf 18143619768341) (lf 918833285130780700) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 8855473106447699329120) (lf 12819292335) (lf 12819292335)) (lf 15369789635) (lf 3244369)) (node (node (lf 10805780625) (lf 1144039658134208540) (lf 10805780625) (lf 10805780625)) (node (lf 15503843527) (lf 1103469879702585366) (lf 15503843527) (lf 15503843527)) (lf 110621361578709332299202606) (lf 3441023))) (node (node (node (lf 1188963496839159814) (lf 1008922871206674443) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3020201997) (lf 8412679166894570913844) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 5534689831825006821388) (lf 16174948557) (lf 16174948557)) (lf 2007261)) (node (node (lf 10403094675) (lf 8265096191712208519192) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 9371909876321398472788) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 114361557975088) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 88520954912905) (lf 1026920777309929500) (lf 88520954912905) (lf 88520954912905)) (node (lf 17181376672) (lf 1117024657037197418) (lf 17181376672) (lf 17181376672)) (lf 1099008066820014244) (lf 3318163)) (node (node (lf 15235080355) (lf 8412526040109193527340) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1103475378200330276) (lf 58829979623499) (lf 58829979623499)) (lf 62129856913457) (lf 116557292929052)))) (node (node (node (node (lf 1335429) (lf 810742494416699403) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 1008900881645305900) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301387) (lf 134701583761450) (lf 121510062301387) (lf 121510062301387)) (lf 2007251)) (node (node (lf 112161729937549) (lf 1144040757645852683) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819226795) (lf 1026919678201331764) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 828753600296828940) (lf 14430134467) (lf 14430134467)) (lf 2105585)) (node (node (lf 117108257235077) (lf 8855446045267516456984) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622837) (lf 8412697199984778100822) (lf 16711622837) (lf 16711622837)) (lf 53332690034775) (lf 3408183)) (node (node (lf 18143888187405) (lf 116555346771996) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 1103463281961631756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129454243941) (lf 3506539))) (node (node (node (lf 4630618117) (lf 1008905281637974068) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 9372062976718496792620) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1103489673596534846) (lf 6376005711) (lf 6376005711)) (lf 8121147479)) (node (node (lf 1695879) (lf 1116976278524887064) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 8855401025763917086774) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 7674728321559367811092) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 118207768879251) (lf 918828887084204060) (lf 118207768879251) (lf 118207768879251)) (node (lf 434205) (lf 1144031961552863318) (lf 434205) (lf 434205)) (lf 140752589652176) (lf 3227975)) (node (node (lf 12819112095) (lf 1117012562409111580) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1103472078591655956) (lf 117111747289221) (lf 117111747289221)) (lf 16175177933) (lf 3375481))) (node (node (node (lf 188423) (lf 918834384642424843) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 9371864822732938641460) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192781) (lf 134706147213416) (lf 62128917192781) (lf 62128917192781)) (lf 16577650871)) (node (node (lf 9731940489) (lf 8412526029114077249560) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296204436) (lf 9150593979034708475980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5839167513) (lf 909828290939273254) (lf 5839167513) (lf 5839167513)) (lf 3326231)) (node (node (lf 2214797335) (lf 1008905279020367900) (lf 2214797335) (lf 2214797335)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (lf 1035953273856082082) (lf 3391829)) (node (node (lf 1008894837821472912) (lf 131948912394268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486466157489704943750) (lf 1103489670912180246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735759) (lf 98965106622475))) (node (node (node (lf 106507) (lf 1117010364392734806) (lf 106507) (lf 106507)) (node (lf 95119165653132) (lf 9150548929844295155764) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178579089) (lf 6124985642184786214924) (lf 132505178579089) (lf 132505178579089)) (lf 69826438225983)) (node (node (lf 12013723795) (lf 8855392002071987912728) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 8855446078252865290324) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558295504352788506) (lf 936856486981271620) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179)) (node (node (lf 6789122479188201341064) (lf 1116992771199516700) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033746499) (lf 1103463281693196296) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3391845)) (node (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1103490771363348516) (lf 120410416439491) (lf 120410416439491)) (lf 1657386792662138928) (lf 123154362794012))))) (node (node (node (node (node (lf 286725) (lf 126450682527755) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 8486421102795223040044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593516738) (lf 1103512761596231716) (lf 119860593516738) (lf 119860593516738)) (lf 1153054011731837136)) (node (node (lf 42334217805837) (lf 1080987063388209163) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 981883681927544884) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966672) (lf 7231790286609372577804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1153061708850118846)) (node (node (lf 1220629) (lf 8412679151501408124952) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9150611997831264501844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960977617050) (lf 1071971072872398928) (lf 120960977617050) (lf 120960977617050)) (lf 3506477)) (node (node (lf 1269787) (lf 1026932871938015260) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1103475376321282056) (lf 13624729795) (lf 13624729795)) (lf 131407143526567) (lf 3408231))) (node (node (node (lf 1335443) (lf 963864884028997643) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8855464070661142249516) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 134703730999344) (lf 114912724033677) (lf 114912724033677)) (lf 1859795)) (node (node (lf 385035) (lf 810731499300290584) (lf 385035) (lf 385035)) (node (lf 1369121227842879504) (lf 8855473082258443518004) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933445) (lf 909828289194442764) (lf 5704933445) (lf 5704933445)) (lf 3318163)) (node (node (lf 954862087250813074) (lf 8855464059666025971736) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622809) (lf 8855446079352376918102) (lf 16711622809) (lf 16711622809)) (lf 69825364451415) (lf 3277119)) (node (node (lf 2214846487) (lf 1008923970718318620) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 134699570036748) (lf 15369543875) (lf 15369543875)) (lf 1621361843598311524) (lf 3375473))) (node (node (node (lf 11074084997) (lf 1035926879402246196) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 819754095341912116) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 134703328591940) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 1187857) (lf 7895981166252251250712) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 8855473083357955145782) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 828753601236353050) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 118209782145171) (lf 1026915279751708700) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432179319744348190) (lf 9150612001129799385178) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1153045214430625952) (lf 3244363)) (node (node (lf 53328528777241) (lf 1080987063388209180) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 1103489670777962516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080994217999302828) (lf 3539321))) (node (node (node (lf 1368199) (lf 1026932871938015243) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 5903633718300100444168) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1153058410315284664)) (node (node (lf 14027071633) (lf 9371756720948718764056) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 9150666036628746534988) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510256153) (lf 7453376409769309945894) (lf 6510256153) (lf 6510256153)) (lf 3522845)) (node (node (lf 2214797321) (lf 1116991671687872540) (lf 2214797321) (lf 2214797321)) (node (lf 12819308705) (lf 9150666049822886068324) (lf 12819308705) (lf 12819308705)) (lf 1603338648727339044) (lf 3277145)) (node (node (lf 3422904355) (lf 1144050653250650140) (lf 3422904355) (lf 3422904355)) (node (lf 13960265924) (lf 134700912214048) (lf 13960265924) (lf 13960265924)) (lf 1144046262788341934) (lf 1035911484024225803)))) (node (node (node (node (lf 548875) (lf 131948911755275) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 8265096202707324796972) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 1103496269055787046) (lf 42336231399437) (lf 42336231399437)) (lf 974931)) (node (node (lf 81000834017453136398098442) (lf 125353386131556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 666609716973174796) (lf 5704933395) (lf 5704933395)) (lf 17249067249)) (node (node (lf 46732801187861) (lf 9150548914451132366872) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515703) (lf 9371981933915436531796) (lf 1515703) (lf 1515703)) (node (lf 15101305051) (lf 8781560015069509140550) (lf 15101305051) (lf 15101305051)) (lf 3309873)) (node (node (lf 14698143899) (lf 1117004865827602460) (lf 14698143899) (lf 14698143899)) (node (lf 15235375299) (lf 1103489669972656136) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 3228009))) (node (node (node (lf 1089541) (lf 94565113888779) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 9150620983040286703660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8117504253868195217548) (lf 134706147213360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2040053)) (node (node (lf 81605370723245044590002182) (lf 963853888912588824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369155862660497424) (lf 1116991671688314932) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 117112149942421) (lf 5903633724897170210836) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 1237015) (lf 9150620972045170425880) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 8855464093750886432854) (lf 12819194011) (lf 12819194011)) (lf 1843297) (lf 3178821)) (node (node (lf 4228112411) (lf 1117010363385823260) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 1103492968776024076) (lf 14295867589) (lf 14295867589)) (lf 58830516477995) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1080962875676033076) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 7896125296833490157620) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027448519) (lf 1103512763877933126) (lf 14027448519) (lf 14027448519)) (lf 16712130775)) (node (node (lf 5435957261) (lf 9371720692151699734552) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 9372062982216054931510) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211594469526) (lf 90166933192740) (lf 118211594469526) (lf 118211594469526)) (lf 3195157)) (node (node (lf 7896026205551489900678) (lf 1116987273641295900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564847) (lf 8855464099248444571744) (lf 1564847) (lf 1564847)) (lf 7181492323) (lf 3490125)) (node (node (lf 10805829785) (lf 125351439925276) (lf 10805829785) (lf 10805829785)) (node (lf 14430036163) (lf 134700107284500) (lf 14430036163) (lf 14430036163)) (lf 69826572574823) (lf 3359103))) (node (node (node (lf 9739988966106397196292) (lf 1117004865827602443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 9371900851529957670964) (lf 3288703013) (lf 3288703013)) (node (lf 16174948559) (lf 720650714149552136) (lf 16174948559) (lf 16174948559)) (lf 2105581)) (node (node (lf 1812111379) (lf 9150503878454858579992) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 963886875604074580) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248285167640) (lf 93465468076074) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3162407)) (node (node (lf 88520954929289) (lf 963870381587218460) (lf 88520954929289) (lf 88520954929289)) (node (lf 17181425848) (lf 9150666050922397696102) (lf 17181425848) (lf 17181425848)) (lf 1099008066820260004) (lf 3473755)) (node (node (lf 15235063971) (lf 7896017206044386557996) (lf 15235063971) (lf 15235063971)) (node (lf 13960265864) (lf 1103496268653133856) (lf 13960265864) (lf 13960265864)) (lf 1144045712428351662) (lf 98965106622492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8265105209906579554348) (lf 15369347237) (lf 15369347237)) (node (lf 1495237412451287052) (lf 134701583302698) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1666396739890462770)) (node (node (lf 94567664820356) (lf 1080990363466727526) (lf 94567664820356) (lf 94567664820356)) (node (lf 7449468967) (lf 9150593965840568942644) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7674539165976971395084) (lf 14295916739) (lf 14295916739)) (lf 17249018081)) (node (node (lf 117108257235091) (lf 8412724187497681911832) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 9150666041026793046100) (lf 16711622839) (lf 16711622839)) (lf 15101305037) (lf 3473717)) (node (node (lf 18143888236557) (lf 1008922871206674460) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 134699301978120) (lf 55531042086981) (lf 55531042086981)) (lf 1071983720075411622) (lf 3391851))) (node (node (node (lf 4630585349) (lf 918833285130780683) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 1144008871808679980) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 134704134553680) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 1695889) (lf 1035911484024258584) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 9372062981116543303732) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 882786895388868628) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 84023517546408279848181766) (lf 9372062965723380514840) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12752076954) (lf 9150621006130030886998) (lf 12752076954) (lf 12752076954)) (lf 6510223393) (lf 3342661)) (node (node (lf 6375858207) (lf 1035947767908483100) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 1103512759985618956) (lf 14295801989) (lf 14295801989)) (lf 1630361895557480490) (lf 3473779))) (node (node (node (lf 7231862348606289805445) (lf 1116991671687872523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 918833287144243252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 134704133898320) (lf 16040714439) (lf 16040714439)) (lf 17114783927)) (node (node (lf 3288604689) (lf 7896017195049270280216) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319124) (lf 9150548943038434689100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108003719927611542) (lf 855785095410728998) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227927)) (node (node (lf 13745439023113) (lf 954862082686615580) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 9371981940512506298464) (lf 12819292319) (lf 12819292319)) (lf 15369789603) (lf 3260753)) (node (node (lf 123705863905425) (lf 126450951569436) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503909063) (lf 1103472078725873686) (lf 15503909063) (lf 15503909063)) (lf 140203907735783) (lf 3473791))) (node (node (node (lf 1122437) (lf 1035944469373550603) (lf 1122437) (lf 1122437)) (node (lf 11068262641749675245580) (lf 8486466143189543338036) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027432081) (lf 5682263784414951669772) (lf 14027432081) (lf 14027432081)) (lf 1941725)) (node (node (lf 12013707411) (lf 8412670144302153367576) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 9150566961834990714964) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 130854232637488) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 101715631349909) (lf 1035927976698888220) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 1144050653250650218) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3342687)) (node (node (lf 12013887651) (lf 8486313016404165951532) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 134701180649508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849) (lf 117656804573212)))) (node (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 9150593961442522431532) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 1103512761998884906) (lf 130306155323595) (lf 130306155323595)) (lf 2007219)) (node (node (lf 112161729912964) (lf 131948912394251) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040452267) (lf 8855464075059188760628) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 747674510937079820) (lf 14430134419) (lf 14430134419)) (lf 2105569)) (node (node (lf 117110136316053) (lf 9150593950447406153752) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 8855419057754612645974) (lf 12416622745) (lf 12416622745)) (lf 69825498701915) (lf 3424567)) (node (node (lf 1946329101) (lf 1080980466318344220) (lf 1946329101) (lf 1946329101)) (node (lf 11953940565910645915652) (lf 1103464381473275916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66527500755045) (lf 3539307))) (node (node (node (lf 4630683653) (lf 1008905279020367883) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7822239241346715402292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 134702925856830) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 1433759) (lf 1143997876691763224) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 9150548930943806783542) (lf 1499315) (lf 1499315)) (node (lf 6376054867) (lf 7674755343157132083220) (lf 6376054867) (lf 6376054867)) (lf 3244301)) (node (node (lf 100615985504407) (lf 954857684640038940) (lf 100615985504407) (lf 100615985504407)) (node (lf 368669) (lf 9150666042126304673878) (lf 368669) (lf 368669)) (lf 123709823778976) (lf 3260743)) (node (node (lf 10671579287) (lf 1144034160575987740) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1103473178103300116) (lf 125908377182341) (lf 125908377182341)) (lf 16175177901) (lf 3408249))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 319495) (lf 319495)) (node (lf 95669055742114) (lf 7896161325630509187124) (lf 95669055742114) (lf 95669055742114)) (node (lf 62127843418129) (lf 5460866824533992112136) (lf 62127843418129) (lf 62127843418129)) (lf 9372063017957162926262)) (node (node (lf 10805715085) (lf 8486313005409049673752) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 9150611993433217990732) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 936849888703545382) (lf 8120967255) (lf 8120967255)) (lf 3162395)) (node (node (lf 1677910025) (lf 1026919677798285340) (lf 1677910025) (lf 1677910025)) (node (lf 12819292335) (lf 9372063005305799114848) (lf 12819292335) (lf 12819292335)) (lf 1876069) (lf 3424597)) (node (node (lf 1335331) (lf 136347495776284) (lf 1335331) (lf 1335331)) (node (lf 14027382981) (lf 134700241584150) (lf 14027382981) (lf 14027382981)) (lf 140203907735727) (lf 774702701744422923))) (node (node (node (lf 221195) (lf 1008926169741606923) (lf 221195) (lf 221195)) (node (lf 129753983303844) (lf 9371909858729212428340) (lf 129753983303844) (lf 129753983303844)) (node (lf 16175079633) (lf 6272559594774731063308) (lf 16175079633) (lf 16175079633)) (lf 1720444884563640414)) (node (node (lf 14161207443) (lf 9150539907251877609496) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9150593983432754987092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 107764488405060) (lf 121510733439179) (lf 121510733439179)) (lf 3244331)) (node (node (lf 720660063086346376) (lf 1144014369366392860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13356277955) (lf 1103464381204840456) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 3424613)) (node (node (lf 55528894275619) (lf 9371756731943835041836) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300482) (lf 1103492970386636836) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192107217) (lf 123151744991243))))))
set_option maxRecDepth 524288 in
private def p28340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18bc6a24d5b80a2356a6a3c62f1a8d15be318856e85b318d416c42db8c6a0b6a690c0671a4108fe033823e896b18cc25a414b80ca052a0a7c065029d05460328150829b01940a6456d8c6215b22bac6310ae915c631885708ae718c42b944bb8c6612ea25bc633096d12ce31984b2897318cc25c42d78c6a0b5a16ec63505b90b5631a82d48cd318bc33446678c5e199a6a5c6351a95344e0338d129ca71a4433c4e51854a376a727c1670395393603281bb02e2052a37ac1bb00ca05a437a4d258d3e3492725c065037605bc0a54df78b8a09fa332c64f0cc936fe14580d7054d1bf66df86fc9b3717142164729835e017c1708df680eb034c03a43dd80d20f7237bc7750e511bce14a805f035e0d1c3798d9a8dcb1b9437b4e498ce20dba1a5c295035e366c1a586f38de61eec39246df8f921b7a723c07d019a09c401d80889c8b00a41e04e4380ce06ec177814a9c8306ec0624e3f80560f0271ec29f0bdd1b262fc8466845b017c11640af8d9202ba71dc44f01891aee35d808c9c73115c0624e378bee119271ac7390d5d38ce370873a9c630c54180409d81c20272717c5f7055d36e66dc80ae9c5b0a3c6cd47458f961d12715c07f052a1b1602d80af0d8a1f243578071000e3672714c04f013136ee0578dbb0269389e0d7807f1c4d36ae1708daa9c4f03c41708dd09c4b11dc0624e2380620232710c0d308821a926e2c43900b6371270fc05b078d387606984470afa1a9270dc0af0d8a1f243a884649c33039c1b94e17888e1a92366c6cd015d382e02d8e0a9c2b016c0ad81349c0f02cc7034e138a6a34da708cdd30ea91a9602d86a48d4f1a9c1e54e0f8d8a02ba359c6b30f76383638682ae9c1702bc36287c90d5e01c26cecd9d04591ece3e687b30c2d01b602d806c9c13374c3864e07884e0262702c15b01a2380e02d807480db00d40364e0182b603441448daa9bff016c01b806e9bfb14d42334dab80b637043ba86f7045600440038daa9b83016c35b86db1b8136e66dc822e8e4f1e8c39347038eea1c0a399c7bb0e651d0e39587428dcb1dd437246bb8d7602ba69bc0af08ce34dc3624dfb80b60324044806f1bf3374c35f4df781e204ca6fac4910a3a13ea12bc08104ad37ce36b86e89be337c44708a690216258a6f8cdf1021204344ce4df191f6043c45c4def87ae135a6f6c6390cc537ae3e9876b8f9a1daa3e0c7c30f811b2e36580ae8ebb1f343ae4de9861e0c0a6f3c30f06dd1a0e32185210d0537962cf8d2c9bc70dd46f0c0df0f59377e213809a9bbb039c6edc45101891bbe06e86ee9bb301940e182ed02951bee3e486fa9baf1eec3794dd58dd2374e3dd86b28393056c0e44dd180ba02bc6dd81389b9f1bf46df82aa9b9b17d415746bd8f961af26e3cd1b0ef5368e30b8da30ef536e66dc86f29b6f017c6e3473d81c2025a35dc6c50f921aea377c043012d1aa62e68a2c8d4f1d0c05786a90d991a8637786f70d421a9c35787411b6d1b1e36380ae8d4b02bc36286c70d421a94357873d1b6f36dc0384dcb8f761cf26e4c6f70eea1d026e3c1e5045937161be83c69b870df426383cc9b8301b40028132855b0ab40574dbf8f961c2a6dec44d01891b5e3dd86d69b771b5c6dcc7bb0d8d0ab636582ad0e1f1a9c3874db780120f1a6dac5d113ed1b4e3e486d29b6701b46cbc0af1b2e1aba371c7a30dc536c613082a69b4f369c3774daf835a04ca6d6c7c90ddd1b863e586e08e731f2439c46f581e6052a36cc6d90f461bd26d5c13300da36a63698da78f921aba367c7cb0d9d36961f184cc9b471f443d84da18d4e1bda6cfc7d30f2f1f343cb4d9d8dee02bc35386ca9b3707941154d99854e02bc3848d978f921b123d6c04b012d1aae35587ac9b2b086c6ab4d1d8c7234726c9c68f0bae1a1a390c633075e146425946ad8d5a1c826c8c1f303ea18b26c7c07b04a1363603c83ea9b17050c1824d898c721a0a38ac7cd0e29361631a8d849b0f120c0624d85856e0b5a189c6510c5e1a6418986669b0707bc0164d818c8a1a0a38dc7d10e3535fe19e89469afb01ec1f74d7b82620b8a6bcc64f1aef1a646b847b58f6a185a3afc7c30ebd35d608181010c5935ce07383749ae318bc3324d6f866a0cdc162825e9adb009c014855c9ad70a6c12f47cf8cfe17ec3e787d10f4d35a6318856d0cee12ca6b3c1ed03d60ce26b2c3350672358e0f58d61853a097a6afc35306693576338851503ba06f41b74d5b85a203dc09144d5870e13526acc453070e101a6abc63506320b52573c16915cb03cc0914ae395c616742d18ae495c72b9c2cf8ae28cd71a5c3354001800e0004144822d1aab0aac37787c90e111c8e3e487229aa71a4c33c4d51816e03040ee4d4f8e7e35363d186d89a970ae416a4d49817a00b20f7c1ed03de18b26a3c6990cd5351632686689a87038c0dd816f03b9350628b84349a7f171433c4d3d8c5e19aa69dc62f0c96199a69cc4630e7234de3e4875089ab114c1ff44cf89aa188c2674d358a7614e433c4d338c6a086c2ba4d3187be133a697c44d07fd34b633185671a571efc3bec7cd0ef934a630e8d278b8a349628b86789a470fd427e4d218b1e344a68fc46d0902031268ec6630d021ef468dc7d10f9d346608181929a2f345c57e84db164d345e26f84e515e1345624b84990059344e0f8829b047d) (q (ReplayFast.packedGroup 6 0x14641d784b89da33b6c44687971da13c3643b8397082d3c2e24a84b89db71db476d882d100e0cf4424822105720b6a784c69d0c053c1e1da8eeb892612da774c32303093b9e10d82dc9dc31a7c29e4edf8d3611fc2a34edd8f2a16da763c4930969220e1dd85728fcf19740a183028edb3b1c4418ee7110a041c76e8edb105a201c19e88490c6a1a7c33c85170a2a3bac43488770eda12343af84e9095a1f9c1cb831b111a08846a54edd9dce221476f88991dba19dc337874b113a020c04085c3112a22342e68f030b461e5c3d48f049d8f3ba47638ee09dd33b9c442850f1dd23b02763c66f1dce2214287874b113a020c04088950b9a3c0c3cb87a91e0a168c763888c9e0b3bcc2fd4f038b9a16d2780c7930e913b9e272887709d61f9c08f8ee69ad30ed46b44eff8d3a180277ac07f0106122424a8ef49dfb01ec1f84efb8d3a0dd276ac69d0cf11d2e349874a9da7155c2aa802c9d871254282474b8e961dbc3ca8ec31daa19e444a86311da53b563a5876f0f2a3b54763c5c31db93b0e761874b0ede1d347638885010601f433b85170a2a201c4348877082e0e4c1cb888d067e0cf441688490d0a088431085729df3020c04085b49def186433c4ec38e961dbc3ca8ec29deb13f4441474b8e96201a777c4850a8521ee2ef80c48e971d2c31a833d10911d2e3a58ec7110a3bac76f86788e973b1c4428eeb1dde220c3a585050c461a2434282a50bd2114429e474b8e9621dc77a84550bd20a9434486550c9621ec26d889a9deb0d4c3454ef1882a17cc2da474b9d8e221444c8633092a141477886370c96226c77c86630f7e1d2c77a8ef710d13be62d1888d076a12ca77bcec7110a19e420f853c9deb020c03e84151de7116429e4ef1892a14143448685054a11542f44eef9d8e2214775807f01063afc27e88770912124443d8655099a14f4776c3df09653bae03f80830a1e14544418ebf10ed3ba631a8ee790920cf44034ee588b2182a771c2b906653b8644c8edf8b7e3b764168edb867e201a76cc29f1daf07ac12f4ed5912a3b4e767888c9d93020c03e8ec89da32254767c08301023b12763cec71d9b0d4c3444ecb8f821e62764c45d08293b1e32a887b0c96137c44d4ec3810602042e48ec29d8b15342db4ec38b6a2252760c69f0cf13afe24684fc9d7b017c3a08dcb1b421b1c006822c9d77037c0624eb98d7a1cea75bc37d1d6b0f1c759ce3500e10d1e14583469d6300dc757c0d300e13ab614586cb0dee0d1a755c037078e3aa671a806e9d4f010c04c4e4b81f6392a752c49b0a0915162e284328a7f1514338853e9d470c540a84ea18936143c282425984c6078c12c4e9f898604e274ec5850b1618b274dc55d0c590e261c583890c593a666d3822c8e530b8439486d904553a5e2ee86849d2b10f43bc4e9380ca070c0624e918caa3a3e34886889d1b37e40454e8b8d721d6c2334e4180ca3902744c0c9006201ba743c4f503153a162de86789d07146433c4e8186a2031273fc4930e4139f61bc83c49cf703cc0a84e518386019472845d3851215ec2fa85d29cf3380c70884629cef10440454e7582220cec0444e7381c210a404c4e718bf239be35980709cdb1acc7014df38a66130c0e58df302693556144857b0bea35541164e6b898e04e2734c0270449399e25581129ccb17e41574e6386fe0f72730c57707b9397e01a80709cbb368435b8e029cb711fc3054e39854a38e26e7c4750c1509661438dcf04b1396601380fd05ae0892721c6d31b5d38de3578e029bbf03846ef4e279ba6380a711c0e703b90816102833d01110e0e1c283830c5938860d887789a7701bc6d48dae8d1b1a3469d4e1f8d2219543424e1d81a60a1c01a826303c609646fd86fe9c2b1a5469e4e0f86d619e2183c307029938061538dfd9bf61c326e4c15b1b5d0c1e32e830085ff0bfc31283068e4f08bc6e483c68e031c0439383469bf7374c038407580b601d235dc07d0d75367602f8d9c9b73017c6dc4dc381b638da3e8c0831c411f361448e1c8d430184350434b80be0d2a3e5c0d508c51f2621e8dfc8f870a2c15747bb852a389a3dcc4431b851ede03e8dfa8f6b069c70a47af834e38023d2c43b1c3d1e8e03e8e2280e3016c038407380b601ca037c05b00dd08ae02f822a811b01f40464259810209620c4c07f0311062e03f818a879301841e443c780c20f1a044c07d01110f1603083c4879b01841e643cb80c20f2a118c05f046108be02f822e8273017409c413580ba04d209bc05d026d04ce02e813287ef020c1fb408b80fa022a047c07d011d199631786648f4305c4721479b8f861ed23c4c7c30f111c7e3e1871e8eff1f0c3bf474b8f9a1d2a00bc7bb002d1e3e3dd878e8ecb1eec3b246d18f761b423bcc7c91c1d1cb63e487a08e331cb438c46e78e5a1b9a3b8c7790ee11d863bc87608e9f1de43a747958f5e1e6a3c5c7af0f151d363d7874c8f031ebc3c046a38fa21a8a3c9c7d10f291e163e887848e571cac3d247918e561e4a3bbc72b0eed1da639587688eb71cac3ad47378e561cda3bac7750f211dce3d187728ecf1e8c3b346eb8f461baa398c7cb0e611bb63e586ec8c2f1ee430b47b18f6e185a351c7b10c2d005e35180169caf06bc14883469c5b017c7164daf81e201746d74e07809e381a72ac6951ae119ae317866a9a8b) (ReplayFast.packedGroup 6 0x3e1478185c90e0e0682815cf8d0de93e6e239853c9de33b3c42647f1864a1a3213bc27710a21c162df881d067e1fc213bc66f01060204426870503423bc438281a104ee213433787970f5217f42e485cd0e0d1c1613b884d0106172c8158f8484ef2134337807d01023ed442285c30b82207441b870504ee07f47cd81a10b42215c1928d3c9f37170441b866f010601f404085530ae20e4c20b87490f263bc62da8f030b921c1e7cd885a8e0b020c03e80810e0a1c1c3c9874f1de13ed62ce85a30342215c6bbc64d1aed0d661ac8fb4a0571e5c3d485fca05318ac182502785720cd21e4c379079139ee0a78e7b030940961318dbea047115414f85e88d433ad4350502180a204aa80fc3971e75407619e833f13f9406e28a84b48f6f00c43db50198a6e119a80bc1e1052a08aa753c0dd1d4d405602280f302d60492809c93d128e0e5c49f5011892a141a807c55b005940361bd840b07ed35ae0f88d6aa01703ec6ec50098b2e164c17e865902a1179e0f4823e8bcb179406185e68f3f152c40385cf0f3d34de14580db0bf234da803c4dd09c2138c57f50059d8207727cfc63b0a963e7c3314fe58a96167c7f286629f7315fc7dc50038a3212e27a6c5c10c62145c729470384ae1c0c7a65001836a3ffe26381349ffb0674065808a9ff700e40cd81129ff315f414480d71d7a0f3400780151f853fde357806e9feb09c40464ff383c208aa7f8c5cf0b013fbe31284d69fdb0cf43fb4feb83ca36726dbc28f1b6d3fa6376870a9fcf16fc33c483d8ffa0cf441e4fe58d461ef27f1c5530add3f8614a8daa8b37215419e88128b2f166c31085969fbf003c1e64fdd8c7219fa7edc1e11f853f5e05e80251fad3d2e0d68f4a9fb3144433c4fd78b7a100275ac015000e3ad27eac39d1fa71cc43584eb98a9615920aac06500c60552755ceb901153306034806307dd32ce1bc8eaa98db38241554155996631b4632806500c605546344c6d80ca32cc0318c6c996732cc0ad8161196132ce659815719813f4611886d902713f3e1928fcd80ce018c1284fcb86a60dca7e4c5c30ae93f1e03480671f8b154c2cc434783520d1a7e1c2891b391a86350822c9f83189c31581fa9f7f0afc19a4fbd9352137c4e04fbb83c23ee614b822c9bf7118c6fd87549f6f007c012802b1a2a12da74bc68f1d2d3ed632b86869f6713dc0c54fb1835a03c409c4faf86ce0cca304c16902991816302866f0c112af655e8fad86a63a427d5c6351a7d3ea629e8f2f1a3d3e9e0ed847b0a853e9622a838f08013bb6348853d09263bb42664abd8c7a18fc55e4fa38f2a1dba55ecf5f15793e867d08fa3116a04344cc4fa38212043c47b4fa191ba257c0858a648fdf3e843f7810d0fe93e86085810910713e7e3df877d0ac93e762eb8f9b8ca61a127ccc4930cba18b27cbc615059d3e562a685649ebf195c1ac8f5e9f2706f478f460f8a3e3e4c309860f0b62367c33f4f938a3e1f647c44f918aa615b27c7c74f0f053e3632e84cc9f17173444cc54d113216c27c4c51f09f13e1e2a6877b0f2616c27c2c5cb0a9e16c27c1c3a7077200b2722c01b1c893e06027809e9eff1dfc3d54f7d80621aea74cce9900e13dee03d82529b27194c6c94f7983b20dd27bbcd1b0d013dd62e4868a9ee701ec1eb83ec9ee317243434f6f8cee0a027b6c6591bdd3dae28a8ec69ed315342b34f678c520b6a7b2c3f50b613d8e1fa84f89af719246bd4f6187ea16da7afc6930d113d561938f549ebb00c475bc4411d6d1ab635686629eb7168c2b346ad8d5a1f1a7acc51f09f53d5e018806f1bf21e8a7aac64f0ccd3d4e22e808719513d46327866883ef07dc0fc862c9e9f18b40fc83389e9b020414386ca9e9703c46dd4f498802101c289812c9e8f020c22187789e8b0a540db86c682370c6c08d82dc8a5714c42954f438c821a027a0c1bd01893cfe2a68d2c9e7b168c2b58d2b9a56198a797c0651e5d3cee2a685689e73344c1264f37881a102c6434ecb9d9616ca79ac5fd0d561f12754c37d08823aa41e24f3382be31d2798cdeb09f53cbe03484ce9e5b039c06f8c8c9e57098c12b4f298b5a0962793c57f07953c9627b83f69e4701440944f218b1e08fa733c03f1ccd3c7e14e80c49e3b1ad40374f1b895613b278cc0ed01e231da78bce8b00dd36ee02e8dba9e2b01540164f138d221a12788c5590cb618b237ec287054e1bf412b4f0f889215e41e34f0d8b66226e1a0825506651f663b887d90ede1e542e685b10c1a19fa44ac34d057e0cca446c1d9109314542a048078a96159a3cfc5830f0a1dea3a5c3251a8d1b9e18d831d84260b52110c11f06360b5a0e2c515096504b624d8506824f04b400d8126834301f403f874b1136201c110879f0dce0cf44248699063a0ae416b8107034207141ba482d8b9a1a02110c8070e96226c19f833d105a212444a831d05723b3c16a822111193bd625986270ad93b6e24a87209da31254259489d8d3219e244cc5650efe1e62442c6950cf121de2dd860a90d31dbc3a684168edb144424a84b48e97225476d888d010601f4767879d0e9e1d2c4348f0d1db622343a588691d9e1e743b8874f0eda3bd4041807d096e0e4c20b474b9da21efc3a5889d1bda3b6c4468f0f10ee168c44c85bd08ea182c34d84e511093c3e76d888d1d9e1e743b8876d1dea))) (q (q (ReplayFast.packedGroup 6 0x216642c8b5a910b101c1c08884913b096c0628f9303763fbc19a488588ea10d242cc51f1691205e06d8e1a8edf18bc442454380b2024a23ec69b0a8511ae3478baa8653153476e876e8127096c34e846b080e009401483810652024c23e841d0c1511f676a84350c3e11f47408334812711ac0498425018a3b541a8861f06690ca61978329032511ae23584551dfd1ff673d81828fef18bc44e405980b20552341cef10ae516e62e58b0e8ae7153c2e885b888ef07ac2b9436b9a363b9a1b4c3b10ae505562898507094618ac30e812d066a19e40aa8ec10682097412d825507e61a74349833d06d226744cb899f13460dac4c94369867a0da43fe84d90fed0da628983f907f60da4016436b8d06367c7814369812a0d440628477076610d20aac5130a0e187433c862b066a097412d84a3025a0fec1fc835106d60da41a6815102aa006404a80c50506011c23b80e8901b1e540bec7d70d010556095802d00c605540be40598fe60162404c7c11bd91fce34f87f29003278c0878b168fe70cbc28986790c321a2419888590a060fe412a83f31f4e3e74032806700d20c2426b885d0c6218bc790833d1012200440b880d10261fdc3f9854d1e0618e424582b51de31e6c3cc4ee78b9e3d0a5d9c1b901892166281851307f20fec0c8825d0cf221647ce802d08f6024c0ab48598c3218bc032806910aa20e426b84db10751aee1fd86bb107a216235dcbb304ba06441fd8f990d752ece12a83f3151e2a4c2a685b70f321dfc34e869905062a5454b81fd1eb52eae77b86888fc30cf44cb405984ba064402c8ee707f620f435d40599dce201402c417d82fa1f8242cc25d032200b41118282909f085c2ba480584ba06441fd88051e421aea402c805109e0fe423b8f44909f09740c883fb1de21aea423c6391a59210e10b8282900b144c21a83b104ba0644289843507f20fec1f983b3005a0e4c34e86990d262eac421833d101a20044048817100a16747c548439086212c423884f10aa21642cf8f8a975701a4033869d1e4e165a5d1c29f0c052e7e34586890ca6408a3fac0f502551fbe26f88f080b33b9c281851307f609840c88331065e097433c80590d7700b410a828282af10d402a828280b31864317840900320194033806902560c2426b815708363ecc02c833d0fe90166034806700c601645cf86bb0fde043c7be46bb979e2f145e38bbf17922df40db803d052a111c06486ba973f019c0328bab173a2e7c5d1810f05c21fca0abc06900ce0194031805908123ed40ab8bb30fde0cf47bec06700ca018c3db87f3171a2e141708b7e97672f3c5e68bc5177e2df421e80cf036e0a547be415797562dec5ce8bad17622ecc5cf8ba3036e055c06a844701da131c14a8dba9f6b18bc7d9ceed10713b9e1fc83fb0846108404a80931dce20f47ce4f9f867a27127cec25b031e03127ccc33d0ff93b9e7738f9897e314c429b8bf09f33064412e802d1e431fd419e88389dcf3b9c7908f4584b6063c0628699067a13944094f27853e17aa790c32f1de70dcc1b781b906460772773c1911dcd292e31c863f14953b9e7738ef104ba00b2778c69909ca2152776c4e509b229f2773c7070372096c062806900c60fa2764c4e509ce23926fdc0d51bf537ce0d58df29cb303cc72c4e9f88aa3d223cfc59d0f3d39de2cf8f9e9ce719047f84e2f81b638ba72dc05f1e89393e0688e4e8a5710f42954729852a1ca26e1c43f1b85224e0778ffa807700ec7fa460f8b9a183a43fc1b11f6521d63198f9890e306d474f486f88923c9a436c0cf1ced21ae348854090cf1a6c72d485d8b7a373a3e4c0d90f911f0e06b87c28f7301843dc483f8872403241bc0391ff918260dd8608906b195477648338b3a201a418c2a31e4120be18c8ee68f4703243d143598d260d62415c68f1f3920a61938f508fdb012c739432983720dca13bc27706521fb2413c01d003e209612f80c30801208e2bf86a0901f0cf4407481f8a0e18ac19c480b816a02dc12f802b08011fb619e833b101e16fc3f64707865e0dca2dac62506650ca613b8329082b0cf44054329865219dc03f808300fa0cec19e85b50fda170c40f879d0e9e1dc47648417082a0e4c22c8803072e1c1c43a84b30912125427e887e903f020c0408ecf1e06224a40ec7c10cc516d619e8329010601f404085b50b6e1e743a78ec9082a116438387fe8fbf18946af45b58cde153c0d086531d990ca619485c30b821f7a194c32910ce171419d882a86530ca42da881d0b7a0cec418481d8b6a1f7e19d88228b6b16fc2e2886c865319bc19d83290b8a21ac76787990f821d2c43785a30cc637b431f85b51bce2172194c66f104620bc76787990f3a1f043b883291066168c3318ded0c6e18fc31d8835103e06841a9830f047a1c1615f830086531c144128665104e13743ef83291a791c1603f80830e42122424a84fd105116d61a9887084ef1c1442882770b6a211441f88370b8a20744268ecf0a9a1e647da902c907f20fc2da8845010601f420a87490f263bc241fc5b5108a1c14428902f106e1174779883ea05f09dc38288510bf2171440e884d1d9e15343cc902d84de1dfc2b34ef388b21c1e33b866f0a7916d638288510cee19bc041807d0b82213441b85b50f3a1d3c76484151de620fa2dac70510a219bc04180810b6a) (ReplayFast.packedGroup 6 0x9d420b4a5d92c627e619d894a93230cec4a3489f80b2150c0fc825507e60cf444f49838cb61c1244fc89f11470cfc4fc489f867e1a744fa89eb072e3b143ce874f113b3b9420948258d2a1f6a2a1c027005220920fcc8270a8610040fc8d48910f013404c4327847a166202cc059064e1a7443cc27f0502182c10a8483013120e680f8f8f082d1fde19e89a0864f0c9c02c87f38d3a1f6c2a184008fb7113404946839f0615b227fc4a30322141a193c69d08d61f6c02c86831e4213fc23583271de211ac34e825b04aa11ec1f98ec5067a1e544d189a10fae18e4433860b0c06265c22684830b9210040628f9d0cfe0e341a8852106e622744c9468388d61a7434187db9aee1f6a341c4ff08d60c9c34e825500b211ec1f986830fe60e5c3fb89df1cee275c26d888513551fde235833d064d1fce19e898a8d073b1419e87990f3a1dfc3a788790f8215344c789910c7220144c4868312d60ad43cd848909161e0c4c14683869a0dbc18884e9115513fe235832709fe0cf44e744ff88d60c9c27f8573867a266227fc46b064e1a7412a83f309fe1fdc28785011ffa35dc19e89d5138225d44e682b50d06122c4d48f5509ce22d227fc46b064e0cf44e984e510ce2702235c69d06a611ac34485010fbd0c9e34e825500b211ec1f98573064e29a45378ec50f2a1f5c41c8a6d0fee143c27f850114c63ff43f9884d8b92180a3f9ca3f0c8a1a0433f83410a420dcc1b783350fe6297a41cc3f304aa29a476287950fae20e434e825b08f618e4433860b0c06298c22684830b9210040628f9d0cfe0e341a8852106e6227452f432780b211ec4268a57110e2abc3fb850f09fe2a4c19384d90c9e29e2448c44d0801221e1cb8e77154a136c53c888589361e0a426c25507e63b143cc879d0efe1d3c4268879872e407c20b81fd010a0a0a426c3f304aa3b143ca87d70d3a11ec52e884d14b61fdc28784ff0a02294443c8d7714a921e62e886411e8619fc1a0852106e60dbc7df83350fe6293a426c86709ca2942402c6390fbb167c331457387e6016434e847b14ca2a8c3ee8aa10fee143c27f8501151e15cc6bb8a9a8ae72a7412a85d10ae619043ca87d71e8619fc1a0852106e60dbc7df833514ea1fce31282c71c9a135a3eec86709ca2a3a3edc60b0c06113471e46bb96a2136459846078cb2164a2dac2bf1e2111ee1c384530801109610b827e87f316d4344432989b6269a0abc3330382064a02cc0590d3a0a04210860a82ab1054426405984b601640aa8b5b02ae113423d80c50a2e1a7c0e9854082af016428b8ee082ab1fcc0aa405980b2210c02c8279084615d202cc15700b21074194844d0842107444243298fee055c12a83f3173e0ca2049c4550c0d01660ab825b00b201fc03e825507e6024c5cf8ffb06521fdc21283f9192e326464a85f71146221c44f885110f22eac44843f982ae0fe4059903887f3055c19783f304aa024c5cf83290d323bca0abc15500b2055c21086bb065e0fe43ed8e191f391aee0aa88050d75055e0aa81910a260fec12e80590fb600b404a81568fb71f7419e87daa05740ac26750418caa18b281fc07b024540f631f897ea077101c2268434a073064c05b8029080d40be1c084b29feb0c3c17f4ff18f321dfc7ca43278d32139c26c8667099a0c9c4854fb58052007c0944fa789161e6a7cfc2b5059d2d6e0128b5a9e8b189c2c94f05893a00b277bc143099d349611e859696b702f42034b598d3e3c125a4c6930d091e0e32c84cc8d07153c32086828ec31d843c14543871e0e042b641f983f207ac2b7405980b209541f985430e963e7c3188b9f169234945ac833d1dee26725acca611e8a29a25a4c63116b22d6c5a48ff11a4a0cf47da8ff50c1e3e9c81889c29feb13944d94ff1867a139469289c4969318c45ad8b491a4a3fc48188ff50c1e3e9c5484ff589ca2a027f8c4e515312d263188d2516912d6e5ad833d13be3fd469289c896b72abc5ad8d25152d2d663188ff1205e0cf45ac89e513763e9c81889d8a05f34948174ff19fe22aca81bc5a11eb6202640487d4a06b127c0164fb589ca3e225accfb51a4a2d62819c6270c4213327d3c6410ba215cc7d3817d8f2a0d040be4fa7891a153c32085730f321e743cd877105663e9c75f503187623e42817c4e515290c0e181902d837e03ec0c94f9f8e96150c02c825507e62e7c194869f1f3d40362d185fc9f3f09547cf4ffd869a3efa7fdc4550bd53fc619e89e29fdf0cf44ef4f9f86523e6e28b8f9a86530ca47cf8fef067a3bde77b89969fdf3fc419e89cb139227047f789c69fe33fc419e84e51feb26f430789e69fe30cf44f28bab13a13e7e7788f9f067a13944ef4fb589ca2dd2194cfb5065229847a2cf4514dd0ca61948a8f15322a5c54a8fef8b463c0c31c881d903a1e62194c32909ca2d6e545860f156d0ca65448ab5153e0ca45ad4fb5955e2a4c2728a68973f1a4c1a98b9e9f670d047d3c18706693e6619e89d09f17061c1a0879b05660cd27c4c33d13953df63cb87a90bf53d6e32085cf0cfd3d16535860f14c52eae2a685b7067a1e745d589ba96230cf44f04b0996122c42326c64d0b252c262e78b089def26544d1860f133d3bc619e899c9dbb17342e88b0a9cf7043c08688be9c3717342e88aa697571dc45adc48d1f112d2654984e5155d)) (q (ReplayFast.packedGroup 6 0xfd43074e198a9e17447868f429b9f124c2594d8d8c72173c2d087ce973f196c11e85530b2927de24484b293233cd46f648858b9e16842fd48258b8240c23ecc4910a4e1f6427c481f857e0d8c1994695912a0d3444245ff87021012136cb9f0d2609b202cc0590bfd0c5e0a584d680b3016428883170c663b542df80890c66144476a85bf103d0c5e18b869500b226444128403089a11544fb86770c0127de4c88059062e20944fb8404904b16f428c8825080e27de1c6902e9323016424a8511132240bc780499180b2144418b86950c663a124afc65b0ab618b240ec5270a3e2ca23e0c7c103f1202e77f89f68fb70cfc4b446c19ad60cca326c3391ac20cd218bc3170bff016440585b58c6616f428c8ed488d70afc43a431780b218cc2888ed50b7e0c5c235901d12cd11ae18b80590a2218cc76a85bf067a193218bc059092a1444283818f0c663b5418b85bd08f616ec7eb85bf07e617fc235895f12d220742da896088d717fc02c84950a22141c0c786331daa0c5c2de847b1fae16fc1f986c1067e16d431c846b072612ca360c5bf0fb517fe02c86330a223b542de847b0b763f5c2df84950a0e063c1f9833d0d8226446e785b58b6a11542ff85db080203141c08d8c9b9f207419d89488d8312542888507031e18cc76a83170b7e1b026d1c557041a15ba6c4c7990f12160a6bfc051097134ae7d98d889a4b17445d58d9f1e8511de23b825e996f097c52ec3510665207631c859f103a2eaa4c1cf450999258e6958f94927b061c19c48a389162c8244ec33d132120e619e8948904f022440fc33b067a252a044c8a312c5016602c80890b7a202e77984028fb70cfc4ff44778aae11da044c05901111d3e11e8982811302243a4c69d10b91b0619d8950882f042c473438f8c32186c2c940898d3a1f6c2014059871e016404484170b7e227a281c4c7191d105e19e838e882711fc302438f80b216fc044836593da0cfc4ab408980b2022433b866f06ca0c5e1a985bd1fae16fc337868b07f211542ef880b018909b61a983f8811301642df808914ba16fc70c408984da0cec04442758eea1d02044c26d00b216fc13a83170a061d3c4a880590b7e19cc7eb85bd0cee13fc1f9838f1276191415a83970a9a11ec40f8749082e104c06780890ef61a8c244848b0f062502044c0590b7e0e5c2de847b0cee13fc7eb85f1203e080c04485b50d82115438784010562007c1c0812b196d1d262a683f30e921e4c2d885c90b69207e2a682cd203e12a46d1474f867a09b2281c0590b7e16f413b826c862f01642df826d0b7635fa13ac5bf0cde0fcc13a854d0a060e5c19e894912a219045d587990efe15942cf894f062e199449d8941056a3e9a281c5bd0b7e09de19e893c84eb16ec2df8d7e84db01642dd83f304ee3b94281839704ea3b141368269107109d61cb82748b6b165c6b585b5031e207a2dac23b0c0a11346c345038b7a0cfc4aa438f8cb63ff444a8503104e07dc2da802c84ef01642df85bd0b760fcc4fa89eb13fe34941cb864508d601642df83f304ee16ec2de893913ea27ac2a68645072e206c33b84ff0be20e3c2e484550b6210043ce8795003e0e043a787d70256105c209867f0d02033c0cf843d06860d141568cb6871f16fc2de847b1fae19dc2cb8d6b103e063c302844d08020e3c2c986250666120c44e446b8b7e16ec4fa854d13fe19bc23589f70b621e643ca877f0fae15942cf89fd1b9e19944f989ef1e43148433f4eff867e2582772c33f12bd373e33b866f193134962de85bb0b7e19cc1f989f513d627a41cb82bf1b9e196c69284551f4a10041c6862c9bcb35ac44a4d258b7a11ec6924dcf8b7e16ec4fa854d0cde11ac4fb85b10f321dfc2b2859f062e27f21b2c18f06ca141c31186889b6b1e143de4c958a9618ec6f24a458c7629125adc49b0edd27e632d8304928f154c193c65b064d016602c869d1b9d22761a780c4910b35ac38247f38cba050c26847dd853e3bfa3b7c6590a870f5c26643178ca20c5a235cdb513fd0c5e18b866680b311ac02c41f98c761f7202cc05903f22d6c0fc80590a85027e026809e8a870cf42a141f980b2227477289f90fe607e2326c33b129d07e602c81f9113a3b9423d88851dca11ec19d83f3128e253c4a8876f0a02225464a8339066e24ec3e986290682191434085c90ba219344a448858676251c8098e771292136c4428940992b15343cb8c950b613b963f98ee49e031004779c44d08aa1812772c3f312c625544af83970a9a1a74784860b0b9211642d88f010825227602c889d1c330cf4451489d867a227264cc47f0a79325e26d84e5164522763f9889c9757153c2e885b0913b07e423d805907e6227464b8501066e0ce41a08629057e2eac2a6833f203a27fc4f486451c3217242e8864d13ed325e44e80590ede407244ec059113a143c19f84e513e522760fc805907e61a7433c861f06662eac2a68341113a0e5c19f89ff0c72325c2098459193238663408d9f0b61326634e85c90c01325e31c87491a361a0464ac5c91e112eae19f89f4913b0cfc4f541f980b207e444e8b5b92ae227e19d893e913b0cf402c81f90a870cfc4f641f980b2150c0fc825507e6227c52e8b5b0d3a2644762879d06761d3c49e901311392d6e4aa893912be0e5c76282758f321e743bf874f203e) (ReplayFast.packedGroup 6 0x20f489389c11c0e07f410a912d139237b40fc85a31386271c34e860b0c06176442e84830b92176c4c28099138a0314140825520da3a043cc836f223e1dfc19181b91e76407c19a8fb30726265c6ad8fb6a25b20f46bb83250d32270c1b78375068206f489589c70c16180c1528ddca2573b9c6e388329c0f09fc7038d851391381e13f8283224e270441e8ded03f2168c4e189c71e121a7430585d910ba0a7c24180c51d4e381c12691298b1e0fb2893c67b042e09fc6c289c91bda15bc2a989c30b42271c784869d224b182c891c46f1c7936166bb83250626344c1254701861636120f3c1e70e02095a890c0db087a3662885c54d0f021e548858566a23f1a741b94f7d9efa16c288ec05521c5446e2df8ed4a23313dc66350f38efa1d742b582cd0959065606d82ab08ca1d6c3884189806603bc0ca80d1031243cc0375117836a130c86f5011888e39f27f6c44106fa0f127e6c1bb02e20772735c1ad026921f60da8e6a90c30de442ac4ab073520ee28890108fd30ed42e18f9081731fa441e80b91e5e137c7f640bb817a02ec2df85e890270c8c7e647e9907a02e479784df1075071e1378d98817302e47e7885481731d2c797887d1f9a0c3c19188610fd204c43f4883d017202c403280210032204c09181dd038e04246575115876a3c02889c323030544462638ce0856f0adc6ab483d80ce018c12883191079443e2888504a21b1df43cb8807221741b40fe825504fd44262df8f08a20f026414150cf876a3e423cfc6410f3d38be1468e2e91071704441403b819a00ea768c5c3219d3ab62888ed08c1303cc30448358a2a20d2446c69f111910c60d48eac885f10c433b842e9e9701fc7a545e38ca6178c34351058ada368c7c1510384b60cda880c1fd0ad543fe0ed8fc690f7177443d4fc786ba0d6c0624f4585860b0432d8fc70aa6422c7c18f4521a143f605a80b70bd543ee05f80c10bd543e62ed8604a1ef188c3128104a1eb037404d43ad8aaa0eb42b650f38dc21ac22c6c58d0c5943c624684aca1df196c2cc50cf8aae08442b74b4580a604a240ec81d219e2d12876c13d020943ae15f8d8a99e33344655826b19e13e9e7d38a1ea1d3434c30250e7837e0532436c03d10d9439615c82d6a16306fc07d814a96432c848588b3aa1c70e0401650e1826a002c3bc50df81da04d21c6c38d07fd437618283010386053284fc2a50bdd0c1e18382fe9147427c4518af6a1b7196c868862ca1b30c1486bc0ff0c59435615d82bd0059434616090d09bbf013c6ef50d3816a02dc2f750d1858600b2867c5211641362e32e8d8a9f1b3e3432e90cd8c560c02837c8d90a4e235a489d06f1226149c48250cb922a147448850c981ee03e431650c789ae03f431650a38c72428a404c8091fb93a061a78e80a15742ac41650c5868220b247dc8fb09b613a448550c389c623f2860cb17126a137459f4aef95de136c27488c695df283427188c491f72bbc27188faa17f3b5c77150bd9426286c26e88cca17718e431e8b40959b18e431f8acca173167c2d18aa6a16f188c25950b58a9a16c2859c47f07dd42c61fa8ad6a15f0c6477d50ad88e637aa855c89b20d942a684682d4a14f1a4429e50a5947208045595081a102284a851c6430c8a2afa83cc54d04020ad483c4f318c86149c2488f310cfd42862398546a13f12342488af29647245c2718b229f473e8c691509b89be426a84ec4eb11ed426e2758906a133137c57550978cb218b4807c559201d41462ad9050a12b149c27d49f7872627da695c5a310123bca27dc7bf0f7a1dac68d8d2b09f5424e18790918d3a0dba847c4df09ca2832846c20b043200b2845c65b047a15641e88598a1130ad4322879aa10f0c8c77d4deb87ae0f9a6c0c51f1eb237ac6c04d9f8b9a415c6cf85b2a10b036c37e508380f60fb27f8cff120d91c0e1438702a1030cec536507f8906181283ec4e909b6241283dc4eb0fdd340e1fa8d029eef3ddc3d34705815e1dcc29446c1857e1b0438250798d461dec7b45077856a19243cd5075858e1932734c0511cd141ce6e38f689cab193c72a50718a3e148458f506f8a3e1484481480d901a41b62a685b28d531744354506b8b962aaa7a7cf4f0c9938962348e249d7f3afc834cfa30b61419e1e985e88ec312b43b08f94a0cb0e241ee5063809604a21b4c5c106d14186349868aa0bf086c2b8505d889a100a82dc5cd132141661fa8f84a0af1734322867ea0ab09542d946078aa6181a6b7c6531d991f7e3ef8d6e8c0317742378600a05f1964817505387ae0fba828c2370b31413e0f180170dfe095a826c5530ae1412e18887e68c0f0f5c30350498b763f8a823c5bb0ae940be1eb859889fb40bc27e5045891a348a821c45d207717342fd4f59891a3d6281cc21d0ae93b2e765866296032c0427589009a631bd469850319f4a0cca564c6390c7e18ec564502f830e3e72809c54f0b9616ca520c63f0c7a29027ebc5990b2608ec2f54a7194e22a3428e8a7e94e3148428f8a708fb30fd43ec48db9fae236c2718a729faf13ac26f88d69f673e9419a4fa7919a138450d4fa5858a0b1c0164f9d8fbe3b327c7c90b07ea23aa7aad03b08653d1610e85709adf1a4c1a98d6f066e0a7c3434f438caa3b32786c6231d9b1a4c7664f018b7615b277fc38108013bce2e68fdc9d0b)))) (q (q (q (ReplayFast.packedGroup 6 0x41ee318866d0c6619cc57585a30b3e2bc4576918115d241ec305863310e6421c30f866d0ce6180c8bb81bd03720cd28c0c6750cda32628bfc4e9120d45f630c861d07a613328bdc4830c1545e63178635125e043455451778bb637728bac0e101ba0fba0ebc6750cda12040eb854691e318cc31a88d7115e043c4784861807e2182865c6330c6a269c539810f15d1244e48990cb12410c2632d8308a0e741cc4164ecb8a9e172c2d08ecaa2e70c64848517183723e72862c5cb218a3e128b7c653169145b61a9836ea2d7085c8b4c5c30add459e07181dc877714641dd84b2a2cb1954344516389360e328b0c0d30bf2439a704ce0900d9457e2d189cca2bb124c32e814309a53f663198fd89fbb147c7ee515b8a1e064a87ac04321e9456602984b29ec712447b151578b9a16ca8aad12720d9454e0288d5b0246064419a51518b8215d28a7c0f501f2141a8a6c29f1bb9452e8958936966f2cdc49784dd1619452614a822ea28f0fec1c850cd8c4643328a2c57d1a8d1c9e2be82950e4d450e22488229fab00dc1bd840f1faa343e0648070866f09540c383369a1b0c3c11e824a99d71a4c7e3868899d3146425d4ce799ce33a4686857f1a21339e6878ce70af233aa687c57d0af6343a8a0c2d306e944fe15285eaa27b009c09140f181e204d2704ce09054d44ee26284eca2730df422083c6a267113477f51318e1e1f0a893c1e304c61bf287cc94f0676259a873c287055d42f639b86c29f7703ec8734ee7808a2b92703c04502512d865a68b0309ca2d826c7c453070e0f726bbc57b1f761be43c885a49a8f3af41e38d33801e31b600a8d9c943f16ec78442e580ba017c1724a098cde09fa503c5bf04fd281619190909407143c28349eb9d020dba461c143030520860698c6d00e11a6602a8e3f04490b6621c846484ef0b6413b89ea874f124c266432180aa089216cc2d914161a6416c8a0b064234f216cc821074e281c2cf85a1140a282410d85bb1a6615bc1da8629140613a4461831f05b10e9e1d38a050b46287c5044cd1a1aa00b408a82d6943f20848578319212206f450f85d90bb603140ed8d8e943f41fc302846f018a0a842cb83e304a1270e28a847f0d3614f24c2c07b20a50e9e410821b0aa615c41dc83a7076a435450182d5063e13a44614385823e12da16cc5bb0436368c699856f05b20e14029811500592316315862509a120f641e88c909ca2312466ca13143e139c466483d89d613a4507480595de42f23ffc5fb1efe15923fdc7fb0e9627223fdc83d138633446a386770cde20144e385cf0ff6170c2e08945138a26142a791270ffe0dbc1a08ee70fa61e5c13285b28fff153c2d085cf0c8217f43d487ab0f4e1e5c3c48d1b1f0a16047ad83f307ea13044d98ea5134d1fee41e89c319a2351c40289c70b42173c3ff87fb138235dc1878d1d224e07e44b98345068644e26bbc9c1100a381c4e348058b7e16ec4a289c1138a167c8938d770f7e201241eccd11a8e20f42df8945224e3bec8488253037a3e46071807b03b920f66688d47107935de3be8f690402352c4ae483d938e35dc4e486391f220c644ae883d1382168c6f6833b0f7e1f144a287970d5617144e28985218f17344b190b5218b102c2fd483d9aee2724339883c9f23271c6bb89c90ce63e444e0883d8aa620f42b883b5132e136c4d3865907ae41447c19055893e431a7c8c9c91c0f18e433785a31bda1ef468d836f218a27126a3c1fd1c0e27046a389c31aee272431c8f91138e168c696854d13893e466a389c30cde20f42df8945224e0dbc6c7cefb037a363c30290f90bb2031407183ef0b1e09426a3c66f20aa271c2df8945224e3e446a389c8a24f0c6489850558a961904895859d068234b44e4832506dd381e2e18e069b1f06f423780e7018a07741508d8e9f23167c40387810f8a2012668c74b13923e444e08cd10f7a346c31c91330d020d043df8797224e1524314833320aa2712899c5c91e1244ea896c21b056d3e464e4863919a21ef468d87bf0f2e3e444a2833b12ba44cc3408341225a3b8a899d1332277271c2e689c49f2344cc4e38f9119a21f1489a89c4a2731ef468d87c50d5617ec7ee9121201944d62e6910aa2671a744e4863919a21ef468d87bf0f2e182c30185c90d020d0434e911f06de039c19181dd03720cdc896c25520da27127c8c9c90c7233443de8d1b0f7e1e5c41e8f911382167c2d189c3138e1a7430586030b92176c34089c5068241b412a912e9f23272433d912d138e3e44824512d8b42270c2a991278ade3e4610b8e07843633c6898894499a3381c4a28f9119e2271c66889c91bda44d42d189c31fc62702668cd77064a19a44e186250c42355c2b7895d138208042ce8cd099e319ec7c8904913821a74703860b0c061144678874b1392167c89389c299e325146f689c9064a361412986ef19e1412634e90490c16180c2ba84510bde0a8c1f2824c9f23381c4a28f91138644b44e481f9226544b60fe8945225a44ca89ac5a11bd93e4641e8d77139237b489a89c70b4627047c883b5074e083410e8997005a13a426d88b3134e04f41eb8659226f127c26951358d3a182c30185d9224d44ce4e0821b22630cec4ae512f866e0dcc0dc8ddca24f20f42418e810d3a35dc4e4836f06e63f3419188b309c6269c1eb84ce9c0f) (ReplayFast.packedGroup 6 0x174c2d685d51915174e2e98d9d8896323a6b0c5f50af63584040807f18fe0cbc63b4d618512017c6ce82ad03be07941308d6118fd313e2bd8e99189d17560d185d508b2472c7968c790356323a8e5c45300d215ec78f8c7f03ca36dc6aa8dad04c61abc63d847b0836321c7588c5f2393091c64145d5a392175464251c9836e323a2eacc8d0bea0a242ea91c798ee450e0d88c8e8bab15ec0558c8f065e31fc6db86f90eb61cac23385250ba93a66001800d1d3138be7018c5e9b5731d47998daa8e5b38bc2bc828d0bee036c21d870d0e121c446e5872d0eb60f2c2ea84670a42323a737cc81051a036c8a18c7d1cde47161208c829cdf320414685f701b631ec01a8e6ea383470463c8e4d01f631dc0d791c386ce32128e0c1a518ee46fe19190b0a37b05cc64151bb8bea3202456c8ad1166139445e51b989d213ac57c409b84fe026a8dbc5e704a5285651e8a2109ca2852657c15f02ca059c65741c981a20722466c83d119946d620b89008293052432e84d0a3671a3c8b244f9892213e265ecf37197932fe8d98cbf081e32328d9c4110816322a80cc43b203146c662e8c4d0afe304a8d7c05507813d5e0648f56a35b012c0954f17809e18c43198f16a2f3014c0954f17870245e216cc40b05b138fe3188633003a38fa627c2970d89305606a8f16981b30342bd857d189d303660a8579181946ae210847a9cf7004c1e24961916e266c0868960882f39ec20b89689d470614751817ea35308f412851a7876a373a421c5c31085251e1eb8946a34b036c89350698726373a27cc3f520d213e28d1c6250c52164a8d0c6290ae1467e1228598a33b31ec2b18c869c67065c0e5472785c21c9a3dcc7b91c6621fa8cdc5c10ad941de24883f520ee1e642d85199822e04f40c05197a32e09748185197805a06447d947078e0e0a028cac3971f293ea67d48a6ca30f19b4339860aa14f167c4964fe5a1722a6c2d08a9e9f530e5c52d4c9981aa034c61448f18efa15aa20cc7390ec50216042845d083122a671a8fec90d7036c1534543a13a46247d444a98cea3a4470f90a710d60a948c48ddc83af075c254830f187112a68c388f10c6a18cc3188fa10c5e32642549195232e043c45e88a90c7e0ad42a18fe5116d465e8ca84ab0c6618d431891971f413ea633a866d1f51465e31a862f11ca150c73b88dea32b18bc31a84e9021a042c4b34c99a30e18cc31a81d70c3e465419e88d502b2058c64c8c38a32b18cc456815902c630e430f8c9997be2fcc8588367066923c6319863511e2326427489930212297a8c8c7fb1395461e19181d71871460614b8289185d31560f08bf1851208b25f7cbf118aa2fba69cc43b1a723fb262ac5330a6e31528bcc423078145d61f683ef22ea432e2138e28988f0f7c6234eab819e3fb42068eaaa10f03546ff4c998c5e18d464c507b881a37ea764c1d9210d07460e88540993329f4317863320f5075e64c86310c5e18d40eb85431b0e3b248be90cb22f145f6318862f0c662c32764cec9016a19b4339860b0c060a9415191810c32187426684d107c609447e6918e9d93150c6c3918722fa3b228c7c66d06e545f68c7917d2312186430e80c10cda13447498372a313186430e81bb09a145f68c5917d0189461e8c09186a13b19d433685409b0f18c484e84e9231246046c38923231b1684493518989d2139448c859f122d427631886332326460457d859f213a2be257dcafb09d623e2865d0cb15421674559491989ca13a448c4ec98c6218bc3198b0d0c5e18d48658ec9152d461e318862f0c6618d47d08d87230e22f48c2c9a1021a259a6c3d1930b46167c6c3518389ca13a448e4b0d960e2c5c2ce8b0ca19718c43179179021a24d42ce89289b0f13a449641d79932186c30c81d71b0e0f5c11d85989b0f075c3178d87219646144ed50cb8c6218d4865919323062a6c08789cca307464c31a85a32172043c4ec50cb80f619b433991889b0f075c6c390cb230601ec3368673230e462630182a3064609428c1c1d72196167430f866d0c5e19cc8c489e2a19718c431786330c6a432a6c3c59f0b42361c30f866d0ce646248c94d878c62187c336867309ca361c8c18b4f2313180c14f82a50665460e318918113a1361e31886352312043c8c08a9e83af32646c3918307ae46448be918b0c6203140eb918f232613948ca8b4f0b3e46328cac6310c5e18cc2d085a316c1464e3188633232616842d18b02a32718c43198b0b960a167c58551918c3218740a084d0a31f19b4339917aa31b0f5c8be918b0cea186433686730c3a13440a080c51f5245ec5aa51898c6218d4272810f151d361e318862f0c6618d46c390cb960e2a8408789d29b0f326430c861d1b0e13448c183d307ae462c0a09189018a41fc8c34d879932462c8658d86a317186430e806500d2134a6c3c6190cda19cc30e918308ae13440a09189230e361c30551898c32187426881410c5e46242ce80c52316120c4f1518b8cda18bc339860b13c5462631789daa30f18bc3198635230a167458b810f1565461631786330c6a2c340878aa8a307186430e84cca2ef276c2ce89e2a19732642a1c6190c3a150a64cc62f0c6618d464c8a7d20f72bcc08789ae99333264318907b0c6a432c2d18a75021e26a2865ca7b021e26b264cd07b09ca19d43368c992195)) (q (ReplayFast.packedGroup 6 0x351c14a8c851c2e3ffc735cda91c05385e0de81c318f2056c63a4dbf853231f46478e030d5e374c3698e5b190a070c0e08c7518ee130c78c8e6a989f0a6463e801107be321c01b8e5d0dbf46ec14c8c7d00be068c6d9807f18ee06fc0e086de852f0a5c6274011814a323c2238c8900221abc8dd8e028dbf36ac64240119b5a1b7c36980ad053231f46df8577045a08bc0088e1718ea0b8464281bd18f2323c26187b49c2f068c06081bf18ee323c2218c8b070e3a1c2034dbf8da6385c6428dbf191d385e0de81c3038231e463a8f19191e1ed422184bd1b1e322a6dfc0a5015a0a6463e81a30182110c64583871b1e36ac0df8f4885330a646df8c790db206ec6fecf3318bd36fe8ce829902b631d464182ef048231ec01a81bf18ee01fc64081c3190a0a2c6478f4b192603440d18dfd204a31fc6898d210aee385c644429999020a6469dc0d701a634de63c86d918bd0a6605f8c83048a090462f8c7b23961adc3878d37190a0a6463a81bb18f240946df8c7f04c23f4214ccc83048a34dc642828b18be472c35b870f191e34ec1208c7b23e61b4c14c8fe7192631e40dc8f19054e40041318c891a4231fa69bd1f30da634ec0d181c303823ffc63a8f1919120a6409a8c931a6e20c27ffc1a30386070463a8f191ffe323a8f9c6af239646726e6c28d1b99472e03a8c809a77471463d8d3b190136be0dd81b918ea36bc63b4d3b8696317c01a82df01a601bc35786d31b92320c1778c751a763f9c8e58c769b9306f40e181c118f2372463a51eb887a382a1e4c3c9190d071e8dd8c5f03461b6463c815d18ea320c0df8245048e31dc63e8c8118f601fc02f829501ae071a8ddcf3302ce06ec63c4f4b9b3a32447a58c7d1e660a5c0d181bb18f203446274f4b80b6068c14c8f1f18ea06fc0dd8c7718f201fc0688e398ef21c247a54299853206f463c8e3902b646761a58c5e85330d2c62f829900fe31dc0dc8c7902b63f9a14ccc5f190a0a640d18c830482320463d8c8f01a600d42258e0a9fd3034c6404e398696323c22581c118ee317c0688f1f1c7137266e48c769fcf02fc6408e0998be321414580d1238a31ec704826104c631fc7e8c1f104bd3d2e6e68c809e3f0a346404e3989863d2a050c069018a3c7c1508c7f18fa320404081e51c72034c0508fc29a6f3f442c78d369fa312f401588711a6f140c644487188ae0f7237cc0ad01460a141be86f90aee08fc2f3802718f600d403886af0e720f1425e91eb0e4f070c0a846f981463adc01a91bc8de70a8c22b85e884eb321c1bc82748db30a3c1a5c24519050a3e7e88c7d1922038c03191bb190e1b646468451069632241bc828f18fe3e4c14f8c851c82323c63a84470e4d0a3e63e8c91069632242be8fd10db232348dd8c8701c6018c14780bf054a32147f388711b6e31d437c8743079212f40a78fbb05be1bcc63b487185c238b437c8743098a0f221a5c6d907c63232147cc7d03ca0a3c228834b1bb91b668dd8fd118fa324469b8c8910e23fa463f434b9c8206f40dc8c75191e321463b84c305c21b641a585770cf617ba7f4cc7d1922320406d85f9239207941478c8718f64674020826323a23fa41034fd19fa246ee64883e507c2323469b8c889fa3324463e8c93237647247e851bba37632427e8cc7b233a35da438c45701c6018c7c9829f190a03147208295037231d464782e11e3221c436d8da11fe6452271cc57d0af6322471c8c92846306cc02e82e11fa21b1c6e88dd7002208c27e8c00b001a3f427d8c08103ca3f0a36cc2310db23ec240bc5f7102d47c68f481cca3df069c0d491ed98ea0bdc64251eb8a0631d286bc0fd21ad47a60a9815b029631d2737c28704c63822725c1b5036206ac63a8c7718f2392c7378c5ea3cf1ce48998d211a2632242bb83ca9c2710f470951e5887e32328decc83048231ea8a4d1c918f543863aa87510dae43826ffcc8f0982323c39c813b02a6031c1e2800f0012320c03782ef05da374c63e8e5b190904ee6ff813b1d4705c46414da79b4e08ba72ec289190137fe8f18c8d07c604fe8eb8c88827706141778c7d18be050c0a982df014a10dc5ce818505e60ba41768c850276323421d8c891c0641943578577229104ee0a1813b027e37fc0728ea29bff050c09f806502a60b7c0528437173a46f462f818505de0bcc1748c7d1cba3224832857707be321c6ff86af229336b48a44e5d814a02b421b84491926031414f8c7f03ca397411551e3887a323a78ac3831e2947860338b9d00da01bc63d802f03d200dc0168383190d477e64182ef18e947762be8c909cdf320406d803500e21abc39c8e6f192611546478c8b09823fb28edc0e31e5a317c8ecc03523a9475e2238c8ea3ab035403851d3851632127f3c17b190534de0718063087601848ea800f06fa322c8eb8fe708aa474c2be8c7d054603140d181bd191e32142988d371901474e21d91d30795475e649872d1901475621d8fe7078a474e2608c8e9fcf372c3aa843b191e14c464086c981b61b22280c72d1921100e14f84550bde408c20084030d1e00ac2808fe704bd474613182aaa39f0bbc64142758af2467478782750b4947368328c88a39706e463c513385d6320a7f5c0811fd53fde1178db91b5a000c7fb472b802a3ee22eacc870ba7106c89940a1814215ec6db86f90e56) (ReplayFast.packedGroup 6 0x7060e080ff18ea0b8417b8c851906069c11842f799020bdc62f8135035e15dc1478d3b1d321b1217bc1c101fe31d42c8834b002206bc09a80ff18ea1b6463c81a7078e0bdc64685290aee2e746418247190231ec6488fdb1ac201fc6498c770b1616146ba43c78aee08ec14e8c8118fa31fc69d8fb0826b04d462f81c101fe31d41e38591990a0b841a5c34b18f90f1e09a8c5f086e00840088079018a0a9464983e323c904d607f8f33026a0294701413581d602ac07f8c750d5e1b4c2c88134835f00a436f81af191a0f8c62f83df190e00dc07f8f3307ba12f463a80eb191e06d409a8d4d189d06be647852908b200a436f83dd093e12f407f8c7500ba0a3c07581b5087a06bc62f86d9078e31e464884d10a7e36ec87087c90a66193c0d085a1111106be01486df07ba12f407f8c75051e03ac3728135035e36ea372c0ff1e651b8e1478d1318fe020470546df83820b7c07f8c75051e03ac01380c3086e114c2278457047e323c6458c8d192631f40da80830a521b7c6dd8c75078e0a5c62f46df81fe31d42c8c4c3191d070607f85911a9a1ad40e08c5f19023ccc36f46e19d62321a36fcd3b1c0507062c886dd0eb61b641f18c79191a0704640422b9d5e001c115459181fe31d42c881b5191d164607f8c7501d604cc6fe83c78db2057463c41af9a9a000c78e418b85c208aa07fc28f01d600a407d8c7700fe0f1c2c886e319260a8c6408c7d1a76017c07f818b1912323c3dd86de83170f1c3718c93054631f40c5829f18fe079414791dd0459062e1e386e319260a8c63e805f01f631dc6408d3b0b22030c03f828f01d600a43788dd70dc2062c36340ff878e1b8c64982a318fa0a7c63f81e5190234ec1528c85018603ec63b80ff01fa0a3c5ce85771d3a32240d786e504591b8e64086e318be016c07d8c771a76164403f828f1b3a1b2c3878d3b0e57373464846e3878e1b8c63e829b18fe34ec893824318f51b8e69d859101f631dc03f8c8f08961b8c62f87291a761caa437cd3b0afe1cae7ed91488dc7164414bc2971921164607d91c6878f008400883c7018a031c2c88c7d00be03ec63b807f01fe0a3c0758029191e06c443786df9916110c36f43c781ae0f1a36fc0af0dc621fa06bc0d71fd2317a06bc6d918f2035c64043c78dbe32141e38c8305da47021e3c4370b2231f402f80fb18ee01fc14780af0d961b1c3718da11b96351c6498c6d08a632242bf872b086e0f1a636c0fb18ee01fc14784370b2231f402f80af0dc603ac6364d4781d61154636cc6d191d06be0d7828f01d600a47f5818b8316110427a8d37880e322a636c87f191521be20384010a26141a3ddce9f10e11ee60108011018e14a4062845119191dce63683cc8e5315ec64846df81f60d0407e83348b23473c2c846a7806a382a2c8c0ff01fa009c5ce823f0d4e32242c4c5890b2218b2353c0ff01fa009c11f80fb18ee0a3c1a58c5f1fd2450c5ce82990696317c64984490aee01fc352458da002323a2c3c87d191d0d8e6468f2d01ca31e462f815b1c050bde01080e51c750a3e1478f1f192504e62c38138851f36bc14280eb004e0a3c22b84551912323c6458363047e0b7c17b8c75098e21f42c3cd4f1fd90bde0138daf050a0d8c11f80fb05ee3efa1b1c28f08ae322422a8c8b06fa323c6d780ad01d600a400d8021173a15dc1e3873b0dc23e9443f8299020631da147c285004236bc014801b004e2e747d2828f053208fc2f783630a57474c64042998b0e1632147c0291b5e0a14075802701fe128c0818c75080e31dc645828f0aee163c64487b9191d0a3e11f85ef06c63efa118c36718f108a60db91c105da32120e3c1ab1c25070629b8c8f087a068e3648c9083330344053c16700dd00460088c8d23c600446468529051e31e40538c850386070463a8c771e32323c0ae81991be5029e0088c8d0a5208a4053828f18f20a6463e805f03460a5405786eb191e14d40e381cc814f00446468529053231f403f80a718ee06fc0e08c75190a323c2618230851f0044646852904520a6463e81a3051e06e40de8c5f18ee38ac642452981aa036469b42298aee14ac6448011191a0a6463e80c1017e08a462f86d918f20f846488c870af614dc64986a70a5632240088c8d053231f402f81a30dbe363c25e8729015e1de43b9875108c6102426a84f50a52323a394c52b19120e1c14c8c7d052a32140e08e9e8dbf0044646829918fa017c0d18cbf08c61d4472e877884531b7c14c8c7d052a08a46428e171cd6372236fd1bb1b7e000c36f46a78102020c03f8c7f191631dc6c79023038246cc2f7452b8022323421d86a718ea06fc63b807f03460a6463e805f037631e406c81c3190a0a5405787730d8e372c64780c1017e384c2f884c10a560f2c437867b0aee17b464946a78a060044646872918f2036421d829918fa017c0d187bb190a070463b807f1a8e1a9c14c8daf9cba31f26a3c29923ba31f23ddc011191a1ca463c843b01b20a6463e829523ba08c2394c011191a10ec14c8c7d051e06e40de8c5f18ee323c64280d5098e1eea008cc811922004462f86d918f20a6463e81a30512035c1f18c890afa475c6a3401199220a6463e801101a231e40dd81b9037a31d463b8c8505c246ec6d787291a9a001c627c6b500e50046008829918fa068c6278c890afa))) (q (q (ReplayFast.packedGroup 6 0x324c0d78455047e323c64582df026e477c26381391fda00143a186b923a904d60548c5f1922320469d800f002208b4644858f08a60f6c6498c8f191608f411b815103e604d2116c5770152317c64085f91a761cb46498455191637143a0870f22c20ac463f82611ad508a614391d083eb08a40f9c1b518e907862e28ec083bf47a463c41c18a623a2c8ea4173805a0dfc1c38c8705b2322a054cc8123920704649806301523234072801102e6113c0628c7b069632442fa82851a761b6463c857b03c208b46aa8dd704c61c3463f87c3053a32120e0c06301523234072801102e6113c0628d3b053e31fc8e4912718f505ce0548c8d01ca1b6463c8063002232240b981c11926114406282a3053e0a9463e8c7f190a36dc6eb870d204a45220e0cc890152323464885f523920f9413a417381ca324403180110afa15e463e8c930546376a054c34b192217e436c8c79015231d40b987110eb61f2464741738db231e400787c3190a320c0b98dd881530a2469d8c910db231e40d380a9191210ec8a240a9838202a436c8c79034e0a2402f8c910bf234ec7098c8e81531b6463c81a70512017c69d8c91010602a40068c8b070e114c0ae86c90eaa43846eb84bd1cc208b20e0c6d918f214d464741af991e077c0308529086e07a40f88c7b18fe098c38181371c9504fe64085f91a76115c2298c93191604fc0f481f118f63ca463f413f88a6322c6478457192634ec007823f026e04d48ce4137836a06dc8f6413580b6020c1468437102e382c79b802f06fe3522098cc812266321409891ef05be34ec00782bf068e1c9437b8dd31b82478417e8c748263056c8ef405d848231ec35b870f001e04c4642813518ea0bbc3d0805d035231e209ac6af026232141208c7b0d6e1c3c36980b7173a06cc02e82df05e20b9c09b84bd098a473202ec0c7016a017468991e318fe3cb48128c788263090463d80c705d6344c080ce6f18fd03fe063807081af0a2469d800f0022374c6eb8e030456054c79982df029502be63a81b31b5502862bb85d30791017602d8d130bce31fc63d8081052200d46d9401587be321c62f805b00d2003c0088c7d1cba0054645805d192632041288eb10d5e36b40578c85014231e48a68c7f1c5a0b7c1708e4d18e9028669d805b014102be0088069190234ec1528ddd18f2028664781ab1e8d017600a8c8b00d231f472e8c5f07be321c22784590022111402e80c5018e3cb4128829718f206a40d381a5190a31d463b82ed237d01766488c7d0af6111462f8011016a02846428c8104a234ec75882970d5e06cc6d68c75045e0b7c8e0401598fa0f7c6438015192632046488c5f1a763ac435b870f1b9900560348011002a389423d401598be0f7c6438c811d62374c69d82a5053e321463f8081191e396c62f80a507be321c01b80710d6a1bac3578dad015602b40078011173a112c2218c93191600548e28c7d04a20174152829f190a31fc6d58e2d05be39340a58c7902a6015a02ec01100d2112c64980a507be321c01b80710d6a1bac0558ddd18f2059c02bc533039900561c3806907be113c12680570546163c01680c51c4a21c40fa81f30906458c82085ec801f040464491d7191e00540808c8901d603fc63a887d0dba1d0c0da84c7051e32041e28d3b001e374200ac01518fa03fc63a81b502023224263828f05be32046418d3b048a090462f8c7b006a01c435c86e31c161d0c2bb8fde802b320407f8c75036a040464484c7002a317c36c8c791ff2324200acd3b01fe31d40da81011912131c00a8c77051e00a402e857f192602bc0418c8b08aa064420340af81fe31d414781b51906040464484c701d636ec6e8815b05c2470c63c405d9d7a34cc1e640158202322407f8c7500ba0a3c03f81ad015e31f464080151a7615dc64784c7088e1b343a18772802b005464980ff18ea06b403f8101191201741478c811a7604fc366874301ae11546458c8f06fa131c1e240d78202322407f8c75002200546498c8101ae323c2638021018a34ec0d6828f00fe017409f86cd0eee00a4869867b0a5a13d427b8d3681af34ec00a8c93015e31f407f8c7502023224152829f190a31fc17091d70381005606b8101191211240578c7d0afe03fc63a81ad00fe017414786cb0d9a36843a18135190221bc7dc8c5f002a001c1e681311b6504d60808c89089203fc63a81ad051e01fc0578c7d0afe36e2057c0d7027e03fc63a81ad00fe0404644828f015e324c64182451922317c2bc86a4815f01fc07f8c75035a0a3c02e8135027e02bc6a68101191203ac01382a3047e0b7c2c3413f820204fa09ac18701fe040409a83c7191a06bc15080d701fe31d40808c8901d6008400884511bba031463c836301ca1abc62f86d302b616321e3cc8101ae03fc63a81ad00fe0404644805d051e10ec36582f78e1e399464841c181fe31d403f81ad051e017436586f71cad06be0c38101191203fc63a8021002204d415181af086e10ec0628c8d1e5a039463c8c8118be056c70441af81fe04040c3813505461ee42bb80ff18ea06b403f810119120a3c64182450d4a317a09ad0f72346164c3138104820303fc63a805d051e2e740d78135038231f42c78c931922040463b807f035a38e40d781c118fa08ec0108011018e14a4062844f1919040608081030b11) (ReplayFast.packedGroup 6 0x7c091415182a2042c086896482a3267c0848a6a8287050c4ca810914c1050e085810d12b504de803813709d213ac574413f92322bea006c00d1946326c1318ca0827719bc1b74137a00e04dc594413988e6350209bd00709ce2bca09ac1b922cd04c6098891f11fe13644874133826632c40b28c688267057c0ac8c64826304c483e88f4826313943f741019756153c6c440ff80fa0a1c13382ac81d316742a587fe81af2a942d08aac81630ebc67440ab876a12dc3138f00815318843118d688143124484a406d8da2044a02ec21f02420b6a02bc6710cde10b439e8432805f170c10b8fe2802b10f40db877880230a947a0400f81ea064a006c00d19de09ac667400d84e2099c666400b81b23a52002c00b0a56005416f801118fa015c63a80a918be003c63c815b001602b400280c7190203a4143800d18fe322468986f90aee322c65985d4802b015c63a80a918be003c63c815b001600140638c81050e0a2c63f8c851c060cbc3578e4318ed004672e800a801f002c640828b190a0a1c63f828d19260a2463e80ad00ae31d40068c89001e1abc28191e6801f0014640800b051231f48ed91bc801b002c1458c85050e31fc1468c93051231f48998d2080170014005800d23c63cb2006c00b015200140748c7923ae322400a91bd00ae31d40548c5f02b6320400280c700da040435b870f1902003400591d7191200140638d210e56324a006c00b05be003463e91e300ae31d400280a918be3cb463c87af1901003600280a918be478c796813118f1002e00580a918be015c63a800d1906056c118400d8016015c63a8005018e02a462f8c81001a1ad435b800f0dd61c3c63c82a7034e0cfc0e4400f86ce320a006c005018e02a4717400b9902001406380a918be016c02b8c75190a06cc00586c71bae1de4357800d18fa0b84115400d80ba015c63a8c85036602a462f805b000a031c00587790d5e00346438011005e00d463d81e9000a02d405880a918be003c11f8577005a438c1bf8c8b0fa23222008c05718ea32140d980a918be016c00280c700161de435780fe801b02a462f80370021002e02e8c8500ae31d400280b1001e02040418003001a31fc645800b18f607ac88e8c8700221abc6d6818b238a31f2008c005018e02a462f800f002202bc0378f2d03bd002e0028c8500ba002c63c8f2d0152317c00180c71ce23242005c0a918be002c02b8c7503660014063800f0022056c03686af0d6a1c8c36986eb191e1ed48f8852106910176642805d18fa02840558c87001e020463f81f10106322c00280b1223a31ec00582df00ae31d40d980c70152317c79980d681ff02a462f80ff0009035e0998da900d902ae64080a100160b7c02b8c75036600140548c5f01563cb463c815b02661b6c37b83468157001406380ab05ee1ada055c0a9015e317a050c2df00ae31d40d98005018e02a462f805b0ef21abc05580a1015e321a055c005018e02a462f805b1e5a31e42188c808143015c63a81b30152317c00280c70162003c5ce8c8305ce0bc405086a718f502860f48f1480bb015c63a8c850366001406380a918be3f8402b80a91bf9015e64780a918be320402e8c7d01ae1ba43aa8057191a10f429881a280af323c0548c5f000a031c0738c7902ce06ac02b405d801e004402e91cf0295017664080ab000a031c05a80b10152317c0078b9d0286017464484c909963644647823f10620f64649802d1922112c01785f503823cb4774405d82a6001406380a918be38dc0558153190212f400280c70152317c007873919061e8412080e91fda31ec645806d01420172055c0ab1912003c0088151029a054c00280c70152317c7018dff0d5d02ae007801102a2053409d815305be001406380b70152317c5ce80ab1e5a31e40c28c8105de0bb417982e918fa32148328289035215dc7fb40ab815211640078011029a001475180e8800b001409a8c8e800b04fc63f80ab026e32240348c81000a31f414480a918be34ec02d801102721b1c0418c8b08a6031414f8c9302e615dc74c4173800a31f439481a0827f02ac640800518fa0a240548c5f1a76016c04086c7027302a462f8c81000a035c63e40af806e4752055cc8f1902001463e82891a7602a462f80ab015e321409b8c8900d2004421e844b088632346498c8b054a36f2055c137191201a40548c5f1902001463e800f002202ac0a582df191e10f42258443191a324c6458dbd053e31fc7168dad0d5e3ac41ef8c86815702ac0548c5f1902001463e8d3b02a6323c06b86e9190605c402b8c78826f04e405581368273001463e91dd19020a240548c5f1a761a8209bcc81000a31f414480a918be34ec09b857723ae1a8209bcc81000a31f40548c5f192215f40d087cd191d001600282a31926320409b8c8d0bee10fc14d8c7f01020a84642828500ce34ec0548c5f027231ec0f485011912323c0548c5f00b6003c0db91eb0ef200bc3a88172827300d41318e00826f001414d8c7f0546324c6408d3b0152317c64885f5238a31ec12c82290b5a1c346458dd30ba61b82002c067002200146468dbd191604e409b8c88827300146468067002238ea09bcc8f000a32340338c91190202a462f8011018a11446498579051a1f4409ac1f5190500160338c810152317c0088c91018a04d409f8c890e5a)) (q (ReplayFast.packedGroup 6 0x19c031831904a102f63388374804b02f401285c508010b6e63082da8fc721cc3f284db0fc5319628d867898c318ac80d4c5f8a223c2a1e2c43b07891b7e2d086de989f01a403190b28dbf18ec36f48978b96022236fc5cb0dbd222e44b8f3d11152e761c98eac96f3189c311806900ce16625b9c1ab039521ce27484e310e52d762e585fa9563152c2ce856493eb227477289f490bf125468c4221929a0cf44fd41d58c7a18fc42f418186460752032c11f06360884031806503010886110862b06362d745584b6f87e60e42558c6f119a20e945584b5d85760882540c3b51ae219bc3388ef4945f28bc2fd4a0fa11e285c26d8a0e936726cc4d38527139529c675386ef0a2e366a51eca71147a2a025a5c66d0cea14f25a4c66d06e92bee34f8540902f18f440b44b98a2a12ea09bcd15097104c609b813095eb2d445b58b6716ca183c5a34ae989560d1a560c6e1096d0e7e255803f073d2ac668a8384955f18b4251c4a3155d12767b6849d20692abe250802c955b219c33b847c954b10fc2fb8466953b1a4474785410baa14f2549c6630f7e1e5c36f82630b652a1e31d8eca94f3345c5ae8b3f09b22c5a534c33d153d298626d90c294af1154200407f80fe3882523c4c301e128f654c852714e528be20585b0932b18cc7414983945228e451e912b145d25860a888bb021e238a4afc33d128124665b98b790b3a2daa488cb1b09ce2d7a47fca2f14721674514464f898a3fb20b0c03301a2058403745e18c9e178247ac1c509763bf4441c49902450eee1dd8627110523ce4e584e51345238610b904710ee1eec141488982ba318220bc417236a268c0848a6e8d073b44341487f80fe13dc221870490fb082410a802c8287050c479810f11b121be2c7847f0bd9212e24981c48217212c8c2810b021229b2425c8ff117a043c472483196ba139c58b4829812a048a40bc63f0c722b0237bc81d16951b8608b811d005906960d286f68d97144437045d581ce1b2a161c6410ba9087e161821e83e3086c0f84189834a06223ffc0d92031190e3218f208953462c25447f38b764122353c5c50d4d0a7634e829c83c3145c0f041a98cb206a2379c58f0de505ae0b58ee68fdf464c8be47e78062343a3e8c159222d1f36260901088671a4421947c38a223b0a3e0c6551d2d1eee07090ca8f730b0c86c47b581a63ada3d7c01b1cb11eae28b90a08c031a3c30047a18582257a3bbd1b704a11dce06f8e288ec3124c88781928e7b037c04c472d80a2360a37bc0cb1c651b96091812700a63ab2078c1ad01e11b3631190288ccb176430240898cca2a4c04486cd14f1035e136850481131bdc3728a690926022439480d68e571a4c7e547298caa1a4c344876f099a0d6c83340d78ede1792044c665152635e455784eb11c21b94534849301121fcc52340898dca29a42498665152635e455784eb11c21bc437b8aad1cfe295c22e884b0c7e140c558876f154a035c2e78d8d0b16147c1a08089150e1444761919707023ab2372c6651526139427386e48e4b1a742dd917a8b2344242c881f28baf175c1ac46f78e4a1bdc53c47258cca0224549884b1caa2abc27284eb14d2238473f84930de216fc88481f308a2120c04c8e810502447c0e7914c8dcb1b94557470389061be61f88e6307dd1bde3328a930d9b137c36646f1823a0edc25b46e590522382371c3a509651b7e79a86628d8f19641eb89828ccb1a7c33246a78762213a352c23d1fe9199636686c70cca1b7c47086a5155a2ac437286e3154a13a435384e314d22a7453c90690b111b8e36f88e10dc6138c53c83a787ae19641d346e38dc62382372c5150dc713a453446e19d5a174c76146df83b21b6e19183748ccb19940ec84590a7d199622c866514d21b6628a853c8ccb199447046cd8e962aba332c4dd09d229e43328aae8d97114400846c79f961b1c0ec88e08d8f3b347d6864b14f2138c55746c58afe0712352c6a510cd1a9e27484e314d2469c53c46a58b7e0222212c5c308491a862968d130665193e3278b6f0ba22dd2327c5cd0b9e2db22f0cb7316f2172c5bb4307860e052a2eac54f0ba2160a2c8c45121223bec07380108b1b2bd427489108b173ddc2fd45898b9e03a22c3c5190965161618a830d024d15fe29e8d310a8114b6150823e86d70dac3bd452b87ea3e8c2d84529869a0afc3f345038caa2d220eac1d506e91406349916c899322143e087aa889300f41cd90bd011506260b08188886f05cc2ae8d6d003a048a21acfc7236510ce32984318bc21a12203c3b122a10f6600e802702490f361698f22879325841e4810b021e237a1e4c8f90212299a1e3c4350a26101c21743638b9a41b21a5c31b05a90d1e223853309820f1420c84ec85fb194c34440a58e761ac41e280a500dd0bde26a8d2f07d10bce2b180731fa60e7a178c4431e490bb67598fec85d308d46c542e7872e1d8216cc0f91e090a762df8fd8852f03d40dc8192851f037c13ac04b0131096619e8a98846320745af41e18c320782117ced30ae108b622e85fa8457456c72942298efa1c547cb8566843f0d347fe80fb1bd107d68828da31da63e0c81c41f38d3a16fc30541f1a34236520efcf670ae107261cb856483830ef480141af8ce210d20d4c55907b2164a0d3c5bf10cd068e1eb8fc48317084c15b41738052) (ReplayFast.packedGroup 6 0x3c1c8d38677078e0efc26846a58d4a28441ab818b173e1684465912d0612299a465c18b225a2e7c2d086a51422232c26d8a76973f1a941ab818b173e44b45354b9f831644b41ab8a110d4a136c53d48cb94220d5c184818a8d4b232c6d585a114221a940a988f8909f170c42746a58d4a232e6d58a11067616841ab818b0612232c41c82171b050c265cf865b047a3f1422b913f1e8a38c418446a582a628441ab818b0c62196c2a9823d173e3f1487d845700c644fc3524dab86ae062c164856d19f528460c589470a5228446d585a11b5e13a40c58947142236ac2d0912d14cd36be89688de9b57062c1ab8a110a5244b46d4ca6b1b4713a44714a11831614a44a38da30b420cec46584e90ada2842465c8cb0adb085c2b64da38a520d5c6d0c33d1b3b22ec274899e9b37170c76045758b42202a2b6c5c30aea0ee42b64839867620e210fc65d043d364667d8d8d93f60cfc4b24afda3062bf427588fc9b17296404483f5151133ee19d822087ab0874106802c8613154c32d86311f8a16541ea8308968b03e45a2457181ea35922abc5710aea189c67d41df8ae2077c2aa85571a411a0e2e186828adb170c76891690ada188410f4d89816a030c24343098cb643ec89f8063061135ce6b98486890b03d419a4471890a11c4749435786ae062a6c1c07b062a094a1abc30f18c20d5c848456d910232042b64d75876a0f1a194c329132d2b068748096877f03cc0918051077d15be4438280878f0eb42b686270aae2b021dfc5750ade0efc6404093878e024c2174aeb8aae1b823d7c7af22fe2baa576cf8121ea0fc247ccd7515da138c47c4d7589d2136c48443898eda0e2475648f7922e139447b418b831635c61a690929adb1a74228848317660dca6b4c5d506e935860ee8372920324040914d558d3a04ec3014d498bb20f6c2c94aad818a076c556435786ae0d546994d4790be359269dc5950b2e189c2ad855907be2b0269bc3b707e2011425d4d3388de120c06242998532181257cc5050cea18b21b0d09915f10d7e1af836101890c16180830506be3a4a14cd187053134860908d3a877b0ef425a84b307521b821dec519092e1f9437083bd097524068ac84b491af19dc338860291ab235c46a84e314bd235e26d84e911ad16362c684db09c62402593c3f30f8514a6187852894d30cf445d430d957a42ea0c5c30d0b46167c3a78a69067a062a534c30d0b3e168c3a789d8831742e40c5833f1459247619e89d886070afc1a683031ff9230e4618b2709c62472461c4eb09be2432186c30d1a6634dc4e888c31a8e14546e78ec7074a34845344d47960a13a44934d41902603141e98d7c9a43046469048c3862a01ec0ec88c29a6734dc5978d3309c6249a69dc119005934ce186869f062207646994d378b421d3c4e6833d1536062c6974d33869a0dc23d7c4e309b623da1c4c3a50dc10c361c48b4f0b422d341868d008e9f0d34187874e87131ebc4e8838903160cfc51343898f5e343a186c30d07111ebe3d785a1139a0c3c11e84df135243ac698c4eb11691ebe2d087af061a062c1c48d2f867e288a3d7c5a1069a0c3c3a7833d15350e266a58219031618d415f865b047a0c143d7814d191a0e2487747b98f724372690ca9d056d347e1eb915c9a332a6c68ac33d1399343e53489d09a03270467ec33d151d322e18c90e50572355c105821919ce18d416c8c8b023204546774cfb8cee12ca677c2b91aae0c6410c8d6521ca03d40924ceba34a17ea674c323199d339e15c831906391b1624985150d8933461c9884a8d8b1b147b54ccf8d3e3de2666c5171f55330619185909967037c1b94cb186460dba654c77b0f2641b2653c18118fd32962498c8a994719dc1414c9b8376053a649cc93193610342058ca4993733ec2088ca6992732a4680840f19f91f062f4868a8863195421844358f8210d2648c87b20c1035e78680d6991f076c06241378632140200cc019026d2ece00c8bb2955f006455744a38032128a560c0191581127600c849c8e5b0064396487d803221f2370c0190dc11a0e00c86828bab00642ea459180321642117c019045d0b6600c82d8991b00648074c8b8032425a21ac0190869322600c8f14990f006488e401180320042642c019232d320e00c90da990300647694c7f803233aa63ec019229931ee00c903098f300647e34c77803243fa4f5c01913d521ee00c887a83eb00640fa4c75803244ba636c0191d0131a600c90d4989f00648684b798032389254ec0192119223e00c8fa4911700647d9488180323e0a439c0191f25219600c8eba818b006406248138032347a016c01900591f9600c8d148dcf0ae437347e39efe08b22cdc5c51aa5100e30981c885fb1efc16587b284db0fd444c422b80322a7478941d5822a053600c90a881773b3430c86230d260d4c17e868b07f23e740c8818f0a1e1414115826d0b7a100a05cc3a90b0d01a61478123024e03e439040678996196c1ee4063a1ae0532012d0890fa900667e7801880470c6c010c69f03b20dc200cc81300ce018c128859b0fca330405c830f08e6006479787e28033313c034806307da0e4c033824d03fa008400c80230c660ed428a832110e60094091876d1e5e406c0ea8b79111602ec64a8ce710ca22041fa888e98c31a7443b48739d8202e22cdc59b0fcb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c5974b4187aa1e0a597cb1d01122c7c19f896912ba2554742895a965706a41df8783078e16845958b2f1682181c4054b4193da2ce64ab8b3389b625624f6c33f13de136c4f64b2f8d3e11b424083bf067a0cec49f89490c0e31b44a084dd114a07641b946078c0e068c15185ea96570f1c2d0878303520efc6c485eb1072181c58e8b1f067e33ec4ae4b1f93de137c4f94b1d867a0cec4a084df232129ce27284db14e51e0e0d483c70b4627d22f3c1d91dd10f1e1df8d9103530f1c0d4846d0902179c3c18c791d211e0e1df81a9163a168c2d085e70f06346258ec1a90bce1a7c0c586c5077e06a42f38ce90f063684414478388da0f5c6328782905342e454f45e78352179c44688290b462b564d48ad394ea138c46e49a995a60cf44d44ad389c60cf445a48298352179c44683bf105229a653d84e311c520a653484e3067a26b22f3c1a919d2179c2d187ae8bcf0efc2f38a7b0c03136c53545e7877e36f20d4c1a9078f213c3dd884283530efc0d483c71cfe36240c583a7192e1ddc19185e70b42168c6c645e7877e343c2cf8b5509d624b21e3c3c70b42168c2f3860109be35bc5a646019ade2caa2f3c3c70b4616840d483bf0bce20a456984df0c022d32569c6011655179e7de86cb19fa137c5968ad3163a3a1459943c783520efc4618b2f1ade18046dc88c30d9641741e3833d138d0f1e26f8b3915aa2d0458f832320e2340a0d4c3bf0cc206a424f83c70b42168c47b83b316c10f1e1df849f1a1e2bf42cf83b3123a42e21d9c659076506a61df86611b1206a42d085a3093e23dc5b086c7078e17aa0d4c3bf1b12062c24f8afd064601ec1298251042a08242f3849d078e04f42f581a910f936f619e899f09b626b259ac65304552cbe59a859f165d36e654a8d7789be29ea597cb4f09be2cba1d9c3d7210641441d183b3005a04f424e4d6989020f5c7488e1f1ca2133a69dcb0509b62cba699ca951a2f13945354cc1876a213a64bc3e307ca3bac648c16b099d2cd659a84df16a906160c280f3030520a61d785190b8a1c840588edb092e12644148f5498cb188c3138fd68c0311a40588721022e125c43e86230dc208dc7e08f271a7517ae22885ea893f345c2d1836088fb0ed482343bf877e07cc1df81a70c02120c2378cc1093e11f262fc289104116562cb859507be42da556c5631aed18063a483bf0c0207ca371c7e50d1e048c01683a500311a3e25a86e30dc118062378483077e1a3c2df910919ce31b42ed86011ada2ab419a82830c5602640278275096d2ab610a87e5031a21f464683d1074a0e4482e838922a6317a483ca8f09ca2992347c3bf0d1e120c0f9472587de0fc41e883c08d1f0efc347846f03e51a3e1df868f093f127c63c9171223d1a3e1df81a70b7e44240f9859119821a743a4831908fa176c6368d6d066a0164315861f0a1a3192300c01d0412441a0c6c029003631ec445825b031a031224fc68f0b7e21ec301447d9a6644220a2c2c7093e05140c68104877f11f46b48601077e4454392862118fd180623785dd0c09177e2cf890688fb0efc2dd88671ad20efc2dd86010e4a31e4318868f10ba1f7c76a851b031e32421dfcd69077e11fc43386050cee177c2ee847c86c3325c1b04a458c7e291223ecaad03a611f24cac63b132936de09f859f11ed36ce23d85d307d92c3e58784e9126135a66b4869b8d3611fc43386770a7936365a684eb12453556869907e877f0efc0c58d8d1aa936be58784e516ad2b060c89074809b01345604d33a13e17bc05f8d3291ef46e447b4dab80f60c8c6a44d69877e062c6b48d8da15e0c648b981bd1f2235226b4c69d077e35a43928a1f10ee11442f7909f017e42441918d329ad30efc6aac9f50b3e20e26a4c25304a2179c15182a11aa934ce34e8d6095770ae46a58ed706651996028802c877f19941df499789d2265a332d0af063245cc0de8d4b041608643328cef13861f940ee848300f22aea332c69d00f60604128823b1a6619940624ca5817e097c566c3511dc52aee12882b905310efe5668abb138620ac6529191077e13ac45343bf877e33ee26f8958994b2b3455d833f138627cc65284eb118132961df84df13dd2e7e46b8e491ad2182a566c33d1576270c4159191067613ac45283bf09be250255dcabb06ca2aec44fc33d113d2aee55d8acd09ca13a44ae8ec9114d2bb61918f7a959b2aec27284e9067e27cc76488c0957b0cfc4f44abb90560cf427284e923223b2453bc33b114924ee19d893a94230cf426d8940834719640d1409d813a2bb24cac63d0c7e2aea470c5bf11c115be2b7827e920331e484f48399072202a465c0df050115d62ba89010ed90efe1df8a04912317144ca46a5957a2b322dec633194915d60c8883a89af0cfc4c943db817e0d4485f43c78d2632c40c0843118f10efe32c869d030231b42ec8d4907b606a478488d70c0a189c314861b0b7a224426b8f4f1d4a40b21d5c3ab2335062e7af818a86af4324092430984a60bac126418b83160d5c35283c7076a213c0ef83bf061215d446543d5876a0f52465c18b0d4a0ed40ef8357078e213c6c641df8436077a1e3c6a506ae062c46585a1078e0ed4427830910710f1e16483c691970d5c16486a503160ed44278cfa87ab07142ab849709320f521e3c6a503160efe32e8493076a) (ReplayFast.packedGroup 6 0x46409280f505a2084c6b24119926e0754168820b04260c64095811903f60e940a6874b1d5a197c4f5414d82320754105831903f60f441d2812b063205341f683e7048636242ac4a1186da3b8c2cb825e926f07541098a1119dd24464888936906320c449a493f944e44ac49f4a27867e276a511c33f13cd28460ea821904160b6418c811903f628441e7867120564502508c319023207ec1d28dce941f28a449fc33f13a5207649f89e28def0d44813438b87a20e2c32f862c8463207411886f70a3a2d0a43dc66f10f5281618c825293ef18943158dee93db1a745cf45d5997e32f465d437586ea17541b749eb93d618d40fb8f4f159a003a4f5c2b90c9a329400749c19ffa0d344a4cfbb05fd235e05a80c313d521ee09d8375051e0cac13e43b998d2252218ec15f19890c6e0ed887a830334d47114115940a0c6c12882a1215e073c105869d03020b4418e8051022a2a740628d650bb20a5c46b83b8835306a41b84597816a02fc0ee45598ab2165c7fd839093273e1c7b4496184a214b41b741cd81a207324aacb31168e149c5b543a98b9a162a0a6c5190256161c25a83a9023207040a649499a420b5a4a2c5c5200924fe19f8a38924f277c19f8a34923b36d433148fd9e22323464148f985461a1a201c40321e523a6249858685273b3c85a8ec50526413a461ca7314be137c53148b3905e1b82457cd8f07d115962a6856513ee1a8a381c0b70e0520be162825d0ffb0ce452e800e85b712e404e820f05b51eae45984df115d1bf663482d48d9725840a888fc83cb079413286fc8c0f22d419e88dc8bd70cf404441c18c5607020e1c2b9038508ae32a822a8aab036c55243ab895e2d12179c555075503fe01a82f2819b033407f41018ba2040219bc341066d002e0d5800a893f23e459b41e78522079a1ecca0f067e0ca619484e509be264a1dfcded226a1f121dcc4a307fa141216ec09d03890a660ee80e301ce0a6412841fb9a422a7416e41c1857634840e08c6883e3151c098412b863218ac24c8497029902761db83a51a421f9480d4023804604ac04e41df842e094a095c1df043607c2011c09d077e04ac01183b8825702742d085a3077e008c2f584d68047027409583bf0316339c0114185846e06120eac3191a95008e0fd8c8b19de01ec011412b825607541df809d0773135c19f83b90b3e0f620eac1d502560efc2d085a3013a135c3738d2e8257075404e83bf00ca127c032812a87730cfc6738a2c83ab0efc30383b903aa13ac51f4607877202741df84d70b42168c2f5c33f19ce288a1dcc09d077e322c1dc43d999ce289a1dcc8c30b460d2e84d8b22863f15641e883a30942451a13bc6930caa329a10dc21b04ee0d2a15ecb690b3e2dc213bc62905760af4440905e83bf0ed40ef41f1905e36540f883d9057a22020fdc5150d3e0c6431a867919ce352c2e3820b04321f9439041d5a14e249a0e1c31f03aa4392011c31f03b2008c0d4c7fd0386444a095c3d7076604ac7229082825726141d98d890cb20f5c828831f023612746468141201211442f586931ae5046e10c811a813b0efc0d4809d03f609dc7f283d50256181c2d088df09d2299a095cefd077204aa303c1fb077e09dc04e8fe507aa36a213bc1fb013a06a413b83d50c0e1b2c59c412b80f604aa365c02f0c0e0f544f646078aa618c432c83d71bd6414482a888084ef07ec04e81a9077e09dc2d1869f19d21b642b8c8dd09d2299213bc69f19d2238c36c84e914d507ee1df833d03f609dc26bc91d0b42457a13bc1fb06760cf41df818b09ae168413b894889af09dc6c841fb83f602740d485151dc107ee19d833d013a06a41df81fb09ae00bc49f84e9114a261450844d78b460cf44cc8ce909d222d20fdc33d19d236720c2c25d03f504ae0ec83230bce0614095420d8d3e07643d541a394c22bc4274890c813b181c2d0809d0346135c1da820d109e202a106c3b50fd2433c8268677076a087410686e3003203dc2b844d78346027430385a30b422a3c54d84df074e29d20d1c09d0c0e16840d184d7076a213c41c44d78346181c2d185a11a29068e04e81a30fd2433c33b91a71ade2c720d1c60703520cf42d189c11a6226147de409d8c0e168c2d0818b013a068c54d880b04ef1a9c56341a38c0e02742d181a3104a241a0d1c09d0112181c0d1895512ba35bc4b48e8509be256c5ad895883470cfc0d1809d0112181c017827713e635bc58f89ff1d0a2d6c4f841a38c0e02742d18906813b181c2d185a1067a02740d188390d4e27320d1c09d0c0e168c0d488250345027619e86070b4616840c5809d10722b1c4e6409d86760cf430385a30352068c017809d1289068e1df86ca813b00bc04e866109ca13ac26b81a3130a414c46688ad11d209147a944d789be139426b8a0e8d97127c4c288f68c0f181c59586a70d952cae30383bf031636440178ac7842e271e421842510533a9c79c460783520efc3038829152a36e4275898511c5181e1df89c70c0d28fe5a7859f16a9271e1df81a9067a271c27584df117626144d649d1933e13944e3491d93b2167c4e84607923a167c7cc43c79486139451f41a9878e16840d486071ade20e23c1c18b158a167c56346cb877e3642303c7830c0e0efc41281a91b22168441c460783520efc3c18b2b0d960f1c2d08b411072)) (q (ReplayFast.packedGroup 6 0x29fc3bb8a4e8ae327bc19f89588ab70e9c02b8a68886733a402b84fd027e177421988b50ae110ce02b872504c210cc1ad833d0ab618e481e455b867a198c3df87c50f2e1aac352899d1302431c4d1443380ae0224457835b88660d6c1a9855a915f153402b8a4b1052198c69685cd20b61efc3e287970d56455c2fd886f83c64212414c8e709d229ba2eec057002236846d444fd99d2015c09f84fd0bba15d431486630f7e1e5c414833d10de273c4e6898720b226d2437c33d0c52198c3df877d0f7a145443788ad90923da2437c9d7118e334473b482989fa177431486630f7e1e5c09f805719d215d404488291536294c82c8a829053177402b808919d213f42ba86290cc61efc3cb877d0f7a145443789630aca0e4c1598829097518a656488351329177627e8ce900ae177419e88b50c5218ec31f89768c53198c3df86290d4b13a420188aa8c53198c3e286ab0f7e1e5c4ce8981133643144b145dd827e291404485710cc61f1435587bf0f2e258c31490c50bba13a446944fd99d2015c008813f0d4a198c3df87bd0efa343c27e8da9067a22bc4c6486f906a265400880bf00ae02244b18393038a18ac42f8d5e90930b2c2b248298ffa09541b19013155513f668d87970efa21bc27e8849105121be3528515067a25ec4ee82b50ac9212655380891d7238641c9862b038913f641a80bb09f920a655a833d13c917763cb8a4d218a02222ecc283105209fa2e3c69f1091104e2e38ec086372bbc19d88d480230c6c20985d90bb6219c33b855b1dbe076c008455b8d3e22b41b9431b834e1a7c48d841310ce19dc18d85dd0d3e31e463b8eee86370c6c1b94497854621ba0c2c55b030902e624b80b8815302a454048f58a2a23d2490c62b1a8d21fe02b880a836306c443f486f88ae21ba0e3c0d9038d06161628184890b0b1c2424069809601a2080c6410201246e34d8dab00ae1aec275890a9233227c19d833d1285197e32f87db86761f6a32fc65f12a1242e33391908aeb1254288857491f3172411648d78726041c25c44038efa100a45ac13f067a22d42748998919318142e4910a86bb0d7426f84eb1215231e45c84e3135522be4ee9195133d21366f687c50b7e1fce34e884d22151dde2e68a2e8c5329541cb8a6688070e5c20143a3872e15aa0e1c2ef04a5050e0a188b0827f1ddc1a683a3115e1ddc330813f1b06251c098413f915e1ddc330813f0d26360c8b28130827f22bc3bb8023118e04fc18787f315fa179468581c30b9e172c31448c78eee0c4403d81df1bca093a457c777069a1ddc34f8de68d830afc1a686c105ba188443a42dd857e0d3444a8d6b05b922b60e98c8e914f0954543489f93e20cfc4ad481d867a24ea18dc1d306351dde3bb85c30506109401788288f831a4c1a983731aa245c443247ab8cce25723bbc3a300ae2bb4392c6bb09d20d9644f83648dcf02242e485cb0d0e194c40546bb8d420cf453b46a191820cfc453469799e2199e19f833d13e513f63b58a8914f6362c24884fc82830504889465f867a27fa14cc4e5053118a627489328bc70e5c50c43838706121a2dccb7907dd0f6e1ed8fa68b1716ec433455988a21a2a2abcea70e7a05fa284cadf168e0fd45b244a399523da2243c1ef1d350d6e349835b0bc510be45684eb132d10b63d584eb08590ee635d8b0685ab144c284405d80ba0b5410783b8885b138c4d343db87b613ac26f88c687b723242718a1687b3165c1b940bf8d2602fa1aecb2509c6246a05fc0bf01820d743e043d395fe0e5c56e41498292204a1d1c3b50aad0e462b48f3b0a962db21c5c23f0a5a23e21abcb0709ce2d4216cc02d05b203cc268431987e20f4c24342dd92920cd2168c54b0b050af6457842c85772b142d08ac284370e4c8014219817e32da109d1a50bf9068e0d190c08233048408c41c383863b74584420b8c4618841c841d58b3a442a0e1cb190b722c520a6cb0b162d04de49a892f229624a2095c12b1231046e2ce893482331f9416e41158d2e199a02bc13702320c64667811900f60c64373805703aa225202bc11900ca086c3a586e702360c640e18d4b21ca0f6c01482b91aca064c01584a303fa01ec31a814d0716045402b8023103a075419983410426428c1058c8d127e260a109cb4316be136458d420b924e173441687d30efa1e5c5078f3b216a0e4c5b741d59ad6094208ac07b063204546a440578416053408c86e702360c640e18d4b21ca0f6c01482b91aca064c02b802b09461d2c032807b0426352c014802b057218d41c5865f0bc2207464481d507d2428c22c8d890b160d0455d42138416046410d86e70632046c0e18d4b21ca0f6c01482b91aca064c02b8065005601ec31a8d45191a2abc31b881d0e4a11646c48abb068207541d489268417053408c86e700ca0f620a6c1190632070c15c802b00f6322c350825080af0fec1d1814d00ae235a0fdc5e11a1107565118a14829b0e8c0a6412b857a16842d18b6282330c64872811903aa082c04e821319dd027628a809d025612ca0eac1190c6a355c31586250c520aec16e835700ee281208cc31921ca04641a681d50426082c18c8a1082330c6408c90911df606f40ea82d10432082c31a81fb0c46189c3f28356853313a449041fb83ba165c14c80790eed053602b8b791bc610ba08cc1d50432) (ReplayFast.packedGroup 6 0x165c3e043c7885e0b1426483c70c7e0d4c3498f750cc61efc3cb83530d2615342d9825507f109a6217826906ca0cf419d84db1e862502134c4c9058a09a455e863f085e0d4c349854d1a5a198c3df87c50cce1e5c35584311b221b9c2fd85fd0b6611848934269885e0d4c34984c90a9a09dc4a989390c7e34b433187bf04d21e5c2d987490dce2592217c2c5085e028419e88f2885f02841628a9909ca29ba162c2770b6e18141b28277085e181421782c504ed10be21784c901420cf44bf854d0c7e0ad433189630f7e129c3d9442f8d3e13240508277085e149c53783530cc61f141b285c503c23dc4885452784ee028429385b70bba18160f08ecc8bbb0cfc274820d118116de13b80a10a2e197c2e28ec1041a049c20b8bd08a4f25a44ab8fad166513260508277104e171426486330a32354c588808889f3137c73f8a7e8993209c04484f9067a132227cc2770142078419e8ecd13c10c6e19e897e858b145c115820d0635088634f8d290389028602b80a1044209dc16284f90a3217143198ec11bda1f1423c863912c60e4c89a833d152a23a46bb44f984ee37b43e28221014211e416285c5226a13e419e8d3289f337b4050822104ee145c2e28ec10f8a44d423c820d024e1b2c5e842c58c7202844b183931bda08843e282770b8a44d42a687bd08f225944bd82b50d4612242c38ded014208843e282770b8a44d423c89d10c7202844b18393044237b43e282770b8a44d43de8d1b0f7e1e5c28b8ec1058a187c4cf8e1913b2136c85689ac88f3171488585c908ea1812162c5c508f22322050c05701120cf46f6827709f2271429389b909ca267428c8e7f13560284270862b058a1a3c45c452784ee3b6c264c4c9138913e611082770d3e22444ce820d09d222e2264c4e51339088602b84310992209c6f687bf0efa3da42a687c50d561e5c27c822089930cfc26444ad8c7212b2264c43100ae37b43e286ab0f7e1e5c3be84c9129625342a68f6909f3173482d8ceb22ad13266f687bf0efa18e419d808912ca15347b484ad8b9a2a4a218c74904ed100e29089a484ef015c0118277080610c431f801103fa34b419e854d131510c619e896a84ef008c13b44038046100c19e8277802207f426484f90d2612b4044854d1a5a18fc5208a43086209dc27588d0895b291425644f9949612b2264c01103fa12b4217ca411f5a292a201c023085e1324201801103fa13e4293863f192a198c69687c50a9a1aac4f089d7138a1a4c32983531b261a1c47c89dc8a4f00440fe897f12e61a4c64a89770ca60d4c6c9868712f225ec2e487e31ed113e600881fd09f218fc33187bf0452235c47844f983fa25fc41a896f0c7a3cfc4bc4403802207f420184f90a4d100e31f86631a5a1efc2a684031339149e4b6850189ca25ca27cc97f12da3eb426d896e8993008c4a9863f002207f4256cf3f011110be31c801103fa008c6f68d2d0f7e15343be8715011225e42b58f9f08060e4c083899d1dd612e44d584df13890aee3588072853b149c27c4101872e12b2008c1011ade0404008825986461402008c10100ae004415d825905390aee35d84eb0d2d0a76349835306e6165c6a885e920c109660808f5f0b7e1762113c18b0575040609f801100ae040468084eb15da181a080c0230022040402b8aed044e13ac3f988e6844f09644e5410195da04042ee842f00220cf41d3842c82031a942ee829d02020cf44c68989099214c481b41018b6e0c8c14e807b0492089c35285dd085e0cf4080845d0992275c2a685cd1d0a3df459389b6820327644ee82c302021e1c1fa877d13762e7475c45b78d4a13ac2ee85b7067a22aa2dbc29d0d4a13ac2ee833d117622dc2db88b88d4b1774008833d0ff51776008842f0bba2bb402b88168bbb10bc14e85dd09d6015c3528aed11a51a96217829d0d4a177427580570c721f3c191807b0492089c414845d099202242a685cd1d0a3df45938a849053015c55380891c360b0c08087870f16362c3cb910d0fae1db443d8e188f9f238c46f845d0b9e1f3c28f857511b1177602b801114a22a542ee8aed102f0e9c46d45dd80ae022454885b78b9a15346f68e770f7e1f143cb86ab145d0a76008829d0b6e17742c883231f1213ac3f9c33d117d1776008829d0b6e015c485833d06762bb427588a48b6f015c54c84eb15da239a14ec42f00ae00443528a07053a09542c883231bda1efc3cb85dd067a464427588b1117215342db83f511551a9602b801112162bb427586ba8bbb2134044442f95da004421785dd061e062c02b8127027e1a9402b85dd03161fcc6d4830f0e4a20a46f687c5069a04ec89a80888fe735c42ee46a59f4232e22eec6a50022177402b813f0fe6241c2d18afc8fe7015c008813f120e015c2ee872504c236a445780888bbb1774352c011085f0cf4330842e8bbb008c02b8a4b00ae004409f890700ae198c3e287250b7e1fcc044455b8b92442227ecf5b098239ca008c01108670c3c1adc69f069a0dba008c023002106a60ec83230d3e01ec0d440118866223421984fd027e0e9c00889a900ae2b4a008c4fd06b610cc27e8011067a0e9c28a88170cc61efc3de877d115a231a008c01109fa10cc2ad8515166a0e9c02b8a410112258c2a686630f7a346c3e286ab0f7e1e5c2ee84e30aea239c8378ef28bbb))) (q (q (ReplayFast.packedGroup 6 0x58c0ae8cc4887f104422442fb80ae048a0b1c2fb02c632d217dc15302ce31c4022805715c90bc602b81268313062466341c7863a054c15f90b081cb16941fb85a881c710e466e40dd87c2336a063c43f0b2d000e00180e519be02de2988ce0800733840018cdb01ba32740638cc901c602dc3608cdc816f038c638803101ca337c21e8dfb01ca337c05b840908223bfc66c40c780fa01840728cdf018e071c36c8cd4818f0bec0728cdf087a3354145828719ae334c37387530e8a1af40638cdd06fa103417886fe818f039466f80c7016a155401d8ccb1dae09841978747011d1556204841119b20e0452b42fb99ca335403e806101ca337c21e80c7016e02cc604828d0bee15540e387550ea61d446648dd30d7a1de400a807f01c619940da8cd7198e31c43608cc500623a2466e80fb0d0e054c204841102963eec66c82fb22c607bc64346d98bf2338a06ec0dd04a1199663891d91995029e52b8ce48007039466f8ce1087a000c37c8cdd070e029c64e80dd18e2335414686e719ca1d5452b8dd308461b62053cce101ca337c21e86650d861d6c053466599c2000c37c8cdd070e1e7c63880e319aa3324146828719ca334c52b84091ab200ec41b8513199632d48a781eb0cc91e7e0728cdf087a335437387551ba61f9a3a3c197198d1be60728cdf087a029c3aa87531ba61d1466a80e519be0a2c1438cd719a61be464e874719b21f9c3c3c3e118e11d1e41f84f70dff0cbc66346f999a6039466f80dd18e2476466582791ac51b660578cd8814f039466f800b8db23352001c0e519be338421e80a7193a037406f8cd50db231c466480e519be031c0b3805b0eaa1d446e9800b000601ba373c0e50db2337a053c0e519be338421e80c7014e33240718c7119aa00c403886b90eb61b663648ce28d8331c401880e519be10f483d40a780fa039466f8ce1087a029c360800a814f039466f80c70d5e1d44231841119b20f846388031014d1b0602d807918e11a963e68ce08d473d5c01d826104ce332c76c8cd281cb0394128469789823382343c08d04ce0cbc669466797a219e2328c05714c919364008ab28753015c3268aa8831b063406281932205084e41687d70d56203483982130751193619e89da8c533e8400b810a8c0b191c3208ace8bdb0cf44de45dd867a274a2dbc05701110f1e1e38aa0803b007489e45978be61192293cacb002e2b12087c10f13f9149602b842e8a13008c68e4325864a1642280c9ed1da90da62a98369027d13f601188468447008c82d42118446084401644c781ae244223ec0df110d10ce1448ff2835f19bc0d743f78316005a1cac15d02be31ba112c1eb00ae08921adc33d12f90be61ca8f5a83ab172c0ea42f58046198a162c43908161f2a121c0331d6d08d63698739098e111c73d9000845f32bc117815902c6319a117ccaf1112318a10cc2190326193208ac651022907ee22885ec80ef01dc17c41df880e04fa03bc2c5061e08d411e81df048601dc03c82f5080e04fc189830f07aa0ed423e87e50a4a00641178f5f03f603d428341df83be0c3c17ac31306b604c20efc2c5061e077c36042c588660c4c09884fd00f201dc18782f5211608f462782c50a4a0fda17ac2f505f30c3c4e042f5861e13f403c850907ee18cc03b82350fca149c17a82f90a01149e187836d026a3ff2284c30f0a490fde31980770a1208d41fb84b48a4b357405e45098fca12d227ec30f235213f21fbc62307ed13f61a684fc83f7179411881fa8a0310dc31644fd862604c4187836d09fa06e47fe44fd861e04ec1b686331aa2060437c44f9804e006c11244c999b6111c67044a7831634721e4c6cb082e173c1e4448f8a122bd2201c51f08051186465856e888b45741e786e08863095480943ad9b1e1f0a055c5bb222a02ac1d68aea86e308941908d7e858b196c16242ff85fe18241b8410f9426043c4a742958b3a201c2e7912b0f3e1dec3be82951a361ea47ad85fb0bfa1494890442fa03a43e216ec6950cba0b721fbc6270c561ee21b5c36b15610f1e559859d15510ef603d91a8872b371c558431b952e3bb453641f783ee09fa174c05104490b164fc80f321b90b0616082e88533386c044429387ae3bda134c7870fa613f212bc69f1f35088639088830161086e3f2868e8407384470141ff9bf21f9a06bc299160102fe28c83bc802f008c00b40ad875e088200bc057002d028623986d8802f028413b80170c66146405f85c51aa602b406b863f0635035e13b80170a321324056854d0cc634b43df87bd0efa2122056c277017e171400b85190c66354c05680a109f22a6205fc0a101ae197c7a1833b017e18f431f8a00817f035c2648277002e0cec050865f1e8615343318d2d0f7e0cf416587b3017e2504248894281af02b400b80a104ee197c3ef81871e86290433187bf0ed602fc3d585711bea246205fc5b50a32035a056c277002e1464319869f1a7e02b400b84c904ee16d46b780bb0fbe18a405f800f10be086c4b140ad8142197a00bc4c9058a10bc13483c7002e09dc2e2854d015a18fc69681fd06a61a4c21840ad867a25b200bc2610a9a09dc20484610c7e0ad43318d2d12c61efc3de820303fe0e543cb87b30e363b3c246848f05ca005c14986ff0e8e0fdc056844504ae16ca230c33d0a0110c6658828306e6) (ReplayFast.packedGroup 6 0xf0c0788cc50992031a078c0a919b2011c80a8c711d121abc39c86a4818f02a466c803d0a5e011c2628e7d0e7e35343b380f109e2331c00880f5049102a6023820319b602a466f87bb193a031c66e8135036231c209ac0a906bd031e05485d319bd02a6101845907de080c18e84a519b60eac09a8c7101aa031c1cf80a9193904d62528cdb0876116401e852f008e1a5c276866b076a1d8c6718739079615dc09a83ad82ea14fa1d5c4af08b200f4815853e84071e1c10183df19bd080e1018c9d007a011c74486b90eb61554297800a8407011c3dd8cdf07c231c406a8203073f1eec66f800304ea00f429780d501c505ae02383e118e203540b543998d5e1b4c5238ce0818f031c3aa4061807a14bc0238060871b0f9463840e38812108c071846286e333843758b7286bf0f9466f431b9d120324746424b91860c6a01ec03d049631c418ec07b05e10c1e03d8130849701ac128424980ae4082110cc71008e01ca0e3c7bb193906c634b816282d710242118cdd087239e2030d0870d721d6c03087ca818f31c40238e2680c3000c204806081531a5c0238220807b00f466f84a5008e000c671816b015239fc7a88275193a35f406387670d6a3a2463883e102ea3ab46e78cc90cee14dc6ba81b0818f12f402381c6815305ac01e8d7d049202a469e8669018e19c485b424982d6047c08b811d19c609246408683004610ba124c16b007a031c77e41b19d4e13546498add063a2b62063c16b023e338c01e8cdf008e000c1d784af09620e9471483e1193a31c40678e890d721d6c0d88d8f10e23374672840d018d06c663880471d121ad43b3868f094a30243d08ce10a6213cc13b8d0082d7338c01e8cdf008e05ac0d883b504960c1c12480b7122e247c18ec18b04ed09263468d45075a0922183cce3007a337c0238cdb0d2e23ac482845d121a3854011890e849700f40b581b119be129412583ef00ae3242125c0031c52327425e804707c231c4110ce890d6a1d9c0e3c0b709d906c666f804719b23ab41f384d519ba102c05b88ec82d700f428c83af1a6e088208dc11b231a24a208dc59f023501862088275193900f60d88cd9038e33741bd8061094a011c001824b023e09d464e803d081e0e6c39787370e721ae47448c7107c605ac66d864f1989092e0d881c719ba092c7568cd900c2011c124868d060e0c7464e840f11da137c477431d80c2000c13a43079f1e240a125ccd906f6129402384bd1b9e1fb464e803d081e0e6c39787370e721ae47f68e8919b60f8c6384249808e244c67041c780c211340d884a51d5a0ffc1c684d5003e0ddc2598cdb008e30241f6815102ea05620d8c5d307ca31c403083df19b6129466e8ce106fa011c260834702c633241478c9c82d31064277416391523a22030c0610a3210242528047000630241d78cd911d2161c75686230c4e18ac234816307c641946388595006e06c40b48e5119923384866853303321ac435a87310ece0e8400b84f2836331c401b8047198a1b340c1829719c2331c26180f10daa1b74398876903620e820b1c3af19b201842c38409094a011c66d837902c6331436684c519c208d43978763073206c600b84ee82c7011c0b4815199920d1c67041359212177c48740af846a3382030ce7f08d2011c00187211db6188c6708c7f1225011e0b18cc9026a31c418e8165196a1bd40238cdf00060184236835f008e337c0b18cc900c23384239852f19aa04d4638831d02ca32d430484bd0dea03cc0dd80af193a032402d815319ae0c1c8668f8d0516071c50184d5198e06c466e406182c6332409a8c71063a06ec0304135808e337c0a983e502c6332409a853902a212ec022822180ae06b20a8c04719be04d467083e519b20f8c23f866b19c6336c1bc87cd0e761cc402b8153024e32d40a8839f0b46042a09ac04719be054c1f281631992302409a8cb5008a015c0ac81ad824e048c07c84b282b3015c33b86710302354409381bd044242446b9413582c633240ac8d431989033675389450ddd011e02380af82c633240a9825100ae01a465a8159198a3a9c12b8d4280c3000c0a981dc8093053c02b8076808f33540238cd9193a033c03e81631992054c0018c0900ae02bc0248ce3049617e41f08cdb00c210ec09a8cc502b232d41d58123024e009c07a8d5d076a331c1b881ad04c203341568cd3051609ec66b81bd200904d60238cd9015e000c0a98cd519c617e40b18cc900ae06ec09a8cb504920ed4224446595fa20c2224c15303ba162c0a8424982c633240dd804719b202bc001815307c2336c21d8cd519c617e41258049193a033c0ee852f0d921d6438790e70562334c1308224826b0f8430483ab205502be0238cd900ae058c6648c710492015418e816515ce32d2023cc9d008e31c420880af0d621af4436833f0f45011e64e8449008e01146658cb519c6158c208803d0aaa04d439984ab074104d620880cf02c633240a986bf0eaa21b4231819b0a5e04d4663444999c6015c64e8411007a0e4c067845902c633240a9800319aa092c2fc8449198e06e42aa84650ea61af4046826104ce077466988f50d3e08943fa88770d9632d2224c5f90822033c0a9844908ca155621e8ce08893104401e80cf0eaa1d4c39986bd10da02340cd826104ce32d46698127044a12942af83a082c7)) (q (ReplayFast.packedGroup 6 0x5bc6388163193a11cc443803880cf01840098cc9008a002c66e8cdb06fa00f465a80470006350c638803302c632747f680a50f761cfc3988cd90ece2184255840900d613ba030c69719b501760098cc90016337401e8cb5008e00cc06a806100de336435c875b08c610242068773193901260098cc903760122022ccdb198a4444662800b19ba336c7f6803d196a03b402380f90e7d004e670804519be14d406c800b19ba110c01e8cb50026336401f837b0816118c3aa873310a9004e02e8cdb008a004c64e8ce119be14d4001816b1c5101760228013193a338466f853501b2002c66e800306fa019c66c84c1078a372c02e4067801633741be8ce1008a337c29a80d90886102c23187550d2e372c1e2405d8eaa019a022c00b19ba020c0368cd919c2110c0d5804500ba31c401e8cb509560dec02383e3068e336a022cce10152011463883e30982336a022c0a3050a00f465a806d19b200fc6708047011601bc357804519b608d466280a719a9011601e8cb50006113c3e88cc5018a002c66e81bf22320112054c0a3015231c401e8cb500da336401f8ce1008e01bc35a87670a663c6a054c00b19ba01b466c837b19c200f465a804707c62ba466d40a780060a2c1468cd71ca23392045cd4d0d6a02a2036c06d19c206ac01e8cb50a660e3401981991baa393a036c03d196a06740e3406781c638a202ec05b01a2365c0634013807a32d40ce80128073130401e8cb5008e1eec0088cd9095605a43e6400b99c200e464e83f300ba337c00580430a6210f401e8cb5008e000c75384090846336401f84ab00da118c3aa8dcb0dae1ccc3b287cd0fa20e6c1d084f319b633141bb801708a6019c627830480db017466f80db19a9002e63880d5001501760018039193a108422680ae807300e4664805d19c100e61f9806d00723382036c08b07c6022c1f08cd908a600f465a8cdf002610440cd8cc700da331467080cf087a130c078408b99b600f465a804701160f9466c8ce30956029c662816f19c213043e6873b0e7e1b3c3b3889309de331c0c590b0814f336c01e8cb519c21f446a787cc811700f465a819f002501b60dc8d4301f6456c770405d87e600e401e8cb5008e032c0d5819d0a66004c0e583e50dd233646e587cd00b900e663880c90017337401c8c7119be00f465a8047006601bc35c875b0a6210f40054045807a32d40dd81bf0312332201cc03d196a31c40198047008a01bc35787390ba600e2022c44d007a32d40198047000630242048421083a107c64e806f06361abc358819d03361c8c35e8cc9198e2ecc1428e0f19aa335c35181b7069219f4672403999b21f3423d8cda8027094401e8cb5002603b466280ef198e03ac0228cdf19c6011c66a85f9037e01ec7dd814b1ea2062c49a4013807a32d401c8047002631c40368e888027004c1f08cdf0172004c1c0808b081202dc67181110be6029a088ccdf19b610ec067803d196a00e402384670eaa1d4c36886bd1ce9022e66f8cdb0876033c01e8cb50072022c361875b01bb02dc23140b999be033c01e8cb50072011c66e840d01161afc36881130026011c01e8cb50072337c66e840d063631c4067808b0d861d6c21c846309b23aac06e406d81721eda009ccdf19b2011c01e8cb510da1afc36880cf0956399c009843e808b337c067803d196a00e4023804519b212ac436843f0d7e004c0364045808a17c466f803d196a00e40238ce10a6210f460a8786808b17c466f80cf007a32d401c8cdb024a33240888cdf19b610ec2f8804719c214c460a846718e21d4411a80451989044666f80cf0221049606780470a6e1ffc1b887568223337c66d843b097a17c40238ce319c214c423387550eca008c27840f99a9a400467040f180fa00f465a8047000603b40da8dbb21be0a1436a8bb30d7a20dc66440b98d621b3c19d8110808b06ec02240af8132007c20040a9807a058465a406b910e0042030d0871c220b12022c16f009100f601e80a919b20114662806b19be02bc80a8c710aaa0182057c84b0c1214fa035c0af19b602a466c806b07c631c401b822080d71ac439880af19b602a466c803d00060f8c239847f18e209d4671866b006e32740358377070e0f4466e840f15c60e72035c0af19b60f8c0228cc501e63024035862b0c4a1cb4127406b815e336c001803d08e609d464e86b50dd60114662852f008e01ac66481a5198e0114662803d01e606fc8ad8003015e336c57d806b889e182472086f509960d54180404581523364023804501ea331c0358c71006e0e64110406b808a00f405480f9038a0c7202ec3e319b5011609780f1198e04d402e8c71008a015c81f405d999202a466c803d0a5e011c001806b018e060c35a86eb034a327402587ad04ea049409180b90382017209acce101e2331c01e852f008e130c52386dd1a9a1da435a84ed094a04d4638817505e104d60548cd9007a011c00190871d12337c64e853b0f5a09d466691ac81e304d405482971d5a03c40ec803c826b33840da80af19b602a466c803d0a5e011c664853f07c631c406386b50dd60732078c127024a01446a540c7806e0662057c03d0a5e011c06384a501e2331489d80af0ec503c601e80c70152212c2528cd906f2011c3048150818f031c01e80a9078611cc1f483ad05e1031e0018275193a) (ReplayFast.packedGroup 6 0x1dc1a6876d06220c0c3118e49096901de015831100ae22541a680770d2a09546b588270cb60bfc41c869d150e364203bc02b023a0c4444a825d1c92086a015c0770056028403b83d500ee00ac06680ad00222b54107809c819b015c4fa40a180ae19841a588db02d20cec10b83da805700ac02b8089067a231a015c077005602840d28691112218cc28a8e53002e004413d881e805702841308077034a145409c854d002e0b7c06e8023005618e46f685cd1a561efc3de85090efa1e5c2b281b703ce455a015c02b019a29fc19e89b0819b138c31e80cd122a198c696849105f900ae185802a814304e403b81a50a2a17c42af86330d3e0284209413982720696216833d00ae236a09cc54d0cc201dc011851502720c343318d2d0f7e1ef43be85650596067e02b81428273270c03bc05702721ebc03b80168273198402b81df11aa085c19d880481bb06943308131017616340cf81390a1e008c6f687bf0efa06b40d1858b01ba1eba0d6cded0f8a1aac33081310b9a2d620d2c76d107603d402b86e4833f04e41ae88fb01763ab41da81a5033e24cc2718b3c834b2cb42718924833f008c6f687bf0efa3ab41c980232202004209cc19f1db6144c3308131017611cc2c681a50f5e17041d8882502720af442786ee834b18e43308023002e15346f68d2d0f8a07f40d285c5226a11e40d141a5856e1c920cfcedb11f5067628e89be83371e0c2d182268213062402b803d0212053626b917713a503b6076814d161a005c2d08b028313046c4968923030b168c1d4406592e6019419e80b8830702240118f688283073c0a04175850e078c795416f8316198a0b5c1ad097505a61dd813e82c7168c2fd4161862a0b020a8c2090309050e0238ab2826b1ca42814125a3720d5a090c0790e05046610b86a7027d04560c58dec8223449430140ff8a9e3d9205cc0ff152e02e454a869d0f5623845478d71002d03fe05c8a95064a1eaa05cc089022202e41898a968173045454781110f56198401180b90b8a0efc07f41158f5600bc54881110f5610941898255150e2a5a088c7ab02222a3c08a8a97005e10944538a90822b1eac0888a8f0227109410b8d848223005c3a58a9681732a5c0c5808901720d642e4801103fa033c25140b98112153454b8a99017213f207fcf5f153103ee7fe834d061e04ec1b7836d05061a7c06f81b91b06077207cc69d11c103c62e785a1132103be0c5803d01da0ea4086811a81db062c58640b7951602dc53e40eb912e2aca05bc0b714b5038e45e8057067a02a206ecf69017307f400840a98e96239406688dd015202e206cc3970a961674558877d04d10336330801701b2237c044854d019a238c2eb88e709fa07f468640cd802e033446080dd0112153401186391bda0efc4b187bf0f8a17143cb86ab0eee234a066c66104c2033206cc8e5002e036406ecf5f11cd036647281f90f7e1e5c044854d002e17442d980cf84aa2252066c8e5002e032e18782dc817304fc10b86ba816f3d8c04440af8b9a0222054c6a70d41029e19e8a5a814b0d441b940a3804e2b02045c1eb01150256636833281172e8c12f406f90fa01b61418a09012a097401640678b7618c428040618b9a084a015c2db02420464015820f0df901763188d9a808f011c02e8060808f011c53580671a6501ae197827e80c3018453d80470c01018654f806b154e01840fc406789d208344714061953e018454a8067008e29ac0358aa70a961efc3be81c904ae2962035c061152a2a7c0238a6b1b4626147b98d6907262ad431c804e80cf0fdc54f40619a2e011e023801103fa018454f8277192a1d3c5534061808e017600882171b21013e044802312c501267af8016808f14643198d910b8a166c7608ab5004637b43de8d1b0f7e1e5c0448a9500922a9c14c8bab1fba0fcc0234049811225943df833f13f6146431987970efa008c0248a9f002e3e541a68895057e0e4c12a825d1d8a0fcc2a2809500321f9424288fc8093259419f87e913f5011e3e18a88808b18ec48e8582807f274c26b8ded13a900f67f283c68073015c3f08a62802706f48b3400b8c761812001c00319b200e41ef8cdf0016337401e840d193a013c20480130e7a332201ec047007e31c401e8cb5006600e40018cd907be337c06a806f0d721d6c0058cdd08720372001c03d196a00fc6388033008e0aec01e8cb50956011c01f8c71001633741bd803319c603fc66580030e620e6c204840f110e327201fc03907c2011466f800b19ba00f465a804719b200fc1bd840b09560e6c39a876719c6008c05b84f2808b0f8c01cc061008a336c0098cc90016337401e8cb5008e00e466f80491a8631c401980d51d51012601c8cdf00c2004c66480450376336c0058cdd00063024297804902de017464e80cf081a34e202ecea7019a10ac53840498072337c0058cdd19b6110402e8c70807301840228cdb002633240058cdd007a32d402380670a5e14e46708039009205bc6388163193a3fb43dd873f19b21d9c78d4049802633240dd800b19ba00f465a8047029e052c8588ec71d4203f466382d709ee050a01cc045007201240098cc900ce011401c8f5f007a1c0408a8539196a40cc7638f8d0cba105c085834106aa11c42538599079100e60098cc900ce3384030804519b6002c66e80470006)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c0b4816f0302154c235416f82d23d7c0cd8147031637b4275816f1a3e233c01f892a82df251c0b4cf5f0336051c2498633031605bc31d86371bda28c45ab803f09d62d8c49881691e0e07bc222419b833606740c5816f0c7637b47af82931b5d0676674819b831637b40b7863b1ebe1d3c587418196a600fc510417f99da0904685417380ae4202024c04905290056024801482c3012438241598092382a0aac049224105160248fc28283012472d413f80921de209ec049055904de0248d98826b45c4395411f823a047c091cecd0caa00aa08fc11d023e1fc42f6411f8fe2015c5458057113e015c7af8119002e2a0a08ec11d067a26fa08ec0571519045e08b826b04e2305a08bcbf504ce2fda08ac1d7178504460dd8c7c820b0f341698e6881cb17c42bb80e481fb06242328db7024a16741d440f78216062c31440e981d233dc2fc8d0681d317cc2fa8cf4817b41dc50540a78f5e2cc2045cfef0111021e4f189df0b9a279a041c39710d24112040cb27216901f66b58c9e80f3296c4b3808713f90126024807905ea012431d81a10c7218fc03e8d6f10c501f6024863b0e9e068203cc7bf00f201f402b879701023b3c0aa4081908a0cf4401407d80ae01240538119009216ec34e8059010201f4045813e80fb1a7431885bb0cf2012402c80810046020c03e8cad0b7610a421587dd08ed020602480230106020467940a7901e214203cc7bf00f210542db40798f2e020c0408f0320263be40d085c922de015c42d833d103101263a58057102a0cf442b403f807e012400b81150f7e1df419d801103fa015c0c1404980ae012419f8017022a1efc3be833b031618e402781830112158425685b512c9012619f826100ae0cec3d584e512ad00fe02b80490fb500b631a80e703022ecc37b401d979a2f042fb8bd280270d3c1ec400b874e00fc7638057005a004c1db812301ea03dc0a38d79003a005c1d48f4300160e941da83930c6620ec3fe911b111609542f0834100f2005c1d4877b1d7200f419e917680f3346c3c9868120da2dda01fc013076e0e942888079007e047203cc677028e39fc2ec403f8c66124c0a38e7f005a004c1da83a51af2007400b8f430cee19c428a851109620edc05e862503fa0ea40058393097a09842ff83910ef6346c0a2807903ba15bc1b98111068217842f28681025600fa03cc3910ef61e4c1d48d5500f21784074825520da2ddc0538b7481d3118463d8339068242c41178136817b0e0c07e88c4814f216417c403f8a963ae467c8d110ef61e14168858105123fb43a0870f054e0aa406d80e8803b007424981350d2616fc8bd8434803b39fc00e85bf1aaa07cc78491230add007600983b500ae35e40168e7f003a029c3b6803e814f004c6bc83b5003a39fc02b83b7005a048c07a883b007f123c30384eb1a010076009814709263dac28a869f0afd004e02b8eeb014e01440168d5b024603d400981f308de120c05640139e8600743a5884f014e07f47758107028e0e9c00982cf1f3e0cf430a861112ea25f40cd8d2c80270074775802d014e014409180f3109e05cc3a581fd020e051c1d3884b1d5a373c73f8633015200f401f80bd002601a40ac82f71926045a01fc247020a0fc407380a0803b212c3a58eeb005a029c028812301e6213c0fe8147074e39fc00e8247020a0fc4073803f067a02a401e80a0807f1c643e387170f0200fc00b83a91066278a00ec84b1dd600b400e8dcf0ce2051c1d3801312c1045e0358117067a3e7c4b54117815213ac05c410586320fb2053cdcf0cee39fc77582831d4e1fb41f8406b814e263a016c02d1b9e39fc7758ead00d6045c3388493070a1bc457686db10fa2b9c1e7820b09a501ae82e84d500f60fa2016ce7f00d600b41d284930de2222c63d8c85205a0974459821b0aae328a035c07b074a21f41919198805b0e940358105005a047c1d284930de21b8412e827f0cde133c57386da805b124c3788ec70cee09fc197832b04ba43b4016411d823a00b2082c06b074a133c09e887c80d701ac1f083a50412124c3788e7f04361b84016813d118a05fc082847d065e3dba035c141074a124c378888f02c2086c370802d0cee04f4035810482c339fc24986f1074a223c23d802704ba1d8419c414187c205020a3c2bf198206740b081a50cba124c31981ef07063db40a38c88834b3bac0288875035a124c0d88f6c833b06740b0c1a502c211120d6c057086d069666082bf0cba124c3198ec7034a3bac43a8677076e087c2de81ac833b330415f865d092618cc0ce887503723b1c0d28677035906e615f819d198221d415b8436833b124c7b68147056e0afc3198f110f420674372902d1ff906760ce8eea8363051c17d41ad8aba121c0fb41a5874a3baa0cec3b70059055e1f0913681430e5405040139c92004c05e4139978619e208ec1ed03d6055c6b340dd897a26cc290819c815b31b419a40a198d6059c661409d8392184c080402b80ca33a4015407780ae011a032c0570cc20194125833d0651019603b8017013a137c03280571a01019602b809d09be02e4015807700ca0ad431e802302d207f433187bf0e2a0b3c083876d076a028204ec057013a05a410b85710676257a050cfb7096e18ac24c8211043224840f58a5c813b01dc00b805714ea0cf47de40778056) (ReplayFast.packedGroup 6 0x45c5d38ba104c62e92070c62f0c6219cc14d8233047209fc01188ff02d230bc6038263183d028603a824c80a7186c30c861f0cda18bc30e8053089e1134228846d15f21334342802b0462316a029cb9900ea014c0508c2d180a0fb462680d3006a01c435787392272174c62940a180a62e64078807507be30b4602804101a601c435786b10da636b435e8c551826028460e8e1d0de603ac62e85ad18a502861508c05185a028407380e117e62ed41978e47032e2f82050ce9310e60cbc62d8bdf0142291c5f040eb985a36cc8d5840900762ed2029c07500a60f7c0208b99185a034c03886af0df615dc0788c05185a0c241268d1302ea3072029cb9900ea19d43368673185a30141f68c4d01a600d407584bd03ae0bb43338c5300a60482075c0750aee03c41f68c05185a19cc184824d1a2614b4150827f183a009c71f85b91bbe098c3938409037a028407540659722186c30c861f0c5e1874226846908da2e4c5cb84cd15f201942608b2081e301d46028b9901e2313401a8c2d1882034c1458c5b036e0632034c17700d101ce31a8071033201cc0648be702a605940348bc081e3047c03a8b99188e0f5c0ce8aed01e106766028035185a034c03886b50ece1ac435e86750cda19cc2978473033a069433384ab02ca004427941a5a31e182462d84c317bd067633a866d0ce6075c333819d051e0dca0cecc05185a18c4319867305062ed4138803b0bc628320c6c44702b1047e33686190d12179403a8b99185a30146208c5b18ba034c01a828b036e112c0ac40ed83fe00ea064c0d301922e9a020c11f171e01045c140758cda03b403a82410c32186c1ef85990c5e06341d4819b0bca11442f482a50d11066e60691b0831b03b403a82410c32186c02a83df0b32048409180230bca31346298b99185a304c62e91810882034c4114075833a01d20a7cbc90afa2efa03ac19b01da18c431786330c6a0fb403a810501ee2df2082c6330c6a049a03ac1a10c6218cc0af814f04820f3408280f304c22f6c5ec828900e9053e0d0816702ca057c33a86310c3219b431786330c3a2f1c5dc8bbb006e09041b381bb177e053c0d281a31f76326c283818d0d122f3c2ce8954834b06ec0a7861f0c5e0f5c1d4857b17a60444199414f8316361c1eb814e834318c431786330312038c1eb83f70f5d01d60d0870d1ba601d4758815f17b9068606982a6833703b433a86310cda18cc33983ed188e2e64616803701a6066c333824118260a2475786b70e1e0c8c6d881048337066c0cec32301d9066e0eb84bd17320594317802b01c5064e16f8628831b2f0416f82ef02de2efa090c6310c660e0420d83c081db03b45c58c3104a230e41ef8c33024215dc2bc8c3b030311440b9c2a30bd1048661883df1866308406986750c6219b431986730c6a04848d78381186a090c89c81390e863ed435c815300e9048661080d31862106c0908f5d186905be1448da71d5d05a630c866d0c5e0e2c2f040ed828219d4318866d0c5e18cc339863518422e2c61d828d006e094461c81e90bea208413082e9027212ac0768b05162e46a400b41418cda0dd2090cc31084e2ea208fc037006a2fea086c361077103c63178633026103ae5cc8f57176902f62f28c3a817717942f08c3a807f18c431988f7007e20f2045c33b11fd020e093866680f30ae477183390682061c6c040618c820182035c5cd0f321f548554029805e109421883a880373b34035801b0cae194c32a864b02460ea40458079005206a405e8b3f0b3a2cc2014c06b003602ec014864b0cae048c0458655114618dc07580e3017a043459d8b3101060b9c0f08ad681d7006c32b8655035102f609180ea81072afc59d8b3120f2286a03cc69b003500a632581230116006c05d806b00ae18945508a8b011202f40a18749034e015c52d83f500f200a404140bd8c96048c02b808900d6022c550865514fa194c1d4801b01762a2c2ce85cb017a0834075c4dd01c502f67d4826d14b5022e00d858b00d6192c32b865501162cfc26e81a901c5022e0458f4d0035022e32580570116192c00d80bb01d6195445186530752015c32b8637017a04844fe40bd8b96153c05d867b06b60ad43d8879520263e1412a8b21084a02f408f40eb803602ec32586551146194c1d4858b00ae189419d8a8b01d602242a78f4d14b600a4295406b8c96048c0b9806b023203c2090c62122d503c632580570fee29b2035c01b0176015c32586570ca6195431b81230752228c5368af315722c1c2a582b50f66185c3d8871d0ee21e540358b1314da0ad457b8ce903c2038c56880f11af60cdc691406b8c96048c0b9400f801e1caa014c1871abd006e325865504b204c2007c353001e1a4c658400f9d9a04843f8812301760d4c0ed91710d26015c31186251abe003c0c9801b005202642028169021605040c688430ab20f042ea806a82d302ec007901a82433d0c8b883530d261a2c1fc829f1ade07746a881210bd1050602b8123085d04d6349835318ea1cac09a8c7c81bb03744d98403136103c658983a90a9e2b445898f6115ed01162e7859d0a960b7c0a38045206e03c464a84a70f8a10cc3c586ab1bae39cc442843b01b60502081cffd1d821a7c081915b03a61c1a0a3c02b033605a441a818b1bda015c0a3865e82d3066c0a3818b1bda)) (q (ReplayFast.packedGroup 6 0x10347228c8717250006339804100622e5401a80db007a2dec02a805300122e1414482ab0e161af4388875b00ca0a040ca808d1b8610e40008b9b172615dc81140658c5e18d40a186310c661a64204833d011d014e318826104ce08945c34041973201040188b951e2e2e4c21c803d006a00245c2828901b618c431985f9032a0aac204870d235e372c1bf8b910afa44e2020c03d00aa00d43188261044a09945c3403d8012093201ac0350c6618d401e8126806b00d401ec323184100d65e086310c5e18cc31a80f71859003626d81d680130024018800d185200d4029803d04c601cc60d403d80620024318862f001a315c01a82410c6619cc31a804104fe344c18a80ef0077049c5e64035806230dc006c00d001200d401d8065007a01ce1878d12807b09840738075007a0c8c318862f0c6618d40c48109177a3784025812917c603cc0ad8bd6807b008c31a86310c5e00f4319820116ce17e4045831501de01ca045c0230c5e18c431a803d04022d9c2fc85f3185e0a8c11f8027064618c431786330c6a04248318bc080eb30b460282631839019601d80350062003464c80090ce60c3c689827f008230b46028065183901ce319858517810106318862f004623fa01dc0350062003464c80090076344c0208c2117f23064032ce5f050e1adc387886a808300d4004800d0062326401d8d1317f230841318c18807730845fc803b04de397c35b870f18420ac40918c210bee02f201ac009006a090461c802300773d7c31780ba806b09040f480090cda2582006c00d04822e2a006c0091732008c3178631171200c45ca85f916ce228431a803d01b619cc1298b8301d64294100828304fe3c5c6898b9306120bbc21c8b8d16fe0a2c0d9813c801300245cc8031001a00ec00485770ce6315c01a8c5d0b1e31341f58c3904820102006c03b001200c4032800d0b1e315c62e8035806a30141208c38806b00d42fb828d04de2082006c03100ca326411b803b001215dc318863518ae31341c783eb087617241c983211d6a301401a8eaf0d5e1ac439c86ed2272314c78b8d6b183a003470e8899040d01960048b9880830a0c6028f17006a3abc6298e351b8900ee6168009807600241208c20807700ec0048b89006230a42bb8bf723b21adc11e877500e500ee0048b89006230a406a85770ce617cc617858f184a0fac21d803b04823ad45fb91d9006a1ac475b86bd0dda309c78b8ba7050635ac073820480773084004c5770062010400485f50bf231642c7803118960fac64c8053006a397c75b86b118a21af422a8f17176200ec2048efe801301042bb8031047a01941468075048201cc64c85770f1a1e4439c86b900e2397c0048053180e1e942c78bfc80eb01941468577008200c411e8c3700ea30ec3c687910b1e1ce435c8c3323aa00243d240658aee0104018823d00c901d62bb807280cb326403280738b52005c2d240658f1e3832029cc01048230da020c031172a17e401886750cda18bc31990530a7a29e2018c6310c5e18cc03a805300620fb40208b8901d60934032912907ae2e6c2fa8d3b16cd019603a8053006201045c480eb049a18c4317802316ce17d40c08b9a8083014c01883ed00ea0104318862f0c6601945fb8c230ac601cc35b877504a60934045802316ce026c050832301f902863178023075218c4254812b092e173c617409b97ee158c22786310c5e18cc3398d8f07ba0434613801f08e612047ea8ba70142026a045c3ed0cea18c4336862f0c6615dc1eb823b0b4e043440981d10f5d019603a824d00ea00c402080d300a601c435b877500ca15dc894808b0bea301c62485630046169a045c5770b52169411e801680cb01d4018804101a6014c03886b70e1e373402980230c5e18c401883ed00ea18cc30e806501160a6c6898d8301fa05240d1408b8c5e18c45b386730c6a09fc85286f3180d019602980750c5e18c431a803d00620fb433980c900ca301c15181fb0142048c13f808a819316740c240a18fde18bc31886330536344c0c58d8301fa06842a184dd1661019602980750c5e18c412980310082034c03886af0df60fb4227861f0c6605d4032829b1a260bac6c182ef01fa068419a848102be059c5d98bd480cb060460f403180620f7c8ba403181e238fc076806500ea014c1ef80a101c2032408b810f17fa2e84018811a821f032433982830c6218cc7228e3f01c218bc31a803502362eb413891790022043c5e4411b8c6218bc3da82ed0aee1fbc11f84dd1b06046a08bc07500a602840708c2517ee00d41768eb7098a15dc5ed81c3047d03c6076806500ea014c1ef80a101c218c43178633081211cc2348427019203c46128bf7006a0bb475b84bd14f2167408640f1819203c45fe8ba100620bb42608c0281e300d475786b10d7a00ec5d687b50aee15e42f48bb681db019403a80f10812106c2138bff184e03b45d740f187be45d431886331c8a01d431a91790022174c33982830c5e18cc31a8bff184e2ebc5e58271021d019603a806517263c5c20d80f081c3186c30c82a30b260382032c3df22ea019403a80f197062e245bd82710ce60a0c31886331c8a18bc31a91790022043c5be406587be2e441be806500ea2e0c5c480a100a610242138b7b00761afc6e58f0f22722e6c2bb817281d72e0c2b18b8e81cf) (ReplayFast.packedGroup 6 0x346c3df8797057e386401789b7067a2a12001c0571545000630e86730c6618bc33686190cea0004001807b000e0f8c1c780050002001c00183e3071e19cc336860300f618bc31981a3093e066c1228c3b184217d461c40078c3218cc0008007202a18742688633000201ec3178008800f000403d862f0c66001c25e8009969604c2003c001000e000c33a866d0ce6075c08a8bd3178e00741238245177a2efc5568666800f000400183e1071e19d430c866d0c5e18cc339861d00f6001c002c4bd09a6075c80a8bd31792199c6c38004800f000403d800307c20e3c339866d0c060f9431786330346127c0cd824501d230e2002c5790751000e0008003048e0014000862f0c66075c25e800707c62d2c1834007800a005400380030002186c30c919f00120014000807b03ae12f4318862f00620422004c005000e000c00086310c361864336862f0ce6182c004859900f60422004c2450001001e002800900020f8c1f0800d0cda19cc305862f0c6612ac0038b1717ee17e4600400d8cda19cc30580090c5e18cc31a8c23188617e432640078c6218bc31984ab0ac62c1a002c6330c6a001c0938673001a0a0c00380090006000433a86310c3619b431786330cce00144668805048a219c81788fe801b18bc004800701c6000c00086750c62186c3198673048a00340198035004e2ef42b18b07024a137443380a7045640bc2f240278002010c00186750c3219b431786330c6a3ed40348e07004e0b642a08130806b000400186750cda18cc33986350cce01a480a8bf302ba2f7a006c001000619d430c866d0c5e18cc339863507ca003433380691c0e40540ab81f08067000400186330c6a2f1c034901517d605745ee400d8002000c12280090cea18c430d86190cda18bc31986730c6a0f941f0860b0b3203f41d4854700d2053a002cbbd178209c400240098002000c004817b001a00cc31981230cea19b429e80d6806718cc09180010c3218741f184cd0b1900360018001001205ec2e4800d1bda1f14355803300060004004824702f6186431786330ce61874098803f23121334141827f08ae0a7c4324033800218c430c862f0c6618745a5845908fe0f8c26681a302c61eba006c0010cea18c430c86330c3a0fdc47b87af1b4a3b82004d09d0002186430e800907c61334006401598b6313426081d6801b00043178633060d00260018015213a0024006863309562fbc01c400d802a000403d86750c6219b4319867311ee0fdc33340098c662fbc01c8009001a2f1a00ac0010c6618d40bc8126801318cc00086190c5e18741f084cd060d000e001800100f630e400086310c3218bc31986350c3a04c425e81151c0e03cc2698f6d07c6461c07e400780f60002001c1411695000600080030c3a186400384cd00620c8c01940078066000c00080070c3a186426883230061001e00086730cda000c30183df090600542f88e51000e30ac6228c3f01a60a2c3598eb0800f00042f88003002a00cc241847f0ce619b430180070c321a240048fcd17d1002600085f10006005401984830ce619b4301800700760004339866d0006180c019861f001200d45f94009802a0004339866d0006180c23a847f0066187c004803517cd002601b81b7025e17c4069828b1d62056435b84430eea039401e817100122fb40eb84bd1b1d00f6318862f0c66131c6db852307a616aa01dc3df0c3e2fac01ac1111f5d001e1ef80d1000e308c0b38e511c0630f489886b6800f14cc0b380c70d6a1bac00340338006000433686730282180a00ac0030c3218745cb801516fe134426181d716fa000401886310c5e18cc23f810d171605dc5c0853316520c5400b4015800600545c480010c5e18cc3398635006212f40eb8b7d01e6418c7918b7b05062e0c138847f119900c6317863308fe04c200acb8b172e000c33a866d0c6605c40b68b810a822df429981d7007213042558b9107be2e3a004c00902ee05b45ea4009977605c45dc400783560732001d187000300041918006800300c43198635000600ec0008031000618c4317810918ad000601880090006303c00080350aee04145e686310c5e18cc31a8033032605ba001c035000617e400380310002326400486750cda18cc33986351826005435780710066020a00ac28900b6316c21e801500fe04fc6208be1036a402c5ef400780120942001c0031692000c3178635028600c40008c99006a0024318866d0c6600f4144830f06460dcc157852706821c3415a8dd31bae397c038800700662fc47cf86470e261c6c1718e05024e2eea01ecc99181e2f94191803d00e21ae43ad87c91821000e0188001193200d400486310c5e000c187832306ce149c020826100a6302c14582af0e1a374c038803d806600f2029c6310c6a0a24157870d1ba6397c0388033020a2ef45e284f905c239345dc40419932016c158870d0e12374c0388033007a0a240828bcd178a00545e7403d8c6618d40938bbe800700c40008c99006a00240018289007a054c736403d8c5e18d40a186750cda19cc082813900660cec62f400197160c8c01e8001171e00c42558b950c662e5c5a58531007100f60828b7c800300c45ca8035000217e45cc4001806a00f402a804116f6014c0048b85051200c45ca80db0c6218cc155870b0d7a019410480010812))) (q (q (ReplayFast.packedGroup 6 0x92c674807e811700bc35382170ada271a044c54f0c8203fc1fa848d0f323afc7c58d24810f0054019c089010e00c4246851f0002153404580330c8a415c6cf87d304aa1dac3d98f59056624f2045c0870062173415f84e7069a3ff403f904b030e3cc402d4089802a02242b680328113147c82b87d30f2e00a2043ce85006e013a040c02d02850126024807a80fb455c44d882c80e71e4c0404063892a16740e283931d721dec3c987c307e63e1400a4059832201ba025c05700ed00b600a869d10ba442401681f30b7e11bc2418901223e118412d81351c7900b634e85bf22f644242ed81f308de03142e4885d034e164441580f90002153443c825518da02942d98d6d039e3f34016879d015a01fc02c87710c5627dc2868073000a012c03e833d09c20082025c0631ec6012a037c5c500dd00e6017807a8003000401c403b800200ea014c0010051020e000808680ff0004071407d800202da03dc001075101de000842e80eb00047d44073800208c2038c0010215019e000885280cb0004408406380022ca202dc00114f9013e0008a5a8097000456e40478002263a022c001139100f600089e2806b00044a7403380022922018c00114d900ae0008ab6804700044f34021800226ba00ec00112f9005e00089a0802b00044ef80570bd5004e0008ab7015e050a001c4950009000600a80030002046401b81df076a008c04f8013064601ec77e8cff195636cc6398fd51a09004e00a81190196004c00a80570232048c32f8827007a00c2009c0150246000c2c5869d18c2287c2dd846f0156433c00985ee802b0054001800b0055005600080cc8007005408c8017000600042b940178002015c00b84e90c0d005e00b800302460cf467484e52321005e0018001067a266408c80158066000c19d801d0c7e000c15a801700461ab417284e50042048c02b8661142a233450e8323002a019c6c8401d806a051c3de8d1b0f7e1e5c0918057057e1d3c00e4035903a000a010c035002e000c010858b007b0cec19e802300ae20746c888270fd6005201ac12300ae197a019c05706c900861878020802f000c000889c800f01ec2f3400380ae000400389f50006001c13080170066156c28440338006001c02b80010ca2098400b869d068232c427480a8802f008c6f687bd1a361f143558057011200044208639008e088c00b882d00c640ea003c11900ae02240018123006216ec2c58007009607d4051851a8063008c6f687bd1a361f1435587bf0f2e00c402b86391b2217341118017105a40ec06d81b7087a00cc4058369043a00d413282730b6615440a2817f21fa025c03e8ca0806b008c02b89e910360052019c0231bda1f14355903b0446036c3c582c303ca2a1a018c0570e9e35c444a808910fe229c6c840038246015c32f81230002046400140178b9a016a008c22d208641aa000c0570246005c0c581470f7e1df401a801103fa15ac1c98f69000200cc24a8005092618ac24481830452041c19e84b9006213ec4f04033806a00440fe80570002008c00b81470f7e1df42b58183072608a408384b68003005c02281470f7e1d743be818b000202741cb81c90746041c30682cd0e02013a000c03500660044000827b1129000601a818b028e1efc3be8045006607f47b48567100e152457082bf112a196c01e82790002139456d4063851606dc0aa4045831600d40a387bf0efa00440fe8f6900ae3bc40c140358e9200cc0318017028e1efc3be818b06220ef407d81fd1ed2048c01a8017067a27744f0804513ad018e01b8749024600d41648017031600cc2e280630d96105c1df8df080c7005c0a387bf031600d411481fd01f600ca01ac0570066005c0a387bf0efa060c0fe80fa8067005c6b880170e9e00cc00b81470f7e00d4031812314761e5c35480cf20d900d60318a33006701940918063002e051c3df877d0316157c2bb8807006a00ca034c505000900861a6802105b9019600b80570e9e20e2031c01702460cec031806500ae02242e685cb0e9e2aaa032c33b00ed018e19d8661033e015c00b81470f8a1aac806816301b61efc19d87970efa02248aa81828073015c01c405b8046202202ac5c50087145c02140018002040a029c00120a901460008062809b000469f404b80023b52021c0011d8101060008f10807f000433c403d800218b201bc74b006d00ee4be8649135d00de73f802b006e1714292403780ae146401b83af007602c40b5805100960a0c217403b9db602c405f882f085d00e62ee8aa0806f39fc0154035828e1f143558a8716ba21bc36f4033945628cc5128045146d00c606e833d1479009e2898004803b197c4138e19107100566f687bd1a361f143558639105a088c81d9057068a0d0c0aa400d8002349a004c34d1bcd001e2dd840708ea20941d882f3009a06bc049400580ae001419e8919000e2a0c08981191515001e002833d000e1d2c54540078abe001c00b4005800a1d2c4de4005937224640028017136a03e44dd8123023a25c431f87f904c2088c2e680231012142433181b706861f1435581552075001618989b9137a001c09180050239001e0a387bd1a361efc3cb82bf000e048c08e89b91c321d3c4db40079232051c3df87970cc20cf45418123112a0474044825520da0d8c2e491090285001648c81470f7a) (ReplayFast.packedGroup 5 0x18ac2e28027007a013c02d833104fd00f6013804d0b8a0b1c036403b8662016a017c02d00ae004c0318013007a0054028805d0002153419e80450e9e00bc00e803b00420ad40358aed0a421c7c03f8d9f113635ea017c00b00561d3c00e8645005e1f5c4168341066a010c32c8aed07ae0c5a017c74d0f2a0d8c12a8df704fa011c017808480bb170c7f14051802a098403d80310002170c32085cd1da23f24440827f0086095419a817d202500c603d854f0c8200c42e6806b01921dfc3c4806105863da45ae85fd1ce6017c144886b01b610ec38681371bae0d1480b403d80ce004a018c7a90f4e1e5c68d807c805f005c1cb8046800f0c8c003400399d2000a005c0571af2002c03b400d8c560012004cce9000f1d2c02b807700071d2c34f80510006003402340038e960144204800f004600b400a80830006000402e802f0a2a00c403d8089002d000e028874b005a102402b800f0106005434f8009003a004c003854d000641dc1fa80210b621b143cc80170ebe0e5c87840038e9600542a68051005a102402b800f0106008c34f8009003a00f40098007006201bc3cc87950ebe1f5c0018069000a11ec858908920ae12fc2678020800712240018101002d01be2a68363216a09541f9889500d20074244862b056a19143cd806a80a3015c3a5833d002500d619d833d0069001e02b8051020e1d2c003807080a3171c03781072036189c311874b09723dac28a869f0b8e074c0ec805100fe04cc1f2853c80df041c0e9836709720edc1d2901b10be222a033c33d0045018e19e803c800b141c002405b8a16001202cc50d000901560c7800480a70ff4002404f87f60012021c191000900fe25080048067144400240318a1e0012015c49b000900a608980288027004c00d8010802700dc00780118102010c027803f000a00ac2f8801100620054009808900661f6403d80b900b619641eb86c72066133c0298599064e43f487d823b1a82052a021c03f000a00ac2e280150066010c05c403f802a01cc031804f0a26171401f805505aa064428985c5007e0c7c037405580aa02e403385130116000401583f3216a1e543eb864300b604b41fd805880e7018c02780670a26171401f802b0116000403d80c9002a07543eb80551eb602e429084ff00b6126c28283f307f6264c0fe806c80cf17c4009406389ea1024046802b00f6173c04580010192013c0338011006201d400a80d90b120be41b58ff108ba116c22f81b705220582008c04f005617c40458001002a004c2a6800b00b60a74002808d00e601ec06480630f4e004405c408d811a05441c48574811b00c45ad805b09ba)) (q (ReplayFast.packedGroup 4 0x8c00a801d000a008432187d30faa1df43cb800b00020d8c85a83f3000e3a1400f8047006e005a003c54d0046001c0fe85690726015c104821500264224244848b002e00cc00c86e301ea016a005c6430fa61e5c0144005808a00b40418015000a0954212800a803f0954307851f091a01e42d78024801700540168083000a09540058017003a008c000854d003e147c2468079004b415c0128086803f0004011806504c2001c0fe804900561dba002c00b002e008c00e8645005a007c3cc87950efe1f5c33f851f000e00ac0fe82170002128c80f814d008e082410a83b3004e12748588004803f0d8c80980390001003601680830046005400f800d0041007e44a82551ffa061c15f8f310c86001c02187d304221e5c01f8041202601ea006c00b0a52005c273807e800f001c05980c100aa02b4315800d004e013400f840100b1003600380550166030400680ac800f00bc05a825b1bee09f404c801f069e09fc09d80c3012a001c01e402f800600bc01d803d911e18ac028866f0cee013c002832d00790146315827f05060cac1988091000a19c401eccb11ac100ee00f802f0c56013401e804f018a0264029803b04f9013e315804f141209f406f8373065a0012027c62b06620012026c6770ce2009c651827f01320cac659403d805e) (ReplayFast.packedGroup 2 0x1d2c02b800b0012000c02b807700220cf400080048007000c01b800e8007012c00180570025000e01a833d0036001c00080030069001e02b8007001700b403b400780ae00160318142800300541308023008a0014003800d0001001e15f874f00610016022802d0106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28340 : (runProg 6 (evenMask 217) (s28340,get4 s28340 0) p28340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h84 h88 h93 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4098 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,Z5213,Z882,Z882⟩,⟨(R (R Z1920 u69 69) u117 117),Z6382,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4626,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5390,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2074 100),(R Z6890 u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4867,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z5773,Z1389,Z1389⟩,⟨Z2330,(R Z7754 u28 28),Z2330,Z2330⟩,Z3522⟩,⟨⟨(R Z596 u108 108),(R Z5002 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634,Z3780⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5297,Z908,Z908⟩,⟨Z1954,(R (R Z6494 u28 28) u88 88),Z1954,Z1954⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),Z4721,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5406,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6980 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318⟩,⟨⟨Z486,Z4888,Z486,Z486⟩,⟨(R u84 Z1435 84),Z5794,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2407,Z3579⟩,⟨⟨(R Z674 u46 46),(R Z5019 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1738 u36 36),Z6046,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2671,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4289,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5318,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),(R Z6594 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z331 71),Z4768,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5480,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2194 44),(R Z7192 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3378⟩,⟨⟨Z526,(R Z4928 u78 78),Z526,Z526⟩,⟨Z1553,Z5815,Z1553,Z1553⟩,(R (R Z2503 u108 108) u111 111),Z3649⟩,⟨⟨(R u71 Z745 71),(R Z5036 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z6126 u88 88),Z1763,Z1763⟩,(R u126 Z2815 126),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4362,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨Z2050,Z6731,Z2050,Z2050⟩,Z3071⟩,⟨⟨(R u71 Z364 71),(R Z4795 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5743 u117 117),Z1358,Z1358⟩,⟨(R u44 Z2249 44),(R (R Z7594 u28 28) u111 111),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3443⟩,⟨⟨Z557,(R Z4947 u78 78),Z557,Z557⟩,⟨(R u93 Z1591 93),Z5855,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2570,Z3713⟩,⟨⟨(R u1 Z814 1),(R (R Z5053 u78 78) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1848 100),(R Z6286 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2868,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4106 u78 78) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z5265,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,(R Z6410 u28 28),Z1924,Z1924⟩,(R (R Z2929 u88 88) u116 116)⟩,⟨⟨Z268,Z4667,Z268,Z268⟩,⟨(R u7 Z1135 7),Z5394,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z452,Z4871,Z452,Z452⟩,⟨Z1393,(R Z5779 u117 117),Z1393,Z1393⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z7767 u28 28) u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3545⟩,⟨⟨Z621,(R Z5007 u78 78),Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z5986 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655,Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4223,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5301,Z935,Z935⟩,⟨Z1965,(R Z6514 u88 88),Z1965,Z1965⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z310 7),(R Z4736 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5410,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u44 Z2140 44),(R Z6996 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3328⟩,⟨⟨Z490,Z4892,Z490,Z490⟩,⟨(R u84 Z1440 84),Z5800,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2423,Z3611⟩,⟨⟨(R u7 Z713 7),(R Z5023 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z6062 u28 28),Z1743,Z1743⟩,(R (R Z2691 u20 20) u36 36),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5325,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1996 7),Z6626,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z335 7),Z4777,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,Z5502,Z1288,Z1288⟩,⟨Z2230,(R Z7413 u28 28),Z2230,Z2230⟩,Z3386⟩,⟨⟨Z538,(R Z4932 u78 78),Z538,Z538⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5833 u117 117),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,Z2507,Z3671⟩,⟨⟨(R Z779 u32 32),(R Z5040 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1789 u36 36),Z6142,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2825,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4535,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5378 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2057 100),(R Z6754 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R Z386 u88 88),Z4849,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1370,Z5754,Z1370,Z1370⟩,⟨(R u44 Z2258 44),(R Z7621 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3471⟩,⟨⟨Z573,(R Z4951 u78 78),Z573,Z573⟩,⟨(R u96 Z1639 96),Z5861,(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R (R Z2585 u54 54) u58 58),Z3732⟩,⟨⟨(R u65 Z840 65),Z5193,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6314,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R Z2874 u117 117),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4113 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5272,Z897,Z897⟩,⟨Z1937,(R Z6438 u111 111),Z1937,Z1937⟩,(R u57 Z2941 57)⟩,⟨⟨Z285,Z4683,Z285,Z285⟩,⟨(R u7 Z1143 7),Z5398,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z6899 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3293 126)⟩,⟨⟨Z461,Z4875,Z461,Z461⟩,⟨(R u96 Z1426 96),(R Z5783 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2380 126),(R Z7842 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3551⟩,⟨⟨(R u93 Z644 93),(R Z5011 u78 78),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,Z2659,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5306,Z943,Z943⟩,⟨Z1973,(R Z6538 u28 28),Z1973,Z1973⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z319 71),(R Z4743 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5414 u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2180,(R Z7043 u28 28),Z2180,Z2180⟩,Z3352⟩,⟨⟨Z503,Z4897,Z503,Z503⟩,⟨(R u93 Z1490 93),Z5805,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u44 Z2459 44),Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5028 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1750 100),Z6082,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2740 u54 54) u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5366,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u71 Z2013 71),Z6654,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z339 7),Z4784,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,Z5715,Z1322,Z1322⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7529 u28 28) u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3415⟩,⟨⟨Z545,(R Z4936 u78 78),Z545,Z545⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5841,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u57 Z2525 57),Z3689⟩,⟨⟨Z791,(R Z5044 u78 78),Z791,Z791⟩,⟨(R u100 Z1794 100),(R Z6162 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2836,Z3881⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4551,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1088,Z5382,Z1088,Z1088⟩,⟨Z2064,(R Z6808 u28 28),Z2064,Z2064⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z398 1),Z4859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z5758,Z1376,Z1376⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R Z7650 u28 28) u116 116),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3500⟩,⟨⟨Z578,(R Z4958 u78 78),Z578,Z578⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5867,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R Z2610 u116 116),Z3739⟩,⟨⟨(R u65 Z849 65),Z5200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6338 u111 111),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2878,(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4119 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5279,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6454 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4699,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1149 7),Z5402,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6931,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z476,Z4884,Z476,Z476⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5787,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u126 Z2391 126),Z3570⟩,⟨⟨(R u30 Z655 30),(R Z5015 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1733 u36 36),(R Z6022 u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2663 u116 116),Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z5310,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4747 u78 78) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5471,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2187,(R (R Z7135 u28 28) u116 116),Z2187,Z2187⟩,Z3359⟩,⟨⟨Z519,(R Z4921 u78 78),Z519,Z519⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5811 u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2495,Z3642⟩,⟨⟨(R u71 Z733 71),(R (R Z5032 u78 78) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1754 100),Z6102,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2745 u61 61),Z3840⟩⟩,⟨⟨⟨Z88,Z4310,Z88,Z88⟩,⟨Z1046,Z5370,Z1046,Z1046⟩,⟨Z2030,Z6686,Z2030,Z2030⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z343 7),Z4791,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1338,Z5732,Z1338,Z1338⟩,⟨(R u44 Z2243 44),(R Z7589 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3427⟩,⟨⟨(R u44 Z550 44),(R Z4943 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u96 Z1586 96),(R Z5847 u117 117),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u121 Z2547 121),Z3694⟩,⟨⟨(R u96 Z803 96),(R Z5048 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1805,Z6182,Z1805,Z1805⟩,Z2857,Z3885⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4579,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1108,(R Z5386 u117 117),Z1108,Z1108⟩,⟨Z2070,Z6886,Z2070,Z2070⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z422 65),Z4863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,Z5768,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7732 u88 88) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3506⟩,⟨⟨Z586,(R (R Z4962 u78 78) u117 117),Z586,Z586⟩,⟨(R u1 Z1663 1),Z5872,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2619,Z3763⟩,⟨⟨(R u65 Z856 65),(R Z5204 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z6362 u28 28),Z1899,Z1899⟩,Z2897,(R Z4089 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4099 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,Z5258,Z884,Z884⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6390 u111 111),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R Z2926 u88 88) u116 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4631,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5391,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2075 100),(R Z6891 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4868,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨Z2339,(R (R Z7756 u28 28) u111 111),Z2339,Z2339⟩,Z3524⟩,⟨⟨(R Z597 u108 108),(R Z5003 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5298,Z909,Z909⟩,⟨Z1957,(R Z6502 u88 88),Z1957,Z1957⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z305 7),Z4727,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5407,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R (R Z6990 u88 88) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨(R Z487 u78 78),Z4889,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5796,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,Z2409,Z3606⟩,⟨⟨Z705,(R Z5020 u78 78),Z705,Z705⟩,⟨(R u100 Z1739 100),Z6050,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2677,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z5320,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),Z6610,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z332 71),Z4773,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2196 44),(R Z7200 u116 116),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3380⟩,⟨⟨Z529,(R Z4929 u78 78),Z529,Z529⟩,⟨Z1571,Z5816,Z1571,Z1571⟩,(R Z2504 u111 111),Z3651⟩,⟨⟨(R u71 Z748 71),(R Z5037 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,(R u126 Z2816 126),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4367,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z6733,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4796,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),Z5744,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2252 44),(R (R Z7595 u28 28) u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3446⟩,⟨⟨(R u44 Z559 44),(R (R Z4948 u78 78) u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u93 Z1592 93),Z5856,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2576,Z3725⟩,⟨⟨(R u1 Z817 1),(R Z5054 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),Z6294,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2869,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4107 u78 78) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z5266,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,Z6414,Z1925,Z1925⟩,(R (R Z2930 u88 88) u116 116)⟩,⟨⟨Z269,Z4674,Z269,Z269⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z453,(R Z4872 u117 117),Z453,Z453⟩,⟨(R u96 Z1421 96),Z5780,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2346 u125 125),(R (R Z7768 u28 28) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3546⟩,⟨⟨(R Z625 u29 29),(R (R Z5008 u78 78) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1701 65),(R Z5990 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2656,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5303 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1968,(R (R Z6522 u88 88) u111 111),Z1968,Z1968⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),(R Z4740 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),Z5411,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2151 44),(R (R Z6999 u28 28) u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3335⟩,⟨⟨(R Z491 u78 78),Z4893,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u93 Z1484 93),Z5802,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2426,Z3613⟩,⟨⟨(R u7 Z714 7),(R (R Z5025 u78 78) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z6066,Z1744,Z1744⟩,(R (R Z2692 u20 20) u36 36),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4298 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5326,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u7 Z1997 7),Z6634,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z336 7),Z4779,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1293 30),Z5506,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2235,(R Z7491 u28 28),Z2235,Z2235⟩,Z3388⟩,⟨⟨Z540,(R (R Z4933 u78 78) u117 117),Z540,Z540⟩,⟨(R Z1579 u29 29),Z5837,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u57 Z2509 57),Z3672⟩,⟨⟨Z780,(R Z5041 u78 78),Z780,Z780⟩,⟨(R Z1790 u36 36),Z6146,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2826,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4539 u117 117),Z141,Z141⟩,⟨Z1082,Z5379,Z1082,Z1082⟩,⟨Z2059,(R Z6762 u116 116),Z2059,Z2059⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z387,Z4850,Z387,Z387⟩,⟨Z1372,Z5755,Z1372,Z1372⟩,⟨(R u44 Z2261 44),Z7622,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3472⟩,⟨⟨Z574,(R Z4955 u78 78),Z574,Z574⟩,⟨(R u96 Z1642 96),Z5862,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R (R Z2586 u54 54) u58 58),Z3735⟩,⟨⟨(R u65 Z843 65),Z5197,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6318,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R Z2875 u117 117),(R Z4053 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4114 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z5275,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6442 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2945 57)⟩,⟨⟨Z289,Z4691,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5399 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6900,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨Z462,Z4876,Z462,Z462⟩,⟨(R u96 Z1427 96),(R Z5784 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u126 Z2382 126),Z3563⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5012 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,(R Z2660 u116 116),Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4247,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),(R Z5307 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1975,(R Z6542 u28 28),Z1975,Z1975⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z320 71),(R Z4744 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5415,Z1235,Z1235⟩,⟨(R Z2183 u108 108),(R Z7072 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3353⟩,⟨⟨Z514,(R Z4900 u117 117),Z514,Z514⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5806,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u44 Z2461 44),Z3635⟩,⟨⟨(R u7 Z722 7),(R Z5029 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1751 100),(R Z6090 u111 111),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2741 u54 54) u61 61),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5367,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6666 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z340 7),Z4788,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,Z5719,Z1328,Z1328⟩,⟨(R Z2239 u108 108),(R Z7568 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3422⟩,⟨⟨Z546,(R Z4937 u78 78),Z546,Z546⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5842,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R u121 Z2535 121),Z3690⟩,⟨⟨(R u96 Z794 96),(R Z5045 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1796 100),Z6166,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2848,Z3882⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4554,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u30 Z1090 30),Z5383,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2067 100),(R (R Z6846 u28 28) u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z415 65),Z4860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z5759,Z1377,Z1377⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z7676 u116 116),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,Z3501⟩,⟨⟨Z580,(R Z4959 u78 78),Z580,Z580⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5868,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,Z2611,Z3754⟩,⟨⟨(R u65 Z851 65),Z5201,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6342 u116 116),Z1871,Z1871⟩,Z2884,(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4189,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5283,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1951,Z6474,Z1951,Z1951⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z296 u69 69),Z4703,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1167 71),Z5403,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z6957 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z480,(R Z4885 u117 117),Z480,Z480⟩,⟨(R u96 Z1432 96),Z5788,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2396 u78 78),Z3572⟩,⟨⟨Z657,(R Z5016 u78 78),Z657,Z657⟩,⟨(R Z1734 u36 36),Z6026,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2664 u116 116),Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4278,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z5311,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),(R Z6566 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),(R Z4748 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),Z5476,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u108 108),Z7146,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨Z522,(R Z4922 u78 78),Z522,Z522⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5812 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2500,Z3644⟩,⟨⟨(R u71 Z736 71),(R Z5033 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z6110,Z1755,Z1755⟩,(R u126 Z2809 126),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4311,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1051 93),Z5371,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2033,(R (R Z6702 u111 111) u116 116),Z2033,Z2033⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z344 7),Z4792,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u94 94),(R Z5734 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2245 44),(R Z7590 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3428⟩,⟨⟨Z551,(R Z4944 u78 78),Z551,Z551⟩,⟨(R u96 Z1588 96),(R Z5848 u117 117),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u121 Z2548 121),Z3696⟩,⟨⟨(R u96 Z804 96),(R Z5049 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1808,(R Z6190 u88 88),Z1808,Z1808⟩,Z2858,(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4603,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1109,Z5387,Z1109,Z1109⟩,⟨Z2071,Z6887,Z2071,Z2071⟩,Z3211⟩,⟨⟨(R u65 Z424 65),(R Z4864 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5769,Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7742 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z589,(R Z4963 u78 78),Z589,Z589⟩,⟨(R u1 Z1666 1),Z5954,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,Z3775⟩,⟨⟨Z859,Z5205,Z859,Z859⟩,⟨Z1902,Z6370,Z1902,Z1902⟩,(R (R Z2899 u54 54) u64 64),(R Z4093 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4102 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z5262,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6394 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z2927 u88 88) u116 116)⟩,⟨⟨Z247,Z4655,Z247,Z247⟩,⟨Z1129,Z5392,Z1129,Z1129⟩,⟨Z2076,Z6892,Z2076,Z2076⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z436,Z4869,Z436,Z436⟩,⟨Z1391,Z5776,Z1391,Z1391⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R Z7757 u28 28) u116 116),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3527⟩,⟨⟨(R Z598 u108 108),(R Z5005 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2651,Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4215,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5299 u117 117),Z915,Z915⟩,⟨Z1959,(R Z6506 u88 88),Z1959,Z1959⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z306 7),(R Z4734 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5408 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z6993 u28 28),Z2136,Z2136⟩,Z3322⟩,⟨⟨(R Z488 u78 78),(R Z4890 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5798 u117 117),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,Z2411,Z3609⟩,⟨⟨(R u7 Z707 7),(R Z5021 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),Z6054,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2689 u20 20) u36 36),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4291,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z5322,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1993 7),(R Z6618 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4774,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5496,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u44 Z2198 44),(R Z7217 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3382⟩,⟨⟨Z532,(R Z4930 u78 78),Z532,Z532⟩,⟨Z1572,Z5821,Z1572,Z1572⟩,(R (R Z2505 u108 108) u111 111),Z3663⟩,⟨⟨Z758,(R (R Z5038 u78 78) u117 117),Z758,Z758⟩,⟨(R Z1787 u36 36),Z6134,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z2818 126),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1078 30),Z5376,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2053 u36 36),(R Z6738 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u71 Z367 71),Z4797,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z5745,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2254 44),(R Z7596 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3447⟩,⟨⟨(R u44 Z561 44),(R Z4949 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u93 Z1595 93),(R Z5858 u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2581 u54 54) u58 58),Z3727⟩,⟨⟨(R u1 Z823 1),(R Z5055 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),Z6298,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2872 u117 117),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4110 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5268,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1928,Z6422,Z1928,Z1928⟩,(R u57 Z2939 57)⟩,⟨⟨Z270,Z4675,Z270,Z270⟩,⟨(R u7 Z1139 7),Z5396,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3291 126)⟩,⟨⟨Z456,Z4873,Z456,Z456⟩,⟨(R u84 Z1422 84),Z5781,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7821 u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3547⟩,⟨⟨(R u93 Z637 93),(R Z5009 u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2657,Z3793⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4235,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),Z5304,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1971,(R (R Z6526 u88 88) u116 116),Z1971,Z1971⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z4741 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u32 32),(R Z5412 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7025 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3339⟩,⟨⟨(R Z492 u78 78),Z4895,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u93 Z1485 93),(R Z5803 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2427,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z5026 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z6074,Z1746,Z1746⟩,Z2735,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5363,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u71 Z2007 71),(R Z6646 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),Z4782,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1305 30),Z5507,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7510 u116 116),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3390⟩,⟨⟨Z541,(R Z4934 u78 78),Z541,Z541⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5838,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u57 Z2512 57),Z3675⟩,⟨⟨(R Z783 u32 32),(R Z5042 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1791,Z6150,Z1791,Z1791⟩,Z2827,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4543,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1084 30),Z5380,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2061 100),(R Z6783 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z389 1),Z4852,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5756,Z1373,Z1373⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z7632 u116 116),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3489⟩,⟨⟨Z575,(R Z4956 u78 78),Z575,Z575⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z5864 u117 117),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,(R Z2607 u116 116),Z3737⟩,⟨⟨(R u65 Z845 65),Z5198,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6326,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2876,(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4115 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5276,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6446,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨Z292,(R Z4695 u117 117),Z292,Z292⟩,⟨(R u7 Z1146 7),Z5400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6921 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3301 126)⟩,⟨⟨Z469,Z4882,Z469,Z469⟩,⟨(R u84 Z1428 84),(R Z5785 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u126 Z2386 126),Z3564⟩,⟨⟨Z653,(R Z5013 u78 78),Z653,Z653⟩,⟨Z1720,Z6010,Z1720,Z1720⟩,(R Z2661 u116 116),Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4251,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z5308 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1976,(R Z6546 u28 28),Z1976,Z1976⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z321 71),(R Z4745 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5416,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u108 108),(R Z7097 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨Z515,Z4901,Z515,Z515⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5808,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2463,Z3637⟩,⟨⟨(R u7 Z723 7),(R Z5030 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1752 100),(R Z6094 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2743 u54 54) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5368,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6678 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z341 7),Z4789,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1336 u94 94),Z5722,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7578 u28 28) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3424⟩,⟨⟨Z547,(R Z4941 u78 78),Z547,Z547⟩,⟨(R u96 Z1584 96),Z5844,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨(R u96 Z801 96),(R Z5046 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1797 100),Z6174,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2850,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4563,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u30 Z1093 30),Z5384,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2068 100),Z6884,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z418 65),Z4861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5760,Z1378,Z1378⟩,⟨Z2295,(R (R Z7692 u28 28) u88 88),Z2295,Z2295⟩,Z3503⟩,⟨⟨Z583,(R Z4960 u78 78),Z583,Z583⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5869 u117 117),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,(R Z2612 u116 116),Z3756⟩,⟨⟨(R u65 Z853 65),Z5202,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z6354,Z1879,Z1879⟩,Z2885,(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R Z5294 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1952,(R Z6486 u116 116),Z1952,Z1952⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4707,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1169 71),(R Z5404 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z6961 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z481,Z4886,Z481,Z481⟩,⟨(R u96 Z1433 96),Z5790,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2402,Z3574⟩,⟨⟨Z663,(R (R Z5017 u78 78) u117 117),Z663,Z663⟩,⟨(R Z1735 u36 36),Z6030,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2667,Z3808⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5312,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z6570,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z329 71),(R Z4749 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z5478,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z7147,Z2189,Z2189⟩,Z3373⟩,⟨⟨Z523,(R Z4926 u78 78),Z523,Z523⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5813 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2501 u108 108) u111 111),Z3645⟩,⟨⟨(R u71 Z739 71),(R Z5034 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z6114,Z1756,Z1756⟩,(R u126 Z2812 126),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1054 93),Z5372,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2044,(R Z6710 u116 116),Z2044,Z2044⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z361 71),Z4793,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1340 u94 94),Z5736,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u44 Z2246 44),(R Z7591 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3430⟩,⟨⟨(R u44 Z553 44),(R Z4945 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u96 Z1589 96),Z5850,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R Z2556 u117 117),Z3708⟩,⟨⟨(R Z806 u78 78),(R (R Z5051 u78 78) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1817,Z6202,Z1817,Z1817⟩,Z2859,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4614,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5388,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2072,Z6888,Z2072,Z2072⟩,Z3231⟩,⟨⟨(R u65 Z427 65),Z4865,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,Z5771,Z1387,Z1387⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7743 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519⟩,⟨⟨Z593,(R Z4964 u78 78),Z593,Z593⟩,⟨(R u1 Z1672 1),Z5958,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3776⟩,⟨⟨Z864,Z5206,Z864,Z864⟩,⟨Z1908,Z6374,Z1908,Z1908⟩,(R (R Z2900 u54 54) u64 64),(R Z4094 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4103 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5263,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6398,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R Z2928 u88 88)⟩,⟨⟨Z267,Z4663,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5393 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2080,Z6893,Z2080,Z2080⟩,(R Z3259 u125 125)⟩,⟨⟨Z440,Z4870,Z440,Z440⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7762 u28 28),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3533⟩,⟨⟨Z599,(R Z5006 u78 78),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652,Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4219,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5300,Z917,Z917⟩,⟨Z1963,(R Z6510 u88 88),Z1963,Z1963⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z309 7),(R Z4735 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5409,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u44 Z2138 44),(R Z6995 u28 28),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3326⟩,⟨⟨(R Z489 u78 78),Z4891,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u96 Z1439 96),Z5799,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2413,Z3610⟩,⟨⟨(R u7 Z710 7),(R Z5022 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),(R Z6058 u88 88),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2690 u20 20) u36 36),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R Z5323 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),(R Z6622 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z334,Z4775,Z334,Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5500,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2207,(R Z7322 u28 28),Z2207,Z2207⟩,Z3385⟩,⟨⟨Z535,(R Z4931 u78 78),Z535,Z535⟩,⟨(R (R Z1574 u29 29) u32 32),Z5826,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,(R Z2506 u108 108),Z3665⟩,⟨⟨Z771,(R Z5039 u78 78),Z771,Z771⟩,⟨(R Z1788 u36 36),Z6138,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2821 u117 117),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z6749,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u71 Z369 71),Z4798,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,Z5750,Z1369,Z1369⟩,⟨(R u44 Z2255 44),Z7612,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3458⟩,⟨⟨(R u44 Z564 44),(R Z4950 u78 78),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u96 Z1638 96),Z5860,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R Z2582 u54 54) u58 58),Z3729⟩,⟨⟨(R u1 Z828 1),(R Z5056 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6306 u88 88),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,(R Z2873 u117 117),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4111 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z5270,Z895,Z895⟩,⟨Z1931,Z6430,Z1931,Z1931⟩,(R u57 Z2940 57)⟩,⟨⟨Z271,(R Z4678 u117 117),Z271,Z271⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z6898 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3292 126)⟩,⟨⟨Z459,Z4874,Z459,Z459⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5782,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 Z2377 126),Z7822,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩,⟨⟨(R u93 Z641 93),(R Z5010 u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1704 65),Z5998,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,Z3795⟩⟩,⟨⟨⟨Z35,(R Z4239 u117 117),Z35,Z35⟩,⟨(R Z942 u20 20),Z5305,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1972,(R Z6530 u88 88),Z1972,Z1972⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z317 7),(R Z4742 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5413 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2171,Z7038,Z2171,Z2171⟩,Z3351⟩,⟨⟨Z493,Z4896,Z493,Z493⟩,⟨(R u93 Z1487 93),Z5804,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2454,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5027 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1749 100),Z6078,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2738,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4302,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5364,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2010 71),Z6650,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z338 7),Z4783,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5508,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7520 u88 88) u116 116),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3413⟩,⟨⟨Z544,(R Z4935 u78 78),Z544,Z544⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5840,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u57 Z2518 57),Z3677⟩,⟨⟨(R u96 Z790 96),(R (R Z5043 u78 78) u117 117),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1793 100),(R Z6158 u111 111),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2830,Z3880⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4547,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1087 30),Z5381,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2062 100),(R Z6791 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z392 1),Z4857,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5757 u117 117),Z1375,Z1375⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z7641 u88 88) u116 116),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3498⟩,⟨⟨Z577,(R Z4957 u78 78),Z577,Z577⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5866,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,(R Z2608 u116 116),Z3738⟩,⟨⟨(R u65 Z847 65),Z5199,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6330,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R Z2877 u117 117),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4118 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5278,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6450 u88 88),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4698,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1148 7),Z5401,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6927,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z470,Z4883,Z470,Z470⟩,⟨(R u84 Z1429 84),Z5786,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z2388 126),Z3568⟩,⟨⟨Z654,(R Z5014 u78 78),Z654,Z654⟩,⟨Z1729,(R Z6018 u111 111),Z1729,Z1729⟩,(R Z2662 u116 116),Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4271,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z5309 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R Z6550 u28 28),Z1977,Z1977⟩,Z3018⟩,⟨⟨(R u71 Z322 71),(R Z4746 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5417,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u108 108),(R Z7120 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨Z518,Z4903,Z518,Z518⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5809,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u44 Z2472 44),Z3641⟩,⟨⟨(R u7 Z725 7),(R Z5031 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1753 100),Z6098,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2744 u54 54) u61 61),Z3839⟩⟩,⟨⟨⟨Z87,Z4307,Z87,Z87⟩,⟨(R Z1044 u29 29),(R Z5369 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2022 71),(R Z6682 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z342 7),Z4790,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1337 u94 94),Z5723,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2241 u111 111),(R Z7588 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3425⟩,⟨⟨Z548,(R Z4942 u78 78),Z548,Z548⟩,⟨(R u96 Z1585 96),Z5846,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u121 Z2542 121),Z3692⟩,⟨⟨Z802,(R (R Z5047 u78 78) u117 117),Z802,Z802⟩,⟨(R u100 Z1799 100),Z6178,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2856,Z3884⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4571,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1099 u54 54),Z5385,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2069 100),Z6885,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z421 65),Z4862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5766,Z1384,Z1384⟩,⟨Z2310,(R (R Z7696 u28 28) u88 88),Z2310,Z2310⟩,Z3505⟩,⟨⟨Z584,(R Z4961 u78 78),Z584,Z584⟩,⟨Z1659,(R Z5871 u117 117),Z1659,Z1659⟩,Z2613,Z3757⟩,⟨⟨(R u65 Z854 65),Z5203,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z6358 u88 88),Z1893,Z1893⟩,Z2888,(R Z4086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5296,Z907,Z907⟩,⟨Z1953,Z6490,Z1953,Z1953⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4711 u117 117),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1171 71),Z5405,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6969 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z482,Z4887,Z482,Z482⟩,⟨(R u84 Z1434 84),Z5793,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2404,Z3575⟩,⟨⟨(R u30 Z669 30),(R Z5018 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1736 u36 36),Z6034,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2668,Z3809⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4287,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5317,Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z6590 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z330 71),(R Z4750 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5479,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u44 Z2190 44),Z7158,(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3375⟩,⟨⟨Z525,(R Z4927 u78 78),Z525,Z525⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5814,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2502 u108 108) u111 111),Z3647⟩,⟨⟨(R u71 Z742 71),(R Z5035 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6118,Z1758,Z1758⟩,(R u126 Z2813 126),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5373,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2046,Z6713,Z2046,Z2046⟩,Z3069⟩,⟨⟨(R u71 Z362 71),Z4794,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5741,Z1341,Z1341⟩,⟨(R u44 Z2248 44),(R Z7592 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3441⟩,⟨⟨(R u44 Z555 44),(R Z4946 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u93 Z1590 93),Z5852,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2560,Z3710⟩,⟨⟨Z811,(R (R Z5052 u78 78) u117 117),Z811,Z811⟩,⟨(R u100 Z1845 100),(R Z6226 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2860,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4623,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5389,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2073 100),Z6889,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5772,Z1388,Z1388⟩,⟨Z2326,(R (R Z7746 u28 28) u116 116),Z2326,Z2326⟩,Z3521⟩,⟨⟨(R Z594 u108 108),(R Z4965 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z3778⟩,⟨⟨Z873,Z5207,Z873,Z873⟩,⟨(R Z1919 u69 69),Z6378,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2907,(R Z4095 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28340 ok28340)
