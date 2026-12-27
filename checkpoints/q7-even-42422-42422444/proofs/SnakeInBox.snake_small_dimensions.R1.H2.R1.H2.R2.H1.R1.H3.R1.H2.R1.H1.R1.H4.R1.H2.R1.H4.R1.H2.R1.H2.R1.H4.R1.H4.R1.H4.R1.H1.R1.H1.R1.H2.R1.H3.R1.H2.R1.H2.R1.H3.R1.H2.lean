import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s33263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959404) (lf 1044946171204288544) (lf 90117)) (node (lf 58827831877675) (lf 14630469718) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916693) (lf 954875276826345536) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 1044909887320227848) (lf 2089087) (lf 2089087))) (node (node (lf 1138699) (lf 1080980468130512980) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 125351036977196) (lf 30239992635415) (lf 30239992635415)) (node (lf 9371954918371161129118) (lf 1080983764853276744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 981868287690752024) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 100061329965110) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 1008926169741606998) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490139) (lf 8191048004439824875540) (lf 3490139) (lf 3490139))) (node (node (lf 1279072873855746060) (lf 112162400469046) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12249124504285601153036) (lf 119852807749690) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577312604388730732592) (lf 101165137043478) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 112159246352395) (lf 7674638250666331865110) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1204359) (lf 119856096297018) (lf 828759099599880230) (lf 1204359)) (node (lf 11068532859376786243596) (lf 128657893703776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15034122392) (lf 139646433148992) (lf 15034122392) (lf 15034122392)) (node (lf 3449251) (lf 7305676339897124077576) (lf 3449251) (lf 3449251))) (node (node (lf 112159649513604) (lf 1053965467436007520) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802505322647) (lf 112155958018092) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 1117021358502264904) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 6125057699778824273932) (lf 3359035) (lf 3359035))) (node (node (lf 954846693886673028) (lf 1026904284635660312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125358017364100) (lf 1116992771199598646) (lf 125358017364100) (lf 125358017364100)) (node (lf 59930564976683) (lf 1144050653250650198) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 828753600833699860) (lf 3506533) (lf 3506533))) (node (node (lf 14966579351) (lf 15033172026) (lf 14966579351) (lf 14966579351)) (node (lf 1712335) (lf 1008918473160097850) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 5460866824533992112136) (lf 679987) (lf 679987)) (node (lf 1035911486239457304) (lf 738675003700281370) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 2483200005) (lf 125353654517824) (lf 936849889374634032) (lf 2483200005)) (node (lf 1433767) (lf 136355548954736) (lf 1433767) (lf 1433767)) (node (lf 122060489244874) (lf 1144042956669141056) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244303) (lf 8560181037701221892104) (lf 3244303) (lf 3244303))) (node (node (lf 1695883) (lf 1144050654123114616) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909034) (lf 119852807929900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638241507) (lf 1144026463994560588) (lf 15638241507) (lf 15638241507)) (node (lf 3162439) (lf 7674638245168773726220) (lf 3162439) (lf 3162439))) (node (node (lf 819742003734659206) (lf 1143997876692238360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1035941177349128326) (lf 8486421108292781178934) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194605) (lf 9150639026026098540640) (lf 7584194605) (lf 7584194605)) (node (lf 3359091) (lf 7453376399873705295892) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 16107044928) (lf 11208532131) (lf 11208532131)) (node (lf 101553901283135817486237712) (lf 1053962166686400570) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 6051198663690790535176) (lf 8121147447) (lf 8121147447)) (node (lf 1138760) (lf 999900282681540634) (lf 1138760) (lf 1138760)))) (node (node (node (lf 1237127) (lf 139647037456456) (lf 8560181067388035842110) (lf 1237127)) (node (lf 1466531) (lf 4295442476) (lf 1466531) (lf 1466531)) (node (lf 53332690034775) (lf 1035944469373550664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 7674512144379207122956) (lf 3293467) (lf 3293467))) (node (node (lf 5436088337) (lf 139648178307096) (lf 5436088337) (lf 5436088337)) (node (lf 140200551833759) (lf 1053967664244621356) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257831) (lf 9150666036628746534988) (lf 15638257831) (lf 15638257831)) (node (lf 3244369) (lf 6051207677487115059220) (lf 3244369) (lf 3244369))) (node (node (lf 6107389979) (lf 524332) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114685647) (lf 666607519896076296) (lf 17114685647) (lf 17114685647)) (node (lf 3375485) (lf 891795194289324054) (lf 3375485) (lf 3375485))) (node (node (lf 125355399856260) (lf 123158993305676) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 1117021358502264890) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 8191029983444245594120) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 15436177510) (lf 1044928579017981984) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 155659) (lf 918834388870463542) (lf 828755800930730020) (lf 155659)) (node (lf 95668988559498) (lf 15704342614) (lf 95668988559498) (lf 95668988559498)) (node (lf 47834326425623) (lf 1080976068271767616) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884831944766) (lf 828752500516749320) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 614411) (lf 131950455947350) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 136347495432236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 1080987063388209224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 7674539165976971395084) (lf 3309867) (lf 3309867))) (node (node (lf 14161207443) (lf 1143997876692008984) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 1035927976698921014) (lf 15235342531) (lf 15235342531)) (node (lf 132506789404901) (lf 1117012562409111638) (lf 132506789404901) (lf 132506789404901)) (node (lf 3318163) (lf 792714901499150356) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 125356540198966) (lf 4228128799) (lf 4228128799)) (node (lf 14027432077) (lf 136347495432250) (lf 14027432077) (lf 14027432077)) (node (lf 132506789224625) (lf 108859503460384) (lf 132506789224625) (lf 132506789224625)) (node (lf 10201686040) (lf 936849887629803542) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 1335435) (lf 126453166161978) (lf 936849888703545382) (lf 1335435)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (node (lf 136354475966616) (lf 1144034160575987776) (lf 136354475966616) (lf 136354475966616)) (node (lf 3383707) (lf 8560081958509419560968) (lf 3383707) (lf 3383707))) (node (node (lf 253963) (lf 1035953267681312868) (lf 253963) (lf 253963)) (node (lf 9076653869361651925142) (lf 1053954470104891436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 1144050653250650184) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 828753600296828940) (lf 3506491) (lf 3506491))) (node (node (lf 47832447049751) (lf 1116976278525247512) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 100061330079798) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 8855464095949909688410) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457383) (lf 6494019607249497178132) (lf 3457383) (lf 3457383))) (node (node (lf 6509830169) (lf 16107044922) (lf 6509830169) (lf 6509830169)) (node (lf 14966972615) (lf 1144026463994478650) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603)) (node (lf 1143997877296545816) (lf 855768595756744730) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 1122437) (lf 131950724382784) (lf 936853188446388286) (lf 1122437)) (node (lf 11215908654132681342992) (lf 100059853537324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999919527894007962) (lf 112155958018120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 8560289124092278980616) (lf 3195157) (lf 3195157))) (node (node (lf 1433759) (lf 10201071640) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 131948912230444) (lf 1564735) (lf 1564735)) (node (lf 127558718603428) (lf 8412724216084984234060) (lf 127558718603428) (lf 127558718603428)) (node (lf 3342663) (lf 891813890684928012) (lf 3342663) (lf 3342663))) (node (node (lf 18143619768329) (lf 9371927857734559154200) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535120453641) (lf 8486457137089800208438) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175161575) (lf 8855491123045232099428) (lf 16175161575) (lf 16175161575)) (node (lf 3506547) (lf 8191264177221939052564) (lf 3506547) (lf 3506547))) (node (node (lf 11476983971) (lf 14227767368) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 1026943867054456890) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 7010429355525432049672) (lf 7986798679) (lf 7986798679)) (node (lf 14228217940) (lf 747687700647411744) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 40133852274697) (lf 1008918475777507404) (lf 8191291226307494019142) (lf 40133852274697)) (node (lf 1515699) (lf 119852807700524) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 1144030862041055304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 675616912067182604) (lf 3490077) (lf 3490077))) (node (node (lf 14026940557) (lf 1008889885857513496) (lf 14026940557) (lf 14026940557)) (node (lf 139650795946142) (lf 1053968763756265516) (lf 139650795946142) (lf 139650795946142)) (node (lf 16577781959) (lf 1117009263874195540) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 7305586274501646270484) (lf 3424597) (lf 3424597))) (node (node (lf 86871821664394) (lf 704556) (lf 86871821664394) (lf 86871821664394)) (node (lf 120410416439491) (lf 8855464076158700388406) (lf 120410416439491) (lf 120410416439491)) (node (lf 1144046262452797646) (lf 666609718516678668) (lf 1144046262452797646) (lf 1144046262452797646)) (node (lf 3473789) (lf 6272631657866327261206) (lf 3473789) (lf 3473789))) (node (node (lf 10846928735012479320070) (lf 131955086458956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698586323) (lf 1144050653250650170) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 828747002958528520) (lf 16712130745) (lf 16712130745)) (node (lf 16644104312) (lf 1044931877552914464) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548883) (lf 1008906381149601846) (lf 8560081973902582349860) (lf 548883)) (node (lf 1053937981793255562) (lf 123159932829786) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672326) (lf 981901273039798336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204243140798) (lf 6494001586253917896712) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1663115) (lf 1026940571136852058) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 119852807815212) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457250336) (lf 1080989262411497544) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 792710503452639244) (lf 3211569) (lf 3211569))) (node (node (lf 1220629) (lf 1053925882802470936) (lf 1220629) (lf 1220629)) (node (lf 15369609411) (lf 100060390490166) (lf 15369609411) (lf 15369609411)) (node (lf 1117024664621465828) (lf 1144039658134208598) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440993) (lf 936830091722489876) (lf 3440993) (lf 3440993))) (node (node (lf 6375596059) (lf 136351656640566) (lf 6375596059) (lf 6375596059)) (node (lf 5436465223) (lf 123151745351738) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 101166210785318) (lf 1007735) (lf 1007735)) (node (lf 83571943997464) (lf 7674701301061115166742) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1597603) (lf 139647305891898) (lf 828759099868315690) (lf 1597603)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 1053967664244621376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 936849886690279432) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416639129) (lf 981901273039798316) (lf 12416639129) (lf 12416639129)) (node (lf 15772442787) (lf 8486457149184428113996) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 8560036924712169029644) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 8486421091800106762264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630151028807) (lf 1035927976699035702) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 9371999951612480929882) (lf 129207851638955) (lf 129207851638955)) (node (lf 3441003) (lf 8560081965106489327636) (lf 3441003) (lf 3441003))) (node (node (lf 1335331) (lf 13690830912) (lf 1335331) (lf 1335331)) (node (lf 53331750395977) (lf 1117009263874179130) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 828739306377019400) (lf 135255098540210) (lf 135255098540210)) (node (lf 12214951990) (lf 828753601236353050) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1220741) (lf 112159514787912) (lf 936857586492899398) (lf 1220741)) (node (lf 16107577518) (lf 981884780365135916) (lf 16107577518) (lf 16107577518)) (node (lf 761947) (lf 1035940071326974024) (lf 761947) (lf 761947)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 10201251864) (lf 1187857) (lf 1187857)) (node (lf 35738356211759) (lf 1053962166686400556) (lf 35738356211759) (lf 35738356211759)) (node (lf 65427854647335) (lf 8634103159368411021388) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 8191210129628363997196) (lf 3195211) (lf 3195211))) (node (node (lf 101715094462601) (lf 8855464059666025971736) (lf 101715094462601) (lf 101715094462601)) (node (lf 1477237857751474184) (lf 1026920777310191670) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 17114734823) (lf 8855491124144743727206) (lf 17114734823) (lf 17114734823)) (node (lf 3408249) (lf 8560289130689348747284) (lf 3408249) (lf 3408249))) (node (node (lf 15235113123) (lf 15301640264) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 1035953265466703930) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791)) (node (lf 14630838362) (lf 936838887815544864) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 9740205143286557491204) (lf 1080976070084001868) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12013838485) (lf 131948912001068) (lf 12013838485) (lf 12013838485)) (node (lf 140202833862875) (lf 126450683002952) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 6493929530858903093260) (lf 3277089) (lf 3277089))) (node (node (lf 936845489248239752) (lf 819738698957897752) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 175926223028272) (lf 1117021358502264876) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 8634085149367948017748) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 693635708623208468) (lf 3359063) (lf 3359063))) (node (node (lf 2214813717) (lf 15435874348) (lf 2214813717) (lf 2214813717)) (node (lf 8634004080183119200394) (lf 9150620988537844842550) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144046262184165550) (lf 747674511809495052) (lf 1144046262184165550) (lf 1144046262184165550)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 119860995244116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 119852807815232) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 747672307484590088) (lf 1007723) (lf 1007723)) (node (lf 9328607276) (lf 114361557975072) (lf 9328607276) (lf 9328607276))))) (node (node (node (node (lf 1138821) (lf 1116992772475125814) (lf 1044936279626416164) (lf 1138821)) (node (lf 24741897609229) (lf 136354072559706) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101239449) (lf 1144030862041055296) (lf 15101239449) (lf 15101239449)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619))) (node (node (lf 81000834017446539126980612) (lf 1026943869671735392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 128649974579244) (lf 135802102669463) (lf 135802102669463)) (node (lf 1859683) (lf 1080990361923141704) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 909804095509102604) (lf 3359031) (lf 3359031))) (node (node (lf 14295408787) (lf 954846689523990552) (lf 14295408787) (lf 14295408787)) (node (lf 15369609349) (lf 1008906378532094006) (lf 15369609349) (lf 15369609349)) (node (lf 136355549880550) (lf 1117021358502264918) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375461) (lf 6493992585651732906004) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 13690830906) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 136347495497786) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 1044931878828441648) (lf 1007715) (lf 1007715)) (node (lf 981868290979348504) (lf 7674755344256643710998) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 1409359877) (lf 116557561364544) (lf 936849888971980842) (lf 1409359877)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (node (lf 104576584816600607743361050) (lf 1053968763756265536) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7674701293364533772296) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 1144040758518464614) (lf 1433745) (lf 1433745)) (node (lf 136351858475160) (lf 1053958868151468076) (lf 136351858475160) (lf 136351858475160)) (node (lf 13134604257418583777378) (lf 9371900864724097204300) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3473729) (lf 7305676342096147333132) (lf 3473729) (lf 3473729))) (node (node (lf 6715326495144419672198) (lf 1008889885857857560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 98531217821732469624815622) (lf 7822338321638029361206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742797) (lf 8855464099248444571744) (lf 7315742797) (lf 7315742797)) (node (lf 3457393) (lf 1044936278552674324) (lf 3457393) (lf 3457393))) (node (node (lf 6644080675) (lf 15033172032) (lf 6644080675) (lf 6644080675)) (node (lf 53331750363153) (lf 139646433148986) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 8559919828922833928200) (lf 2023543) (lf 2023543)) (node (lf 1138752) (lf 7010555466210603302938) (lf 1138752) (lf 1138752)))) (node (node (node (lf 188423) (lf 123154362794056) (lf 999913478834339920) (lf 188423)) (node (lf 16107577488) (lf 1053942375476805676) (lf 16107577488) (lf 16107577488)) (node (lf 6241820749) (lf 116554004594760) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 828743704692031500) (lf 3162395) (lf 3162395))) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (node (lf 96111964126363120197550110) (lf 1053965465221333036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638257891) (lf 9371981929517390020684) (lf 15638257891) (lf 15638257891)) (node (lf 3457357) (lf 8560226075896518934540) (lf 3457357) (lf 3457357))) (node (node (lf 12416393365) (lf 9371999915328597213208) (lf 12416393365) (lf 12416393365)) (node (lf 99739700883462732043010058) (lf 8412697182392592056374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114734767) (lf 9150666053121420951658) (lf 17114734767) (lf 17114734767)) (node (lf 3506553) (lf 747680004065984534) (lf 3506553) (lf 3506553))) (node (node (lf 10773348923200854310916) (lf 16643981384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1080987069898670224) (lf 1144039658134208570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 828744803935240200) (lf 16577781943) (lf 16577781943)) (node (lf 15301927012) (lf 936839987327189024) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 684626317392527492) (lf 1008922874092453972) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351829) (lf 112155286831148) (lf 1351829) (lf 1351829)) (node (lf 140202699612319) (lf 1008926169741606984) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 8559964867118130970636) (lf 3309861) (lf 3309861))) (node (node (lf 3422740499) (lf 9150404799263056248856) (lf 3422740499) (lf 3422740499)) (node (lf 1597507) (lf 1144050653250650156) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 9150621005030519259220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359067) (lf 828747003763834900) (lf 3359067) (lf 3359067))) (node (node (lf 2214764557) (lf 17046683692) (lf 2214764557) (lf 2214764557)) (node (lf 44535388921869) (lf 9372062982216054931510) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722499121) (lf 855760903269236748) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506559) (lf 7453250300183650320406) (lf 3506559) (lf 3506559))) (node (node (lf 1035927981061849222) (lf 128657088397396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308438262509879316) (lf 128649974579264) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007709) (lf 891787497707929608) (lf 1007709) (lf 1007709)) (node (lf 125353654517804) (lf 1044939574134423584) (lf 125353654517804) (lf 125353654517804)))))) (node (node (node (node (node (lf 155653) (lf 139647305891884) (lf 1044949469739221024) (lf 155653)) (node (lf 90067113590792198824411146) (lf 15033172054) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916693) (lf 981896874993221696) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884832141406) (lf 6125057697579801018376) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 106507) (lf 119855827861590) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 126450682822700) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621381278) (lf 1117012562409111624) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 828747003226963980) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 1026904284635545624) (lf 14161191059) (lf 14161191059)) (node (lf 1859779) (lf 981884780365168694) (lf 1859779) (lf 1859779)) (node (lf 66527500738633) (lf 1026940568519524438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162463) (lf 738671705165398036) (lf 3162463) (lf 3162463))) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 12249124504285802504204) (lf 123151745286202) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16175145169) (lf 891797396467007514) (lf 16175145169) (lf 16175145169)) (node (lf 9060401163) (lf 855785094336987158) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1335431) (lf 123154362794042) (lf 855785095410728998) (lf 1335431)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 136354475966616) (lf 1008926169741606976) (lf 136354475966616) (lf 136354475966616)) (node (lf 3482023) (lf 8560054936911655288840) (lf 3482023) (lf 3482023))) (node (node (lf 253969) (lf 1080987064931844192) (lf 253969) (lf 253969)) (node (lf 135801968320663) (lf 981896874993221676) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772459235) (lf 1144042956669141064) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 6493992581253686394892) (lf 3391803) (lf 3391803))) (node (node (lf 1237015) (lf 1035911484024619032) (lf 1237015) (lf 1237015)) (node (lf 125358554235012) (lf 1144014369366474806) (lf 125358554235012) (lf 125358554235012)) (node (lf 58830516477995) (lf 8412724223781565628506) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 7305658332095684329492) (lf 3359079) (lf 3359079))) (node (node (lf 14966841503) (lf 15301640250) (lf 14966841503) (lf 14966841503)) (node (lf 13893198023) (lf 1026932871938015290) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 5534653800828964536328) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1053925885017407512) (lf 747682203089240090) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 9463472261) (lf 126452897726528) (lf 1044936280431722544) (lf 9463472261)) (node (lf 1564847) (lf 139654083887216) (lf 1564847) (lf 1564847)) (node (lf 122060489244826) (lf 1117024657037197376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260687) (lf 7674755336560062316552) (lf 3260687) (lf 3260687))) (node (node (lf 1302663) (lf 10200907800) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909018) (lf 123151745466412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108474425509) (lf 8412697194487219961932) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 8191147079233580695564) (lf 3227975) (lf 3227975))) (node (node (lf 1253401) (lf 8265123213309972791320) (lf 1253401) (lf 1253401)) (node (lf 126457193447558) (lf 9150503894947532996662) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693645) (lf 9150666047623862812768) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 7674737328758622568468) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 16643981376) (lf 11476967587) (lf 11476967587)) (node (lf 101553901350691461298487312) (lf 1080983764853276730) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800679) (lf 6124985639985762959368) (lf 8523800679) (lf 8523800679)) (node (lf 13691314252) (lf 1044936278955327514) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1368199) (lf 954875280517398604) (lf 8191291221909447508030) (lf 1368199)) (node (lf 1466515) (lf 4832313388) (lf 1466515) (lf 1466515)) (node (lf 69825498701915) (lf 1053958868151468104) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 8191020978444014092300) (lf 3375389) (lf 3375389))) (node (node (lf 5436219409) (lf 83567179038744) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 1080989262411497516) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108608413863) (lf 9372026965513663807564) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 6124994653782087483412) (lf 3342673) (lf 3342673))) (node (node (lf 50031738740763) (lf 589868) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410282221763) (lf 9371954895824997842998) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114685615) (lf 74774642688008) (lf 17114685615) (lf 17114685615)) (node (lf 3391869) (lf 936831191234117654) (lf 3391869) (lf 3391869))) (node (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 1144042956669141050) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 8559964864919107715080) (lf 206716307161204) (lf 206716307161204)) (node (lf 15704612970) (lf 101166881308704) (lf 15704612970) (lf 15704612970))))) (node (node (node (node (lf 286731) (lf 954863185621057590) (lf 7010528450110397169700) (lf 286731)) (node (lf 1053937981793255562) (lf 16107044950) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65427317907527) (lf 1117004865827602496) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783967) (lf 7305649318299359805448) (lf 17114783967) (lf 17114783967))) (node (node (lf 1155211) (lf 136348502523990) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 139646432968748) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332555735073) (lf 1117015860944044104) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375405) (lf 738667307118886924) (lf 3375405) (lf 3375405))) (node (node (lf 12013756563) (lf 83567716073496) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 1080963973643714614) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 1026943867054456918) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 101165002129428) (lf 3342687) (lf 3342687))) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (node (lf 114362968260748) (lf 112155286896698) (lf 114362968260748) (lf 114362968260748)) (node (lf 132506722107568) (lf 108859906113568) (lf 132506722107568) (lf 132506722107568)) (node (lf 83572212203544) (lf 999900282413105174) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 1597579) (lf 128652189450298) (lf 999900283486847014) (lf 1597579)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1026943867054456896) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 855785093397463048) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 1035953267949748324) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 1080976068271767596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 8043735291414593568844) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 7453232280287582666764) (lf 3522875) (lf 3522875))) (node (node (lf 84022336846697872777953286) (lf 1143997876692123672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 47833655337027) (lf 981884780365283382) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772442827) (lf 9150612001129799385178) (lf 15772442827) (lf 15772442827)) (node (lf 3342697) (lf 7010555462912068419604) (lf 3342697) (lf 3342697))) (node (node (lf 6510092321) (lf 16643981370) (lf 6510092321) (lf 6510092321)) (node (lf 1695943) (lf 981901273039798330) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 6124949611188743929864) (lf 1859795) (lf 1859795)) (node (lf 1138732) (lf 891797393312579610) (lf 1138732) (lf 1138732)))) (node (node (node (lf 10000375941) (lf 136348770959424) (lf 999903583229689918) (lf 10000375941)) (node (lf 11216124826914795126800) (lf 100060390408236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510321755) (lf 981896874993221704) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 5534689831825006821388) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 10201137176) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 136347495612460) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 8634085144969901506636) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 936849886958714892) (lf 3408201) (lf 3408201))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729259986953) (lf 9150539923744552026166) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114734827) (lf 9150639028225121796196) (lf 17114734827) (lf 17114734827)) (node (lf 3539315) (lf 8560199058696801173524) (lf 3539315) (lf 3539315))) (node (node (lf 12013854883) (lf 704584) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353741) (lf 1053965465221333050) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 7305577260705321746440) (lf 7986798647) (lf 7986798647)) (node (lf 1106006) (lf 792723697592205344) (lf 1106006) (lf 1106006)))) (node (node (node (lf 9739988966106397196292) (lf 1008918476045942860) (lf 8560289158177139441734) (lf 9739988966106397196292)) (node (lf 12416606373) (lf 123151745237036) (lf 12416606373) (lf 12416606373)) (node (lf 105785658228184424664121374) (lf 119852807929928) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 6051207673089068548108) (lf 3522845) (lf 3522845))) (node (node (lf 11879456905) (lf 1026904284635430936) (lf 11879456905) (lf 11879456905)) (node (lf 1144019320927797406) (lf 1080990361923141676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577781927) (lf 8265123246295321624660) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 7674521155976508391444) (lf 3473749) (lf 3473749))) (node (node (lf 119857371897994) (lf 14630469676) (lf 119857371897994) (lf 119857371897994)) (node (lf 129207314800843) (lf 9150611981338590085174) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144046262452797614) (lf 666609718919331852) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 3506557) (lf 6493992586751244533782) (lf 3506557) (lf 3506557))) (node (node (lf 10847144907794593103878) (lf 136353133035596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916739) (lf 112155286896704) (lf 14295916739) (lf 14295916739)) (node (lf 16712016057) (lf 7674539163777948139528) (lf 16712016057) (lf 16712016057)) (node (lf 16644137080) (lf 104465953177632) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 548899) (lf 1008906381418037302) (lf 855785095276511268) (lf 548899)) (node (lf 26941055131685) (lf 125358956118106) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 1008922871206674496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 828753600028393480) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 1053962168901124186) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 123151745351724) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401323032608) (lf 1117018059967332424) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244337) (lf 101164465258508) (lf 3244337) (lf 3244337))) (node (node (lf 5704458261) (lf 1116976278525181976) (lf 5704458261) (lf 5704458261)) (node (lf 15369674947) (lf 954863182198341686) (lf 15369674947) (lf 15369674947)) (node (lf 1117024664621465828) (lf 1053968763756265558) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490145) (lf 999880487445200916) (lf 3490145) (lf 3490145))) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (node (lf 6376005711) (lf 125351037042746) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 101166210834470) (lf 974947) (lf 974947)) (node (lf 918817896196046872) (lf 8191210135125922136086) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 7158066364012550996100) (lf 9060286528) (lf 7010555475006696325162) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (node (lf 50033349713947) (lf 1080989262411497536) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 999900281473581064) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 1144039659006836836) (lf 1187979) (lf 1187979)) (node (lf 16711622839) (lf 1008922871206674476) (lf 16711622839) (lf 16711622839)) (node (lf 8634112179769926238370) (lf 8634031101774372962380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375425) (lf 6494019602851450667020) (lf 3375425) (lf 3375425))) (node (node (lf 100615582834835) (lf 9150503878454858579992) (lf 100615582834835) (lf 100615582834835)) (node (lf 56630687899719) (lf 1080963973643829302) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207784521898) (lf 9150666044325327929434) (lf 129207784521898) (lf 129207784521898)) (node (lf 3457387) (lf 855785094202769428) (lf 3457387) (lf 3457387))) (node (node (lf 2617548835) (lf 14227767360) (lf 2617548835) (lf 2617548835)) (node (lf 62127843418185) (lf 1144030862041055290) (lf 62127843418185) (lf 62127843418185)) (node (lf 991349) (lf 7453115184498247565320) (lf 991349) (lf 991349)) (node (lf 1105978) (lf 6494019610548032061466) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1351813) (lf 116557561364552) (lf 999907981276201030) (lf 1351813)) (node (lf 131953275027600) (lf 1008906378532012076) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321749) (lf 1053954470104891464) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 119856968712216) (lf 1140957193) (lf 1140957193)) (node (lf 35738356211743) (lf 1080983764853276716) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400238713586335814) (lf 8855464088253328293964) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3244363) (lf 8560145011103226118156) (lf 3244363) (lf 3244363))) (node (node (lf 10268893321) (lf 9371972893730832941080) (lf 10268893321) (lf 10268893321)) (node (lf 1663051) (lf 1035927976699150390) (lf 1663051) (lf 1663051)) (node (lf 16175128783) (lf 9150639029324633423974) (lf 16175128783) (lf 16175128783)) (node (lf 3424633) (lf 693636808134836246) (lf 3424633) (lf 3424633))) (node (node (lf 8338730055520019054755) (lf 15435874376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1080987069898670284) (lf 1053967664244621370) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712130743) (lf 8559955857719852957704) (lf 16712130743) (lf 16712130743)) (node (lf 14630871130) (lf 792724797103849504) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 9740205143287027277830) (lf 1117004867103031372) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 136347495383084) (lf 1515685) (lf 1515685)) (node (lf 123710025195679) (lf 131948912230472) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 7453160222693544607756) (lf 3178789) (lf 3178789))) (node (node (lf 1204243) (lf 819738699360550936) (lf 1204243) (lf 1204243)) (node (lf 175926223028256) (lf 1144042956669141036) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129454243941) (lf 9150593983432754987092) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408215) (lf 6051225691885624573972) (lf 3408215) (lf 3408215))) (node (node (lf 2214813709) (lf 15704342572) (lf 2214813709) (lf 2214813709)) (node (lf 8634058123378647646346) (lf 9371981917422762115126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144042963649282222) (lf 747674512212148236) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 3408255) (lf 7674593214670058078230) (lf 3408255) (lf 3408255))) (node (node (lf 127005875298467) (lf 123159530176596) (lf 127005875298467) (lf 127005875298467)) (node (lf 981901281160872082) (lf 123151745351744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 792708304429383688) (lf 1007707) (lf 1007707)) (node (lf 9328656428) (lf 122058139484192) (lf 9328656428) (lf 9328656428))))) (node (node (node (node (lf 1204357) (lf 9328656442) (lf 7674701308757696561188) (lf 1204357)) (node (lf 26941055082509) (lf 139652607492186) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711852185) (lf 119852807929920) (lf 16711852185) (lf 16711852185)) (node (lf 3260675) (lf 8191102041038283653128) (lf 3260675) (lf 3260675))) (node (node (lf 79174300680324) (lf 1035951068658057312) (lf 79174300680324) (lf 79174300680324)) (node (lf 100617327796375) (lf 131948912115756) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 1117019159478976584) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 936825693675978764) (lf 3408183) (lf 3408183))) (node (node (lf 10268876933) (lf 83568655663128) (lf 10268876933) (lf 10268876933)) (node (lf 15369674885) (lf 1026920777310011446) (lf 15369674885) (lf 15369674885)) (node (lf 136355549880548) (lf 1144042956669141078) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391845) (lf 7305649324896429572116) (lf 3391845) (lf 3391845))) (node (node (lf 12819095707) (lf 14227767354) (lf 12819095707) (lf 12819095707)) (node (lf 14027448523) (lf 139646433034298) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 127555697860712) (lf 1007699) (lf 1007699)) (node (lf 1008889888475185176) (lf 8560199059796312801302) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 2483101701) (lf 9060401216) (lf 1044936280029069354) (lf 2483101701)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 1117019159478976576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 8191210127429340741640) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 1080992562758418538) (lf 1695889) (lf 1695889)) (node (lf 34638576115755) (lf 1080980466318344236) (lf 34638576115755) (lf 34638576115755)) (node (lf 107598678076773038304280612) (lf 1026932871938097228) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 7453250294686092181516) (lf 3506497) (lf 3506497))) (node (node (lf 711652314142883974) (lf 1035911484024733720) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 98531217821735768226848774) (lf 8043699250522946633782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 9150612004428334268512) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 7674701299961603538964) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 15301640256) (lf 2886000675) (lf 2886000675)) (node (lf 62127843385361) (lf 1008926169741606970) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523817079) (lf 5534689829625983565832) (lf 8523817079) (lf 8523817079)) (node (lf 589831) (lf 8560081968405024210970) (lf 589831) (lf 589831)))) (node (node (node (lf 319495) (lf 123154631229512) (lf 1044949475108126800) (lf 319495)) (node (lf 1466419) (lf 1080963973643681836) (lf 1466419) (lf 1466419)) (node (lf 761941) (lf 981901273039798344) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 7010429357724455305228) (lf 3195163) (lf 3195163))) (node (node (lf 3288473609) (lf 128653061865496) (lf 3288473609) (lf 3288473609)) (node (lf 96114251527134608588390430) (lf 1080987063388209196) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108608643239) (lf 8855491109851092566092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 8560289126291302236172) (lf 3490125) (lf 3490125))) (node (node (lf 12416393353) (lf 9150666008041444212760) (lf 12416393353) (lf 12416393353)) (node (lf 99740291179273090748661770) (lf 8855419040162426601526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114685671) (lf 9372063010803357253738) (lf 17114685671) (lf 17114685671)) (node (lf 3539321) (lf 792716001010778134) (lf 3539321) (lf 3539321))) (node (node (lf 1315106069256880132) (lf 17046683720) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1080987069898653840) (lf 1080990361923141690) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144050661371723958) (lf 7305586267904576503816) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 15301959780) (lf 1044926379994693664) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 79174032212100) (lf 1026937272601968724) (lf 79174032212100) (lf 79174032212100)) (node (lf 101167016476820) (lf 116553870213164) (lf 101167016476820) (lf 101167016476820)) (node (lf 1144037465621479630) (lf 1026940568519524424) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 693631310576697356) (lf 3162407) (lf 3162407))) (node (node (lf 5570224147) (lf 9371765728147973521432) (lf 5570224147) (lf 5570224147)) (node (lf 5033746499) (lf 100059853570102) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243913) (lf 9150639019429028773972) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391835) (lf 7010456383720266088468) (lf 3391835) (lf 3391835))) (node (node (lf 6241394701) (lf 12214288438) (lf 6241394701) (lf 6241394701)) (node (lf 51132727140365) (lf 4832362554) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 891789699885613068) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539327) (lf 7674611229068567592982) (lf 3539327) (lf 3539327))) (node (node (lf 1035927981531652230) (lf 131955623329876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531287650685304852) (lf 131948912115776) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958573) (lf 909801896485847048) (lf 958573) (lf 958573)) (node (lf 126453166161964) (lf 936857579513495584) (lf 126453166161964) (lf 126453166161964)))))) (node (node (node (node (node (lf 286725) (lf 100064618348598) (lf 1044957166320730144) (lf 286725)) (node (lf 90068884478223274941366282) (lf 15301640278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745045) (lf 1008918473160097856) (lf 1745045) (lf 1745045)) (node (lf 1720444884832141374) (lf 6272631650169745866760) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 221195) (lf 123154362794070) (lf 221195) (lf 221195)) (node (lf 65425170161703) (lf 128649974513708) (lf 65425170161703) (lf 65425170161703)) (node (lf 1144036915530023070) (lf 1144034160575987784) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162411) (lf 7010456379322219577356) (lf 3162411) (lf 3162411))) (node (node (lf 10403111059) (lf 1053925882802421784) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 1008906378532044854) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 1035947767908483158) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244383) (lf 747678904554356756) (lf 3244383) (lf 3244383))) (node (node (lf 2214846491) (lf 119858981978166) (lf 2214846491) (lf 2214846491)) (node (lf 14027432139) (lf 125351036977210) (lf 14027432139) (lf 14027432139)) (node (lf 16175145137) (lf 96765278027808) (lf 16175145137) (lf 16175145137)) (node (lf 123154362793995) (lf 891813891356016662) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1597575) (lf 123154631229498) (lf 891813892429758502) (lf 1597575)) (node (lf 3288719403) (lf 136354475212896) (lf 3288719403) (lf 3288719403)) (node (lf 16644735128) (lf 1026940568519524416) (lf 16644735128) (lf 16644735128)) (node (lf 3514795) (lf 828759097586614280) (lf 3514795) (lf 3514795))) (node (node (lf 385041) (lf 1117015861950873696) (lf 385041) (lf 385041)) (node (lf 7010591510958326464662) (lf 1008918473160097836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 1117024657037197384) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7010501415318493364236) (lf 3440955) (lf 3440955))) (node (node (lf 30238650343447) (lf 1053925882802536472) (lf 30238650343447) (lf 30238650343447)) (node (lf 1026937276964814980) (lf 918834384642572342) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 13355992207901063921738) (lf 9150593986731289870426) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3408231) (lf 7674593213570546450452) (lf 3408231) (lf 3408231))) (node (node (lf 999903581552459926) (lf 15435874362) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966972619) (lf 1053954470104891450) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 5682227753418909384712) (lf 2023651) (lf 2023651)) (node (lf 1080947482513244184) (lf 765696601867157530) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 10000343173) (lf 126453166161984) (lf 8560181059691454447664) (lf 10000343173)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 1144050653250650176) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293455) (lf 8560199052099731406856) (lf 3293455) (lf 3293455))) (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957843482) (lf 125351037157420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789605) (lf 8855419052257054507084) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 8560081960708442816524) (lf 3260743) (lf 3260743))) (node (node (lf 18143619768341) (lf 8486484142194890063896) (lf 18143619768341) (lf 18143619768341)) (node (lf 1035941177349128326) (lf 8043735279319965663286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 9372063005305799114848) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 8191246162823429537812) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 17046683712) (lf 12013838499) (lf 12013838499)) (node (lf 101553901350691461298454544) (lf 1117012562409111610) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800663) (lf 6493920521460625080328) (lf 8523800663) (lf 8523800663)) (node (lf 13691347020) (lf 8191210137324945391642) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1630343) (lf 112159246434380) (lf 8560226103384309628990) (lf 1630343)) (node (lf 12282388643) (lf 112155286781996) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 1080980466318344264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391773) (lf 8559955859918876213260) (lf 3391773) (lf 3391773))) (node (node (lf 9731940489) (lf 83567715909656) (lf 9731940489) (lf 9731940489)) (node (lf 139650796011694) (lf 1117018059967332396) (lf 139650796011694) (lf 139650796011694)) (node (lf 15504007367) (lf 9372062994310682837068) (lf 15504007367) (lf 15504007367)) (node (lf 3375445) (lf 6493929535256949604372) (lf 3375445) (lf 3375445))) (node (node (lf 85232590957989897410068490) (lf 13690830892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 129206375243971) (lf 8486529194683838267446) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114652879) (lf 74775045341192) (lf 17114652879) (lf 17114652879)) (node (lf 3416479) (lf 999881586956828694) (lf 3416479) (lf 3416479))) (node (node (lf 56628003266595) (lf 126457528238156) (lf 56628003266595) (lf 56628003266595)) (node (lf 5839151171) (lf 1117024657037197370) (lf 5839151171) (lf 5839151171)) (node (lf 206716307144808) (lf 693629111553441800) (lf 206716307144808) (lf 206716307144808)) (node (lf 16107233392) (lf 855780690384781344) (lf 16107233392) (lf 16107233392))))) (node (node (node (node (lf 548875) (lf 100064618528822) (lf 8560054952304818077732) (lf 548875)) (node (lf 128654538793098) (lf 16643981398) (lf 128654538793098) (lf 128654538793098)) (node (lf 52232641372183) (lf 1144026463994478656) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783935) (lf 8560027915313891016712) (lf 17114783935) (lf 17114783935))) (node (node (lf 1269899) (lf 139647037456470) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 112155286896684) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348688) (lf 1035953265466703944) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 747674506507845644) (lf 3457325) (lf 3457325))) (node (node (lf 14161240211) (lf 981868287690801176) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 1116992771199549494) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803303) (lf 1117015860944044118) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375457) (lf 855765297221861396) (lf 3375457) (lf 3375457))) (node (node (lf 2080595991) (lf 128655075131446) (lf 2080595991) (lf 2080595991)) (node (lf 1695823) (lf 116553870278714) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 127551201411104) (lf 974965) (lf 974965)) (node (lf 819738704393715736) (lf 1044936278686892054) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1335443) (lf 131950724382778) (lf 1044936279760633894) (lf 1335443)) (node (lf 4228243499) (lf 131956697071716) (lf 4228243499) (lf 4228243499)) (node (lf 51133398212635) (lf 1117015860944044096) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 891813890416492552) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 1053967666459263076) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 1117004865827602476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 8265096220299510841420) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7674593209172499939340) (lf 3277119) (lf 3277119))) (node (node (lf 84023517438318590189256710) (lf 918817892639277080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56629748359235) (lf 1008906378532159542) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442795) (lf 9150621008329054142554) (lf 15772442795) (lf 15772442795)) (node (lf 3359083) (lf 7305703368091958116372) (lf 3359083) (lf 3359083))) (node (node (lf 53330676293657) (lf 17046683706) (lf 53330676293657) (lf 53330676293657)) (node (lf 1827023) (lf 1008922871206674490) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763)) (node (lf 12214919222) (lf 909811792090497050) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 11074117765) (lf 139647305891904) (lf 1044939579503476798) (lf 11074117765)) (node (lf 11216124835161333678096) (lf 918834384642424876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6241869909) (lf 1008918473160097864) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 5682263784414951669772) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 112160387203096) (lf 1695919) (lf 1695919)) (node (lf 35738356244527) (lf 139646433148972) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 9150593979034708475980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 999900281742016524) (lf 3457353) (lf 3457353))) (node (node (lf 1261025489527668744) (lf 9150593950447406153752) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 57729796874249) (lf 9371900852629469298742) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175161551) (lf 9371999957110039068772) (lf 16175161551) (lf 16175161551)) (node (lf 3252619) (lf 8191291198819703324692) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 14630469704) (lf 15235080355) (lf 15235080355)) (node (lf 123709085556881) (lf 1117015860944044090) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 7453151213295266594824) (lf 7986667575) (lf 7986667575)) (node (lf 704523) (lf 101166075904032) (lf 704523) (lf 704523)))) (node (node (node (lf 79791760533807327459983364) (lf 1026932874555457612) (lf 8560289160376162697290) (lf 79791760533807327459983364)) (node (lf 1466533) (lf 125351036928044) (lf 1466533) (lf 1466533)) (node (lf 105785658228184424395685918) (lf 123151745466440) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 6124994649384040972300) (lf 3178785) (lf 3178785))) (node (node (lf 14026940553) (lf 1080947480969183256) (lf 14026940553) (lf 14026940553)) (node (lf 1144019320927797406) (lf 1117019159478976556) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15503777959) (lf 8855419056655101018196) (lf 15503777959) (lf 15503777959)) (node (lf 3490133) (lf 8191029990041315360788) (lf 3490133) (lf 3490133))) (node (node (lf 119857170497674) (lf 15033172012) (lf 119857170497674) (lf 119857170497674)) (node (lf 129207314768067) (lf 9371972910223507357750) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080992568866095278) (lf 76973665943564) (lf 1080992568866095278) (lf 1080992568866095278)) (node (lf 3539325) (lf 7674584207470803320854) (lf 3539325) (lf 3539325))) (node (node (lf 10847144912192639614982) (lf 139651667968076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295916691) (lf 116553870278720) (lf 14295916691) (lf 14295916691)) (node (lf 136905708339384) (lf 8559982879317617229832) (lf 136905708339384) (lf 136905708339384)) (node (lf 17046790270) (lf 108863999754272) (lf 17046790270) (lf 17046790270))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 891813892295540772) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 126458467762266) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 1053958868151468096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 7010510420318724866056) (lf 3187075) (lf 3187075))) (node (node (lf 42334217707533) (lf 1117012563684425818) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107859607) (lf 125351037042732) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321425) (lf 1144039658134208584) (lf 15101321425) (lf 15101321425)) (node (lf 3260721) (lf 855760899175350284) (lf 3260721) (lf 3260721))) (node (node (lf 10182981044251920580612) (lf 1143997876692058136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15369674957) (lf 100061330014262) (lf 15369674957) (lf 15369674957)) (node (lf 131957033582820) (lf 1080990361923141718) (lf 131957033582820) (lf 131957033582820)) (node (lf 3514795) (lf 1044916484389994516) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 524346) (lf 6375596055) (lf 6375596055)) (node (lf 5302214727) (lf 126450682888250) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 792727000757698602) (lf 974931) (lf 974931)) (node (lf 83571944112152) (lf 8191246163922941165590) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1089541) (lf 4832362507) (lf 7453277332776530870314) (lf 1089541)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357961290) (lf 1117018059967332416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 1044936277747367944) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 136901614297241) (lf 1026937269984591916) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 8855392030659290234956) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 828755799320117260) (lf 3408193) (lf 3408193))) (node (node (lf 100615985504407) (lf 9150539907251877609496) (lf 100615985504407) (lf 100615985504407)) (node (lf 98530627489893313900199942) (lf 1116992771199664182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194667) (lf 9372026973210245202010) (lf 7584194667) (lf 7584194667)) (node (lf 3285391) (lf 891813891221798932) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 704576) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192781) (lf 131948912230458) (lf 62128917192781) (lf 62128917192781)) (node (lf 958565) (lf 7674476113383164837896) (lf 958565) (lf 958565)) (node (lf 1138746) (lf 7010528444612839030810) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1105927) (lf 9060401224) (lf 1044943977549987910) (lf 1105927)) (node (lf 131953275027600) (lf 1026920777309929516) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321741) (lf 1080976068271767624) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 6272559594774731063308) (lf 3326231) (lf 3326231))) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956087) (lf 1117012562409111596) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238713586335782) (lf 9150611993433217990732) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342667) (lf 8191246158425383026700) (lf 3342667) (lf 3342667))) (node (node (lf 12416393367) (lf 8634112137980363456536) (lf 12416393367) (lf 12416393367)) (node (lf 58829174317131) (lf 1116992771199778870) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175128751) (lf 9371999958209550696550) (lf 16175128751) (lf 16175128751)) (node (lf 3449251) (lf 828747003898052630) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 15704342600) (lf 1351717) (lf 1351717)) (node (lf 1008921229322190992) (lf 1080989262411497530) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783975) (lf 675614713043927048) (lf 17114783975) (lf 17114783975)) (node (lf 15033491552) (lf 101166210138144) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 84122371432581) (lf 1144026464867303500) (lf 84122371432581) (lf 84122371432581)) (node (lf 1515669) (lf 139646432919596) (lf 1515669) (lf 1515669)) (node (lf 140202833862815) (lf 136347495612488) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 7674521151578461880332) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 819738699897421848) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047604256) (lf 1117024657037197356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500755045) (lf 8634103163766457532500) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 6125012668180596998164) (lf 3424599) (lf 3424599))) (node (node (lf 6241394715) (lf 16107044908) (lf 6241394715) (lf 6241394715)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 792710508485935116) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 8191102048734865047574) (lf 3441023) (lf 3441023))) (node (node (lf 819750800901554310) (lf 125358553464916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1744981) (lf 125351037042752) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 101164196823048) (lf 1007675) (lf 1007675)) (node (lf 119856096297004) (lf 127555697704992) (lf 119856096297004) (lf 119856096297004))))) (node (node (node (node (lf 1335429) (lf 9060286522) (lf 828755801064947750) (lf 1335429)) (node (lf 11068532859376786292772) (lf 125359358771296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16711950489) (lf 123151745466432) (lf 16711950489) (lf 16711950489)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 918813498284261508) (lf 1035951068926492768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015642742935) (lf 136347495497772) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 1144040757645852744) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 999876089398689804) (lf 3424567) (lf 3424567))) (node (node (lf 14295441557) (lf 981868287690866712) (lf 14295441557) (lf 14295441557)) (node (lf 125358554316994) (lf 1035927976698970166) (lf 125358554316994) (lf 125358554316994)) (node (lf 1925227) (lf 1117024657037197398) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 7674584206371291693076) (lf 3424613) (lf 3424613))) (node (node (lf 14966579355) (lf 704570) (lf 14966579355) (lf 14966579355)) (node (lf 14027448519) (lf 954875276826345530) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 999903578733396030) (lf 811091) (lf 811091)) (node (lf 1026904286984699928) (lf 8560226081394077073430) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1409392645) (lf 119856096297024) (lf 7453340383171314171946) (lf 1409392645)) (node (lf 1433771) (lf 136355146301546) (lf 1433771) (lf 1433771)) (node (lf 122610245001371) (lf 1144040757645852736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 8560145008904202862600) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 1117021359777448042) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 1117009263874179116) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604255219359170596) (lf 1035940071327055948) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522881) (lf 8560054939110678544396) (lf 3522881) (lf 3522881))) (node (node (lf 819738705199775878) (lf 1053925882802651160) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 98531217821735768159698950) (lf 8265060179407863906358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 9371972933313251541088) (lf 7584194661) (lf 7584194661)) (node (lf 3506545) (lf 8191210134026410508308) (lf 3506545) (lf 3506545))) (node (node (lf 3422871587) (lf 15435874368) (lf 3422871587) (lf 3422871587)) (node (lf 62128917192721) (lf 1026940568519524410) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 5682263782215928414216) (lf 8121147495) (lf 8121147495)) (node (lf 1105992) (lf 891813891624452122) (lf 1105992) (lf 1105992)))) (node (node (node (lf 581639) (lf 131950724382792) (lf 7674737351848366751806) (lf 581639)) (node (lf 3959873587) (lf 1116992771199516716) (lf 3959873587) (lf 3959873587)) (node (lf 761933) (lf 1008922871206674504) (lf 761933) (lf 761933)) (node (lf 3244315) (lf 7305577262904345001996) (lf 3244315) (lf 3244315))) (node (node (lf 5435957257) (lf 131951596797976) (lf 5435957257) (lf 5435957257)) (node (lf 96114251522628260181950494) (lf 1117015860944044076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16577798375) (lf 9150639015030982262860) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 5682272796012252938260) (lf 3178833) (lf 3178833))) (node (node (lf 828746454143238280) (lf 12214255660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 99740291233317385788735498) (lf 9371927874227233570870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772475599) (lf 9372063014101892137072) (lf 15772475599) (lf 15772475599)) (node (lf 3187075) (lf 101165136347158) (lf 3187075) (lf 3187075))) (node (node (lf 15369281699) (lf 116561923440716) (lf 15369281699) (lf 15369281699)) (node (lf 1728595) (lf 1117019159478976570) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7453160220494521352200) (lf 2039929) (lf 2039929)) (node (lf 15436144742) (lf 855777391849848864) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 83572078723204) (lf 1035944471588290644) (lf 83572078723204) (lf 83572078723204)) (node (lf 1499191) (lf 5771886636) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 1035947767908483144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 6051225687487578062860) (lf 3211559) (lf 3211559))) (node (node (lf 10134659219) (lf 83567179153432) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 100060390441014) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 9150666041026793046100) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 7305604288900155785236) (lf 3440987) (lf 3440987))) (node (node (lf 1279072873855795220) (lf 12214337590) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 59928820162573) (lf 116553870213178) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657386792527921232) (lf 936830094205911060) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 83571943604235) (lf 8560054944608236683286) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531287651155091476) (lf 136347495497792) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 893021) (lf 936823494652723208) (lf 893021) (lf 893021)) (node (lf 128652189450284) (lf 999907975236206624) (lf 128652189450284) (lf 128652189450284)))))) (node (node (node (node (node (lf 548869) (lf 100064618414134) (lf 828753601907441700) (lf 548869)) (node (lf 90068884532267569981440010) (lf 15435874390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641470535) (lf 1053954470104891456) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902398014) (lf 6493992579054663139336) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 352267) (lf 126452897726550) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 131948912050220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 1026943867054456904) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 1116976278525132824) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 1026920777309962294) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860028488) (lf 1080983764853276758) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277151) (lf 765693303332274196) (lf 3277151) (lf 3277151))) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (node (lf 13758980237) (lf 126450682822714) (lf 13758980237) (lf 13758980237)) (node (lf 16174948529) (lf 12348989472) (lf 16174948529) (lf 16174948529)) (node (lf 10201653272) (lf 909828289865531414) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1204363) (lf 125353654517818) (lf 909828290939273254) (lf 1204363)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (node (lf 16644833432) (lf 1117012562409111616) (lf 16644833432) (lf 16644833432)) (node (lf 3547567) (lf 7674638242969750470664) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 1144037459715145824) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 1026932871938015276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 1144046255204073544) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8560027917512914272268) (lf 3473723) (lf 3473723))) (node (node (lf 47832447000599) (lf 1080947480969412632) (lf 47832447000599) (lf 47832447000599)) (node (lf 125358554316932) (lf 954863182198407222) (lf 125358554316932) (lf 125358554316932)) (node (lf 13355992207901063921706) (lf 9371954915616207143002) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3424615) (lf 8560036929110215540756) (lf 3424615) (lf 3424615))) (node (node (lf 4362346521) (lf 15704342586) (lf 4362346521) (lf 4362346521)) (node (lf 1695947) (lf 1117004865827602490) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 630578716770140168) (lf 2023635) (lf 2023635)) (node (lf 1116976279532273688) (lf 101165404782618) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 11074084997) (lf 128652189450304) (lf 891817192172601406) (lf 11074084997)) (node (lf 62126769446957) (lf 100059450884140) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410617757850) (lf 954875276826345544) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326223) (lf 8191291192222633558024) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 10201022488) (lf 1695879) (lf 1695879)) (node (lf 11585104749883086422042) (lf 128649974693932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15638241445) (lf 9150566957436944203852) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 855785093665898508) (lf 3293511) (lf 3293511))) (node (node (lf 13745439023113) (lf 9150566928849641881624) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874311) (lf 8265096208204882935862) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 9150621013826612281444) (lf 7315497005) (lf 7315497005)) (node (lf 3473779) (lf 8560181044298291658772) (lf 3473779) (lf 3473779))) (node (node (lf 15235063971) (lf 13690830920) (lf 15235063971) (lf 15235063971)) (node (lf 123709085573325) (lf 1144034160575987770) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631)) (node (lf 14228185172) (lf 8191246166121964421146) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1122313) (lf 981896878281670732) (lf 8560289153779092930622) (lf 1122313)) (node (lf 12282388627) (lf 116553870164012) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451415) (lf 1117009263874179144) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 5682272791614206427148) (lf 3440925) (lf 3440925))) (node (node (lf 11879456909) (lf 918817891967926296) (lf 11879456909) (lf 11879456909)) (node (lf 139650796011678) (lf 1144039658134208556) (lf 139650796011678) (lf 139650796011678)) (node (lf 15504007335) (lf 1080980466318360660) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 828744804740546580) (lf 3391829) (lf 3391829))) (node (node (lf 120407194820755) (lf 14227767340) (lf 120407194820755) (lf 120407194820755)) (node (lf 129207314784459) (lf 8634103147273783115830) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114652847) (lf 792708309462679560) (lf 17114652847) (lf 17114652847)) (node (lf 3441021) (lf 1044917583901622294) (lf 3441021) (lf 3441021))) (node (node (lf 56628540203047) (lf 128656551526476) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839151123) (lf 1144046255204073530) (lf 5839151123) (lf 5839151123)) (node (lf 16712130793) (lf 6125012661583527231496) (lf 16712130793) (lf 16712130793)) (node (lf 16107266160) (lf 936845484885409824) (lf 16107266160) (lf 16107266160))))) (node (node (node (node (lf 286739) (lf 981884783653765174) (lf 7010555471708161441828) (lf 286739)) (node (lf 128654337392778) (lf 17046683734) (lf 128654337392778) (lf 128654337392778)) (node (lf 65426780905495) (lf 116554004594752) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114587327) (lf 6272640657369000624136) (lf 17114587327) (lf 17114587327))) (node (node (lf 1400971) (lf 1008926172627337306) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 116553870278700) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348640) (lf 1053967664244621384) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178801) (lf 765688905285763084) (lf 3178801) (lf 3178801))) (node (node (lf 7748434236364146507923) (lf 1026904284635594776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295867587) (lf 1144014369366425654) (lf 14295867587) (lf 14295867587)) (node (lf 136905372803301) (lf 1117018059967332438) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408225) (lf 891794094777696276) (lf 3408225) (lf 3408225))) (node (node (lf 4228112411) (lf 131953610063926) (lf 4228112411) (lf 4228112411)) (node (lf 5436465227) (lf 119852807815226) (lf 5436465227) (lf 5436465227)) (node (lf 958563) (lf 127551604064288) (lf 958563) (lf 958563)) (node (lf 83572212318232) (lf 7305766419586253045782) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1597587) (lf 136348770959418) (lf 8560226090190170095654) (lf 1597587)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 1144037459110920256) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 909828288926007304) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 1080989264223535204) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 1144026463994478636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 8412670172889455689804) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 8191102043237306908684) (lf 3309887) (lf 3309887))) (node (node (lf 84023517546408279848181766) (lf 8412634115505134338072) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 47834058006599) (lf 1026920777310076982) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 9150639022727563657306) (lf 15772246187) (lf 15772246187)) (node (lf 3391851) (lf 7674638249566820237332) (lf 3391851) (lf 3391851))) (node (node (lf 87046201075363972919787536) (lf 589888) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1712209) (lf 1080980466318344250) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691)) (node (lf 12214255627) (lf 936833390257373210) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1155205) (lf 112159246352456) (lf 909835988728627270) (lf 1155205)) (node (lf 11879694480) (lf 954863182198259756) (lf 11879694480) (lf 11879694480)) (node (lf 6241869901) (lf 1026932871938015304) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 666609712812425228) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 116558433779736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823350956091) (lf 1026940568519524396) (lf 69823350956091) (lf 69823350956091)) (node (lf 56631493189671) (lf 9371954907919625748556) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 1044936278015803404) (lf 3162443) (lf 3162443))) (node (node (lf 10268893333) (lf 9371954879332323426328) (lf 10268893333) (lf 10268893333)) (node (lf 1477237857751474246) (lf 1008906378532274230) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16175161519) (lf 9150666049822886068324) (lf 16175161519) (lf 16175161519)) (node (lf 3375481) (lf 8560226080294565445652) (lf 3375481) (lf 3375481))) (node (node (lf 12013887651) (lf 15033172040) (lf 12013887651) (lf 12013887651)) (node (lf 132505178579089) (lf 1144037459110920250) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114800375) (lf 7674512142180183867400) (lf 17114800375) (lf 17114800375)) (node (lf 1138774) (lf 855774093314916384) (lf 1138774) (lf 1138774)))) (node (node (node (lf 9740205138888510980100) (lf 1053954472319729740) (lf 8560289163674697580624) (lf 9740205138888510980100)) (node (lf 1466517) (lf 128649974464556) (lf 1466517) (lf 1466517)) (node (lf 123710025195727) (lf 125351037157448) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 6272568601973985820684) (lf 3244321) (lf 3244321))) (node (node (lf 14027202705) (lf 1116976278525018136) (lf 14027202705) (lf 14027202705)) (node (lf 35738356162593) (lf 1080992560946429996) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076843046387410583718) (lf 9150566961834990714964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 8559964871516177481748) (lf 3539285) (lf 3539285))) (node (node (lf 981871590588432522) (lf 15301640236) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8043708269824413548682) (lf 8855473083357955145782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144046262452601006) (lf 76974068596748) (lf 1144046262452601006) (lf 1144046262452601006)) (node (lf 3359103) (lf 8191093041535610290198) (lf 3359103) (lf 3359103))) (node (node (lf 10847144912193109417990) (lf 14227783764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698569923) (lf 5771952192) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 738665108095631368) (lf 1040507) (lf 1040507)) (node (lf 3892674567) (lf 111063023042592) (lf 3892674567) (lf 3892674567))))) (node (node (node (node (lf 1106053) (lf 1080963975456096310) (lf 936849888569327652) (lf 1106053)) (node (lf 59926672416811) (lf 131956025983066) (lf 59926672416811) (lf 59926672416811)) (node (lf 16711950549) (lf 1117009263874179136) (lf 16711950549) (lf 16711950549)) (node (lf 3195139) (lf 7453232278088559411208) (lf 3195139) (lf 3195139))) (node (node (lf 5167751181) (lf 1026943869403299936) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669479) (lf 126450682888236) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101313232) (lf 1053968763756265544) (lf 15101313232) (lf 15101313232)) (node (lf 3309873) (lf 891789696731185164) (lf 3309873) (lf 3309873))) (node (node (lf 10268876947) (lf 918817891968155672) (lf 10268876947) (lf 10268876947)) (node (lf 14295867525) (lf 981884780365217846) (lf 14295867525) (lf 14295867525)) (node (lf 136355080093924) (lf 1080992560946430038) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539297) (lf 6272631656766815633428) (lf 3539297) (lf 3539297))) (node (node (lf 6375858207) (lf 589882) (lf 6375858207) (lf 6375858207)) (node (lf 6375989323) (lf 131948912115770) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 855780694075883568) (lf 974899) (lf 974899)) (node (lf 83568655269899) (lf 8560181045397803286550) (lf 83568655269899) (lf 83568655269899)))) (node (node (node (lf 872488965) (lf 112159514787904) (lf 8560081977201117233194) (lf 872488965)) (node (lf 1450159) (lf 136354877866086) (lf 1450159) (lf 1450159)) (node (lf 104576584825608357357961242) (lf 1144039658134208576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 7305766411889671651336) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 1144040758250029158) (lf 1302673) (lf 1302673)) (node (lf 16711622809) (lf 1035944469373550636) (lf 16711622809) (lf 16711622809)) (node (lf 59930430972003) (lf 9150539935839179931724) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440961) (lf 7010528436916257636364) (lf 3440961) (lf 3440961))) (node (node (lf 100615985488019) (lf 981868287690981400) (lf 100615985488019) (lf 100615985488019)) (node (lf 98531217785703672605851654) (lf 1144014369366540342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 9372063002007264231514) (lf 7315742821) (lf 7315742821)) (node (lf 3408241) (lf 936849887495585812) (lf 3408241) (lf 3408241))) (node (node (lf 3422855203) (lf 14630469696) (lf 3422855203) (lf 3422855203)) (node (lf 62128917192777) (lf 136347495612474) (lf 62128917192777) (lf 62128917192777)) (node (lf 958549) (lf 8190984947447971807240) (lf 958549) (lf 958549)) (node (lf 1105984) (lf 7453250302382673575962) (lf 1105984) (lf 1105984)))) (node (node (node (lf 73735) (lf 119856096297032) (lf 1044946176573243466) (lf 73735)) (node (lf 131953275027600) (lf 1035927976698888236) (lf 131953275027600) (lf 131953275027600)) (node (lf 794717) (lf 1117004865827602504) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 6493920523659648335884) (lf 3424537) (lf 3424537))) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705591) (lf 1026943867054456876) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214755541699262988326) (lf 9371972922318135263308) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391821) (lf 8560181039900245147660) (lf 3391821) (lf 3391821))) (node (node (lf 10268876937) (lf 9150638986443679940632) (lf 10268876937) (lf 10268876937)) (node (lf 58829979623499) (lf 1144014369366655030) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734799) (lf 9150666050922397696102) (lf 17114734799) (lf 17114734799)) (node (lf 3473785) (lf 738672804677025814) (lf 3473785) (lf 3473785))) (node (node (lf 1315075282931302404) (lf 16107044936) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1080978823360118928) (lf 1117018059967332410) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114783927) (lf 6493929528659879837704) (lf 17114783927) (lf 17114783927)) (node (lf 15033524320) (lf 891803990382395424) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 684626317392527492) (lf 116557292945492) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491669) (lf 4832362540) (lf 12416491669) (lf 12416491669)) (node (lf 140202699612367) (lf 139646433149000) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 8191029985643268849676) (lf 3227941) (lf 3227941))) (node (node (lf 1812127763) (lf 8412535036313332006936) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 1144046255204073516) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273498697) (lf 9150611997831264501844) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 6272586620770541846548) (lf 3490135) (lf 3490135))) (node (node (lf 1812111373) (lf 16643981356) (lf 1812111373) (lf 1812111373)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 62129722695729) (lf 101164465954828) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473791) (lf 6494019608349008805910) (lf 3473791) (lf 3473791))) (node (node (lf 1035923583015338118) (lf 126458065109076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531287651155091538) (lf 126450682888256) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1007725) (lf 855758700152094728) (lf 1007725) (lf 1007725)) (node (lf 123154631229484) (lf 936853181466918944) (lf 123154631229484) (lf 123154631229484))))) (node (node (node (node (lf 1597573) (lf 112159514787898) (lf 7453250308979743342630) (lf 1597573)) (node (lf 11068532857727317475340) (lf 126458870415456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16644833492) (lf 136347495612480) (lf 16644833492) (lf 16644833492)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935))) (node (node (lf 112159850864778) (lf 1053965467167572064) (lf 112159850864778) (lf 112159850864778)) (node (lf 135802505322663) (lf 954875276826345516) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181492323) (lf 1080992560946430024) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 1044912086343483404) (lf 3522871) (lf 3522871))) (node (node (lf 14295408773) (lf 1008889885857742872) (lf 14295408773) (lf 14295408773)) (node (lf 116561924341892) (lf 1080963973643763766) (lf 116561924341892) (lf 116561924341892)) (node (lf 59930565173291) (lf 1144046255204073558) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457381) (lf 8191093040436098662420) (lf 3457381) (lf 3457381))) (node (node (lf 12819095703) (lf 14630469690) (lf 12819095703) (lf 12819095703)) (node (lf 14966989007) (lf 981896874993221690) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 1044949471014486096) (lf 811059) (lf 811059)) (node (lf 1026904287253135384) (lf 8560289131788860375062) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 2483134469) (lf 123154631229504) (lf 855785096081817648) (lf 2483134469)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 1117021358502264896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 1144042957541720170) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 1144030862041055276) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134604257418583777316) (lf 1117004865827684428) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 819742003801809030) (lf 1116976278525362200) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 113263053914246) (lf 8412634131997808754742) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584194637) (lf 9150621011627589025888) (lf 7584194637) (lf 7584194637)) (node (lf 3539313) (lf 8560145015501272629268) (lf 3539313) (lf 3539313))) (node (node (lf 6644097059) (lf 15704342592) (lf 6644097059) (lf 6644097059)) (node (lf 101553310987325458780586000) (lf 1035947767908483130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 666607513789169672) (lf 8121147479) (lf 8121147479)) (node (lf 589835) (lf 936849887898239002) (lf 589835) (lf 589835)))) (node (node (node (lf 1122439) (lf 136348770959432) (lf 8191246185913173721150) (lf 1122439)) (node (lf 1499315) (lf 1144014369366392876) (lf 1499315) (lf 1499315)) (node (lf 1826911) (lf 1026937269984591944) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7453151215494289850380) (lf 3277083) (lf 3277083))) (node (node (lf 3288604689) (lf 136349643374616) (lf 3288604689) (lf 3288604689)) (node (lf 140200551833775) (lf 1144037459110920236) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638257863) (lf 9371999943915899535436) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 675621310113693716) (lf 3211601) (lf 3211601))) (node (node (lf 1269787) (lf 475180) (lf 1269787) (lf 1269787)) (node (lf 113813212455107) (lf 8486511180285328752694) (lf 113813212455107) (lf 113813212455107)) (node (lf 15772475567) (lf 666607519493423112) (lf 15772475567) (lf 15772475567)) (node (lf 3219847) (lf 855766396733489174) (lf 3219847) (lf 3219847))) (node (node (lf 15369281669) (lf 13690912844) (lf 15369281669) (lf 15369281669)) (node (lf 5839167571) (lf 1144040757645852730) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 7674521149379438624776) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 15435874315) (lf 936842186350477344) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 83572548509830) (lf 1035944471856726100) (lf 83572548509830) (lf 83572548509830)) (node (lf 34638307680295) (lf 123151745286188) (lf 34638307680295) (lf 34638307680295)) (node (lf 1144037465621479582) (lf 1053962166686400584) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 83567716024344) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 954863182198292534) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 9372026969911710318676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473755) (lf 7674539170375017906196) (lf 3473755) (lf 3473755))) (node (node (lf 1279072873855795212) (lf 12214403126) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12249124504285802504266) (lf 5771886650) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1657386792527921200) (lf 936830094608564244) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 1105931) (lf 828759098526138390) (lf 1105931) (lf 1105931))) (node (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 139646433034304) (lf 1745107) (lf 1745107)) (node (lf 1711434936395595868) (lf 999873890375434248) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 131950724382764) (lf 1044943972181000224) (lf 131950724382764) (lf 131950724382764)))))))
set_option maxRecDepth 524288 in
private def p33263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ce0e081e08d0f1a1c1035095811e425203cc04900f146c611e8572886710cc21690968163038c1c980b08c87190c05851af81de46b61cf80ce8c3f187c04c51ab92c2257c1678978a353021c8a951a78d8218aa39fc73f0d7e1af417b467b8cf602c2888c22b2221469622e9096a26703bc89946d18ebe1b42899c08f0462033a361c0b1226604b2320c0b10c7a19043ae874d0c561b0c03680070669468e14e82ec86eb02441ba51a180c608cc0675199831e02148cc519f890e0f128cec39f0909466e141800ea33303dc1419152a32f00dc04c5193871e015c17d9192a32b015c8c9c349066d186606d8399099a18628c7d18f0161464636e83c0a31f1904317806e8c8f191c058518d880a053c214518b80ae052409650a58912429230cc34b00ae18628c4c63d0161461e88981ea8e871d943a185a2a30b0b3c4bd518380ae00ec03546938c5e1a4a8c0c14901b2089c007517f85620aa289fc2ef0499447624483c4801f015c32987090d0607a400780052239194e02b86330ca644fa33dc67b03dd45f61678b028d5b1cd4356517b8b12094a344c7090d1108460478210a2f308dc2b9517780c2068409d46c98d621b228bac58504ad198638486608c3f187c058463f8c7e02c2852c0b1078a429431e5173a2ce0bda893c1c1224d45c6317863a84070af4101516f88960f8c2308436a20f018c883516d810e080a8b0c5b322c145ae16782f08d471d94351516981ce093a8a1c08b01ce450a8b3c7530d6d187630e86e28bc317848b2c5ff0ea21d943b146258c4a1bb2883c233220d458e1ed848ea2c316ec2f050fb8ee61bee3b286fa8d431a843b890fa8ea71d543a946458c8a02c28afc6f70e2a1de2373c7650dcd457617886298c521a82303c5c508ca181a8adc4f52121456612e82d705851dbe3b8876f21e9455e56a8467159544861d080ce8087039402146878162448434346858eba1a128aac04700f919fe3a6867e8c5f1d34317514f80b6453a8a9c059016244cc09851518ee21a8289cc6872272092a8a7c03900d518e63af8638a21f443c12550978b4617fc84b8740a29b4524303514b8b6643d48a4c5ff212e1dba88bc5a3222e1c628a1c04d013544c6043805b0376450c102867d225b1d7c343467ba26219fa31bc05b2285187e31e875d0c6d010e045804301351876058861f0c8d185633d86830c2a187431586c72259451e32080b08c3302c431e86410c2a186431586c3225b44b403751458e9a1b0a8a1c1bb03d5450617d840d067944fe0358003025544f602390a6a27718e489cc75f0d2144de048839b019d44d689980b0a25f44bc058464f8e9a193a899c64f22631d34320512f8c8642ec09546978c3a1a5a896c007066d442e045910a8c971d74325512b80b200ec06c8149225301ac886c0b1221a18aa893c23f00c60a440fa465f8e6a197a88cd1190cf544960c6812aa2471d7433d407780be01da32dc75f0cb508460e182108d831d7436051218ebe18fa0b5c08d02d5447e05b824e8ca3194439a8680a23b04ac035911b8c9644663ae862a8c931d7c32451178ee21d02106c08f041942ce04890b2a22b1874341472f8eca1cba889c68301621874322420d847608320b7c08d02dd44460dd81e882df04140b7510f81621a3c886c75d0c79442e025809aa21302dc05c82eca20f07040fa5105856617b2881c063047e07040fb47398afe188e3118738a20316ec30290ffa106177a84fc049213d4216046816e85cf16ec84242e585ce032417250c981960ba234fc3b70a0a4322313c6270d3d43f60e581cd0b6118963128758a1f71acc17950f98b7a13f42ef50f782c205f287ac5bb21c9437686e86a08c431d4c31086b705e143ce2e48333082143c60d182e921df033424150ed8e26189435d82f28c5318a435950eb8b8e181a874c6b30d331dc434c50e7891a1b9c3b2870ea1cb17bc30345e38b66178a871c12705111d163a285a28ccf199c374c7550dd11be637c87710cc51aa638087150d51438637290df8ee21be286ec7710e9d436e310869d0511436620890d78dca1bc63b886f0a1ab16c4869c02d005e12ca868c1d1047a082a867c5cd024e104a866c23b0411432e11c820aa193177c863c48d07b71d4c3aa871087a70f4c05d83daa18b16dc1ef83f6a187006c017831ea183070c10450bf80be03ac03b407d80be01f219fc065067d42f636290bb8e6a194285cc0c1018e00ca85bc5b5097e071e2ff871d0eaa1d9a0e2c1c5038e16c285ac06507460cfa859c3a506e942c62e7847aa15f162c11b90ad875a033a855c10307e51c0e3ae8702a1530e7c1ec407b80be03ac03d50a780be01ea852c75d0db9428e2e785d50a21428611b857088ff0e741a0c06505fa0d0223dc47f019611ea84fc05f01da01ea03cc05f01da01e284ec39d067d426e2ff82f10ec61d9435a509983be077401950978ee21d8284ac23d0419424e0e48208a12316cc2f084bb211f1d4438dc7650e3542362ff868d0e761da2845c5f3089e0d5c21c508989da41ca843c44b086d42162f0860521071d3c840c7710edd41fe2d985bf0bc541f62d585a709de09040fa507b8b6617042f143eb87d60fb4019507992ea14ec51d50778a82091c2c050758bea097416582c0a0e7072411c81fca0e3112c2f9846107c610d22efc5b30bbd) (ReplayFast.packedGroup 6 0x4a0e373846525031c3c246527f894e00ca93ec6e907f149ee2dd85e2a4f308ec1745277894e1294019525f88ae497a93ac3e9088149ce0cd8168a4a7113492952718ab2033a937d16705e549b68b285e2a4d711142d3861124d3066c9195267a2a2198a932c4a30991498e36c86fea4c31d4c398525f810a020c92ec1ab02fd1bf68b786fd24b71d4c2f15259873e0f440675257893a14a292ac3a70ad9494e1f08438a4a3016c3639145222a002e8a3800b03d51d0626a87290e810b7615e82dca49f0bfc1ba524d85f60d2c925c3372493469c037524780b210343b590bd02610b6611482ef05b1491611482ef0c8a1a0c16c5243a34e01b2920c23522f548fe0109084a47b06640828168a477042c0b4523981d648de02490a6a46b064c141812aa46705a40b5810d088144e610981b5227148c62028424a43b04f490e909ca45f067c09d522d81de095a915c58707b146f625891bca45310ac23e5227846e487a912c39f0905139627284e90b61488e2658340a44312cc2d8521f8b0e095a8bbc0fd22ed4876147829906130c2418385b08d0f021c11682bd0d0d194614180f522221944095521ba2960c7a1cec39d06894866064911ea23306cc8c1911903d145ee077917aa42f0e4c367521585fa4272909c061033e033a908c03700d5483e00b809aa41b006c03b4045808a429a905c237049d482611b9174a40f03341ea50ad834642b2902c5710ade480e2548532a403153406751ff846a093a8fec053063d47060cf8061238147ee017833ea3f3452c19151d7875a475a856c243215947de1d48340a3eb128c29951f3895213ba8f8c0fd0275475e30791d6a3df130c2d851ed808a01f28c3d1872221005609690bb002947ae8a88760a3d3013489551e785fa0cfa8f2c2fd063d478e0188320a3bb1b3c323862b0d9247728f0c1c503c1477e2f58424a3bb01bc0038334a3b7103409851918d9e46428ecc6ab0b45475e1218570a3ab090c17151d38c1e0b928e8c45d22b1473e14991cd833e04fa8e5c3ab068147260238076a38f183c17451c581fa04e28e1c6bd0bfd46de1d580cea273089489c8204a33319fc37051978dba0efa8cac60f04860baa8c5c4c70645462637b8746a24b192c892518784fa0b8a8c0c2fd064545662ff914d8d7a0bca8a5c303060216c28a0c1910d9d44fe035911b224944c60a49124a25703a404d42ad8bd61462152c2a50b520ab2058c0e30161187e041861ea23b016c8c3467b80b619ea880c5ef2299186611386188c2b017430a50eb830e44aa101c0870405421e1c9911c8ee308a489f476d845e46623b5c39722811da62f7914a85cf17bc1734765830e46da3b1c18723151d7e0c391808ebb0e448ca47558106465a3a6c22b22611d162fa91588e7717bc88047358bde43aa037c05700dd01ae02b806a80e3015c038406d80ae01b2039c05700e514a62f885288a4f17c429345258be2149221ac5f3086912f62da84bc83d3016c0f4409981060262102c0870409059604281648673017419c433780ba0cda1adc08906b50cd602e8334867b017419e433b80ba0cea0f6c05b03d907c602d81f083d7016c0f541ef80b607ba098c059026104b602c812c825f0164097412b80b204aa1acc08906b10fee2db83fa87fb16dc1fe43f98b6e0fe2103c087040d0d76044835c8c0717bc30142c18bea0b0221cc5f3087110de2f984368e6717cc84342c78bea0b1a162c5f505890b0e2fa82c28bcb16cc2f243f78b6e0fda302c5ef0c0918262f78608897f16d425f44b98b6a12e225dc5b509751cb63aa87448e4f1d5439346f58eaa1bd234ec7550d39195e3aa86568e3b1d5438e47158eca1d8a36bc7650dad19963b286648cef1d3433b46cf8eba4622309c75d0c251afe3ae86ce8d7b1afc35e46ab8d7e1aaa335c6bf0cd51c4e38a87128e031c5438046f78e2a1bda376c7150dd91b6e38a86da8cd31c54334472b8e761cca394c73b0e511b6639d86d88d9b1cec366471f8e761c7a30dc7710c351c8e3b8872c8e171dc439146b18d621caa384c6b10e151b8e35886e28cf31c2433c47078e6a1c1a338c7350ce1185e3af86168ceb1d7c33a45ff8eda17fa3b3c76b0bfd1d8e3b185fe8ec31d842ff474b8ed217fa3a4c7670bfd168e3a585a28e8f1d242d147418e8e168a30dc7410b45005630d80148c2f185c00a46138c260052888c05b2221449607b8059224945be2f9916e8c0f17bc30350d1811e4342865c08f2195433604790cca183023c860509d80ca42721b7c09106dd028604580a0a113018c84441f580c607d21b8c09106e10dce048837283fb018c0fe41f980c607e20fbc06303ed07ee03181fa8413023c104420b811e082a849c08f2125083e047820e8273018409c414180c2050203fc05f00fd0276045809c813f022c04f413b80c204ea0b4c08d02d105b6046816c868701941a150b5860a42d203dc04700f541ce0319072a383090c890413f80c204fa8dfc5eb057146f62578032a37703f409ec06102791a3639d868ca29f036c8a7409b8116026a31ec22901be0bbc12440b181620e4c244863d0eba19b436e81af048e0f0a1a2c065068946e60d9821b03ad1abe32986838e121aba330c6610d051b5635886d4a17f011c85f46598eba1962889d11303e146de07a8145025546d6046819d235d)) (q (ReplayFast.packedGroup 6 0x37844218dfe9f2b01940308f9f1f2a22de1a587bc908705146e847b78faa06b43db480b90161c5c06180c7090617ac999905890171e1c15b841b0e2e4dfc99a884310162052421c717266a4dfc06180c70906106c062938105d6412c42188b70b960ccc9c148b790c20b54419484390860b5445b5383911a221443b8453091a1c348408602a7030194829537f818a030c031806105d20a929bec2d50e6a4dee17888118d7a1dea402c811035a20129bcc06500c601840a4814b1dc63ba42668eeea6df21643c881ad106520ee0a4814b1dd5203644281ad10751c5e9b7880d0e2d1ece9b683228f5b4db43ce47178f0e1f543db81ad09221c5c35e87d50f6e1e1c0d682b30f5a0bcc16587b2a6ef031405a921ea1cf439c1fb536f901a173c2f6936f0a1a1e1c3de87cb1f0a4dd619987dc9f0b0194030805f1f0a38b40a48feca6e71e843c883330f294dc63c387cb024e1eb29b7c0c7016a0f649b38786a6d3018c030825f05554d9e030805f1f1238c40a48ff0901b106c15b93669017201c408880d26d2202a9b6c06500c64dae25084eea6cf031c2e780b500ca009400b85ed26d60f64828832326ce1f2c19987bca6d7173c2f6850f004a005c1915189802e008c0f050f38b924624879536988a60f7c879848d0de21c329b3c50b0fb94cce06380b526654d9600e81f48d8b18c43628349066a001c03642d983120b629b1c22722394d8630a81eaa6bf43a4179535d809201f27ecd0b906893f5e7eb83491fb1468e11f91a2a6b70e1c9acc2ff06dd4bd687e81f49a2f10c40b24d15861a16c2683d26f0bc933b637486b699cf0e9c295830d06e12ed6228845b19d92b262de85bf0b7234549ac8d0708e21844164855b176a345c56485fd25ea0fa422d8ce6a5eb165c2c984430882057c1a982c30d4e1492564c5bf0b2e16442d992f515914d662df85930b2e16f468a855b26b22ed237fc72b0dfd4d6668b816126262b229abc15f05854d5603181f70052033a37cc7510e3612e20bfc4370df205fa9a9c5bd0bbd4d4624e84b8a5534aa48fa534f89ee126c2a184b906fe1b6c39052a38992014c951534d8a8e025c9a5c74b0db20e0a9a4c49f0a494d1e16a82f2a68b013c05052038122023c901534389f21f82848c49921213dfe7bf9021050640fa9a0c5ef0be220c42a5882aa67f16cc22b926ca67b40ec767821520854cee22d811325694ce610d8eb48a5314e42945337893616d484b53358ba217b2999c58307b14cc6967848ea65f16ac26447478e8e4cb637683f6a657116493653018a8e4c02994c45f0ed13be67858ef902e63962993c091011e150c29c87f923ea1ff2992c45d08a2219a733cef71e1a0af473353239e0605cc72853218b660b5c1734e67811602347338f0ca01f08641098ebe9d4b3a9410a900ea63f024404583cb07154c76048808d08e2111277bc08f1dee4c740b981771e0d4c7677b808b011e39540b88e8ea63313c426453018122023c29d85452601438e1ab84349dbb02440468edca1af1734871501f88b6173409381130826435c1fc4f7984020d5c81e8f790506407a294c49d04020d5c2944edd87d2111a733d31905063b747a981791ccd4c6e26c85b0a633022c0468fa31dea05e473f53178e964c56311857ca62714ec10082c70a4e1a9e39586a68e731ce43a553118e964c3e38f84b89def022c047808d1d023e940bc8ef6a61b1cac293480985962022926c39524994c2e8a48604a60321bc8fa886ca1b717d497a48af915e14f429b88ba915f22b429a88ae9e1b022c04686279e1a189a144c5c105113c369808f0d02ee3a527d4c6a30d353a1686d87748c4f3a147d442898512178c313875aa3d705848f582c2a6130f641c553078c4a0fe2744c17902e23a2293ed27d0e914c1694d83f6a60716cc2ef87511df71c6c38a859909753a1677d81791d094c060b881731cb54bfe01380bd02814bf611c81c903ed4bee88d812aa5f308cc97752f78b26167420852f58a7608043b0915105814bce0e781d10b614bc604382250c894bbe0e081f6a5db016c0d98612a5d703dc36152e981120e5c36752e7845e065c8a352e581aa037c6d352e38366075a970c51d04154b7e2e18604846308c486052dd8a7a4ada96dc4f909fa13d4648476f8ede1d3a96cc4ff097e423e84785dea5af014c8fc51658b66459483d52d5848e426a969c57f0c461d5a921d243066943ee87d8436a4930e441a4924906754b462188358a59f1c4c3b352cd847e07d2965c0f501ee3932964c6170c591b0e02c86c2a58f014c01952c589564b0e2ec85b0840b08940da8213040944ee89d824aa58306640828140864f0e8c1935135830e44d409752bf833608ec17152bd88a6123438792bb8dce0ff212cc0e70139094612c80b904a14ae61eb8496a1430eb485052b7893612ea95ac3df07f14ace24792b18e261de2957c6e90ee94ab62e9850f0bd94aae332870ea55308f48604327860a0d1218ec31d003e0c9a953c0e901394a96027838725470bfc18f52a18b4a132294fc50f24c94a7613984c8a5371bb43b3529988c64a5e225848ea52b1b9c38d84b90b3a0fda948c5bb06ce4a4422052938dae1c3a948c45f0c054a3e37483f6a51b16ac264805306020c7a945c25f04f54a2607f8168a50f1ba4352528586ce1102334c6690ecd) (ReplayFast.packedGroup 6 0x3c041ca82fb100a10ac220835907fe1b4c8c5862f23063c7a3c1c0c7016a009400b83d7063e0c84284841926e50b9e1c481731cc506fe02f8dd10f42492c02f80631b8601846dd8dc7018e01546df8187092a373c3c88391068e03842f582e70666102420781bf0c3607c40418089010a36846e68dbd087a4d6a30dc05f00c6370c06280b5044e45d46e241f1830e191488a81f0837f017c6e385eb1ac2018c6e18d5f036606fc0de8dc10e321d3c26384bd0bbe22c20f8c1f104fa0ae20dec1bf037a186a173c05f1ac2018c6e180611b76357c02a878311160b9c1178283228e454c8a2801101f203ec19e84d1099e1f0a173c05f1abe0b9a3e1c5df0c361d3a3d0c05f1b7e017c6e887a100be018424a8dcf08321e440128017064613040708347072210740a18dbb1b8e031c06280210046223419987d90a121f0c1f9843b08e20824902488d80be018c6e180611b76357c02a8783111644d4173cdc905ce183c44647d9916a21f44438409081e0fec31285de8f87137413485b08f43018402f8dbb030e35840318dc31ba2357c0a680c70186015430a8785110a120c23e88a5083e0ccc204840f065e0fa444d85d50f42373c3c8834701c2177c3a8871b0f5a16c412d860f0e8637240df822f0506444a3d6c499098212a444b889f0a6e12e23d0c0c7016a15441ec414d818e02d402f84870fca1f0c30a814d1b9e37441ec83d5083e0c54999805f00c6370c0328dcb1ba6465426688a91169053624387c300ca017c0a682751c59053613a87c3029a017c13c8e088caf127429b84ba89231e9c2f190f90bca16e43d084f10a061eb20a6c7c30fca1f6402f84910e22195c0a6878702b237d23ecc7c30c2a017c9cd87d91c6a05649c647d983aa43d49cf87e90a061f649d0c4a1099143d6031805f21ea384a9cfc4cd0fb922a627e850311514e7606280b5049d4e6e3e1933300be1f949cac2751c614e2e21e9084a57b126c25c519b845e466a3e1d2bd04ea1f0a797c60f0f511f0e3f280c7016a1f0c797834b1e9e3d441ec83d5070a0e247a58e6501120e5401b80d3232a018477780631e4e161c79882270fba4de678a805526f2061c8945195818e030c7e34f2f8f861f9430a80c7018602d40328f431e8a3d1c1ec8f2f0fba3f1e2a884829e5f13f43f447c38fca4ccc7e387c30c2a465479785850a3546567a680631e4a089c06d80611dd6030c788883b030e1d7c8cd827d232a3cea3e1c4f10c2a0c543f487c30bca115486352bd8fca019495e8f371e6a0d2c9998f38a57b1854202841ea317009400b918a9f8f4af43e34ed581864a223f2c61500ca018c02f8025002e0ee43f28fc71c5a40941a690551daa3cd420284290646050c25a84c7202b40549b7c03b26dd4e0626391889f8f1f9413a80651daa3f1c787520f898e07827fec63b0c5e01aa7e3c0c300ca00847d58e5d02e605a477e4fab816a483a76ac6150fca107c06180b500ca008400b8fab1ffa0ffc0bc8ed502e202747e38387088242127d5c7e5075e031c061847d1f56030c05a80650042005c04e937f82d23a1a7d5c0b5002e026c032838b087a3a1e7438fab02ee3a5a743c17902e23a1a9b8c64b02554dbe0d991830c5a19d40ed53698b76180a89ac283045e44d2975c43d1009492e30a8426a47f06cc9b150f582b23d7e20284289bb70b3c87a4da585f60d623f2c6150fca107a40ac18d25d52016061923e8fcb0d2420280c3016a017c0108017013605a43dbc7811b7e36840b98dbc8f031e046d381771bc91e060bc81711b491c5e02f808301121e046d883871c5d185638b86150bd61ef43ea87b708361f942029385271614349b947e5883617ac7c287868f6f009400b87e506451e46032805f1ba60d1c6e546158f221edc30a8805024e4e52405d39726fd20163db88548c2b20143db879102861c5c9b780dd018e030c032806300c23d947b38f611eb2120c1c884cd0c2a203440581ea901b004c002924a901708bc3078f5e900b1edc3c8814300c2017c402936f1ba920163db8791100a049c42a480581861e44063805f100a37fc405848300be38040328df900c637c4266814300c2203427785ad0c1e0abc9b8480da6d22052402c79126d220123dbc0c30f221c5c063806500c601849c8880b09064e049cc880d1bb6049c40287b709de16b430782ae9bb70194030805f1bc60d1c6ed538180ca01841a683491f2e05247ff47b780ca1f2c3ee87b706664e049ccc06500be38041a38df88f231e1c15b8790a7030d347ff4791a702031c06280c30f224e5c9bf82eb10c2201c41982d50906412a9cbc5cf0bd91e4615b8790a72b4da4403538580c2017c9c253938a7a4cc29c8c06500be4e3c835834d1c7d4e0638b805f0bda202c9c0938f86920d1c724538d8f6e1e1a9c5c79b076e1e923f2c50f0f7a0edc3f241e7a30618ac0f386cea6d3174c1599368a713031c05a93889017031c061880aa713143c1ec480b8b9e120a38bc0c701861c5c241880aa70b3e549c28dc700c2017c9c3c1451bb14e160308f9500be37d2802c021002e04827cacf950292052c7734f959e16051c7ae48b79bbe05146e7480b901640142f588b704ea210a45bcf9500ca22da802c80b00c240147c5938382923fca802c05f1c6522de0a49005116e3ff26f0c14702923c4a421c06100be))) (q (q (ReplayFast.packedGroup 6 0x79c2f584f1004a005c1dd831f080a0c840a680b1018e02d4030861b069218741eb8eeb081a219444588890bca14fc98a87568c3b14249ba87ca8c37079c2f58427002e00941dd805f063e1014058814d08be01846dd840d0c36160c24b461b90ca031c05a805f07ae22241d98dce8777079c3d683ba87cf018c02f8e1901c237c21ddc14d01620eec458805f06ee03140308dbb1dd60d2c1c48eef1c963b7c0c583e722f63b921f3c06100be36ec069803706963bbc0318ee300aa005c0118159241e3b821ddc14d01620e64030805f06920d1c6dd8dd3081a19dc1f3805f0e06131c6e0861b00c236ec0ca8377018a02d402a83bb08da038c1278dc488db18741e143bb877611b2381c083011236841c38dcc88db017c0318dc30366186c0308dbb032a0154323870908da44743008575018e031426585708cef02c41a481e7068e017c6e985eb029a01846dd840d06ee0e6433b87d900be374c30d80611b76065406380551b7e03841e186dd0e064ba436784691b9a020c215935b1b4119de058805f069205341f3c4891b7d02c60f3814d00ca0f9c3c88f430162122478740b180ca017c6e5834d1e8e1f442f580611dd206541c980dd00c63c8c02a8025002e02c43e391470c8e19dc37187d506420ddc1e187d98aea146a3eac4b5098e3c6c01d81b303b502c6032805f1b960d347a387d1072601847748025002e3c3c0a480b106421f64263878521d63c6a058c06500c23ba402f8dcb02921f440ca80dd08be01541bb80b11cba0e1c7a0844125d20fa4315918b23063c6a058c06500c23ba402f8dcb02921f440ca839301ba015404180370c8e187c37180b107863cb42ba81f08fa3018c0328f23044e3cb42c281f08f8f031c0328083011239749ad8f408f231eb40f3477d840241d225ec2d525bd0f9e0f3814d0f5a01940618021002e3c3c1f392a702d21e421f3c06508be030c1c283891cba05cc9198efc83cf05340328025002e079c446831f070a0f9c79a8ed500ca413c22f87c71f790f9e0f38025002e223418f838500be053422f806107ce371c6ec8e2f081a3b546f484450862220a1f3c14d0732079c0128017111a0c7c1c2845f018e02d4031806100aa0d2c6af83e720ae3e348168089032a103425e83d90b0e410c3be8d6087cf357c1a581e7004a005c446831f070a0c8c0a6845f00c20f9c25e840d1daa3e1c7aa87c7888a10c43e843e7a7121f1c3f487d50bca114c1f344bd804a005c18f8385200a3b5420e844510ee222c44184bd0bc9357e02f814d00c23b9c206815d270a1e52446c14d00ca01842028f351dce103478580611dce017c6e3814902ba1e520f3c06500be079c2028dc71e6a0d2479b41e780be0534031806100aa357c1cc888d1c623e24814834b032a103482d918b202e4d9c7f8803b01b201ac31586c10c9604bc3b180090022079c19e488d829a357c02f845f069237d4244849700be01844468dd89afb1954384846c9abf0194828805f00ca38b47c28d5f1fd9358606d82270d9e1b0c315800300d522c620687ca913f1224446c40d11091c5e0dd911c8c6f08ac31b4691818a030c171463b84363ff43aa46138ede45820dfc6750d21056611381b30436187c04c83310c7619fc0f5414d837e053402f861302b2125413a8e3283e3031405a825682b305340df861303e2227c06280b500c6018402f88b1111a050c0ac84191c2637646fa8ed51bd203dc38b8227049e389238bc05f004a005c18f83770e2e018c7098e35231638240d980e100c237640c383910d860ccc88e48b1829a184c02f9394913f017c1a387ad1c611e86297820a83e3184c02f806503e238b2309c1bf029a0194031806100aa1df43d08495113e0364458815908323b546af90511f123efc814834b010a03dc82d918b202e00ec0d991830c56192c309832b0ec5357e0128017064612d406c806500c60d241a69055204a462c80a48b1911a053244fc0650f5a20167f883491fd91e863d08805111b1014802480582b23fca3d6c40511191e860328021002e1eb43d090528f5b0d243d68405100922360ac9004900b009400b831f071240140ac8ed51f8205cc76647ad8042005c82c87a1880a0564090477d8042005c0a183e5880a04820f8c275029906f627887510eae1c6c36687ad06a216c42a8855b04b6228c44f8743076612744348315112d05360a687d5037a019402f8dcb0f423d0c1a68f4701ba018477480631e46009400b8f0f02921f641f2841923160c8c0f88f1a87cb017c0328dcb00c23ba478781491e8e3cd42f580631e461e9c1f28424897b11341f3d2bb0ea10f963be8055062a1e543ce85bf0bbe1d443a7871b0de24bdc20884bd07ca0f9c01d81b32592460a3ecc025002e0c7c20c87868f4301940de8f45092a06fa3c8c06505cf3bf478781731cb906fe0a687d4837b053406380b500c601840df8349069606f47a78f271dde3d4424a878507b20f541c283891e9639941ca9195006e034c44d85871e62089c9bc41bd829a1f540df834b0692018c0308025002e0b9c24a8f371e4a17ac78880d9107606f420c918b06463c740f8c4b526dd06f66be8d7f00c63c9479b80611dd601543ca877d0f4e0ccc204840f065e177c3a781bd03e208bc79d873b1e5d0b9e0308f4d1dda3c4c6f080d90f060ddc1c282e71e92) (ReplayFast.packedGroup 6 0x20c1a4806300be37c49cc84c7273a37bc6f981b3044e086c0ec867322464bb419681ea8133477c1a4939880171c24058800b022a02641c883af00c6017c0db83e71be2385c381808906564e74708432b80be018c6f88187028603d4010832b0d8608a470a817124e6379a195c05f00c637c40a180c50186103470d832b0452471c70a432b830e03d4031805f00aa0cac89781af04fa0bbc3488e14836f009400b81b708320c7c05887090016045404c83af1f560e2a0dec6210bc906de38480b10016045404c8391028603d402f81b71bf602240de87e50772065420686c3044e4e746f941bd8fb2002c0588709022a02649cc85eb083e0ffc02f8d631aca0d1c06380c3110a2294199840d081e10242ef889b1bfe06f424141b781621c2400581150132031c0618025002e1c0c4428333081a103c204889b0c2a107c0db837707660c8445185091f8e4e420dbc7090162002c08a8099068e1c0c30a88a50bbe1d6c35e87510d460ffc44d878501c2061c1c8814301ea01544348315112e187c31d846d036e15e491f92d88c77185445285df0b66017c11782270c76184c6b388a7037b13740de461f81621c24005811501321c0c3c2814301ea015412281b7045608bc0b882c5104506de070818707220cac89781af05060bc204cc05f0132187c04c814326ee06da324d2cf092506de031805f036e05e46f841b78126017c0bc8df31bf64b941138395036e06340c98de51bee008493941b780aa05e4049808301ea017c010912f050637dc93987808133050c07a80c70186018c02f80550c921f2c0db8db31b4e36ac1bb8089072a0bec0c393771b5e037c113864d013210343688db706b21254914464980be37f4324939d1c4d19260c3805f1c860e5404480631c32050c07a805501be089c897827d05061a4471c4115801602c406380b500be009400b866f022a0c7c1b884190c92187c04e8db48c931c24324886910ca10343f2464987620ecc44288a30666152444d461f82f237f208ad39d0efe0e1c1bb866f0016050c38480b100be222c6fe8df31b4e0e449cc80e3022a06540c68dff25d6379208ac03d00be018c6f8822701ea015404c861f0c92086c08a8dee91170e1c337800b028602c407a87090186018c02f80210f2236d46d58daf0722089c326840d1b6e4e2c3c0466f870a06da336c06300be0154368861706b61474336866f037606d4701466f80c6017c70781b31c0919b60628023041519360c380df0d8518ee031805f1c52089c70e40998c9a026431f4589a2da1a24978442f84fa4afa195c66f0cda193c3678099865e04b2005cfab00162234384834b016200e40a1806301323f6c7469381036e034c7e483770c3a18ec7e94099a73a002c44687090162026406980db1d2102660db838506ee050c07a80c7016a0cac8a7862b0c961f5404c842f1d3a15d424a83d8836f031c05a8025002e0f5420c831e8133453c3168639007206dc04c432b869600e407a80551d223fa419593811f9510be1a5803901ea453c113862b0c5a18cc3248697049606dc74f8e99022a022417d92ed1d1506de07a914f0c56192c91a862d0c920d2c01c80550042008c195821502ee06dc08a8ff9219a3f820dbcfcf24e63e82005c88d0e120d2c058814300aa06dc005842f1f56015400580d9069600e407a85890c9a42ec324863102f2460c9ce8ec5022a3a8a2c4c0c7016a0f6402a800b069603d43b2923504fa05e42c486911d7d16262c486911da510be0a180f5004a005c24a84191f560c7c1e58179085e1f5491a8edb1da24904761442f81b2031405a90bb0c62460c12b8ec523163a8a0dbc88d0e120d2c0588039028636fc20c841d1f56125405880f50e12018c02a8025002e0c7c1bb83851afe36f48c581791ae635c47558eaf1d420e5417d840d0faa222c32686550bca1b4430b86c90ea20d640dc81b70ed610bc2de87429b7f018c7d593331b7b05e47584d7f81060224755488d8e122234058400b830e036407a914f044e18ac317864b22461d8c199832f0015357e1fa841e8657020c0d98d5f23060cac9644d5f8366020c06991830c56192c89192ed025a0cb405581ea913f1b9c1fb488d869222349ce80b5002e3f9c0bc809b1d81223606d834b069200e40a180f500c601ac315864b111a40bc80192350ebe419413e8690911b036c0a1803900d618b432480f5022a03d406d803900d618ac325912306920194031888d1fae05e47d58eac911b036c1a48227246a2234348827d0ebe44647e8488d86923fdc80d876303660ccc0f5488987e616c2441c1470f0d21de17b84930fd31c4c35d47d98fb202c408893848f2b10643ca47d980be02c4030811102ba1e1a3eac1950fa310340964115a3160fd408a47cb802e44aa3e3c24705ed1c0e24387028f5b453c113910c8f2305e405847098162030c03280211f564dfa381c4890fc91b36061802102d119de36687570bca1fa230ec58903e1186e041822701aa191a1ddc2830ebd079e10d8098829b10343ca40b1829a031c05a8061004a005c05883bb063e10140f3861b06920d2c7778f4f081a0f5420c879502923c5230dc05f004a005c18f840500c222c46dd41e7804a005c1dd831f080a02c40a680c7016a018402f81e708320f5430d8dbb1b7e227c6e7461b80c20d244588eea83cf)) (q (ReplayFast.packedGroup 6 0x2a9a748d08d043d1b6e04b87670db60e02656c45b08ae11746564e7988ba32da600c45d180139de0d591589ceb13d49a94e73861a12ca736c4a10a121322721c39b06e138be94d83fc9c4f0e9c2b94e25a29a1dea42cc00b10b1386e2f8849d0a6e38560e384ba9c2313f4514494b8356069c4a54e0f8b8a119c8804289824e0a22704c1a90c910f6e24783db0bbd340e2328d029c07069c6f34dff89fe14046504dfb8b76496a38ec7310e3a4d420acc0d502b137de0d58df1859635926f7c1ab1bcf0b546b24de58d520b1a6f0c5bf24d937660cd82e88fd31fa417b4dd58df64a026d9c53d1b65372e8b985e29b9314dc92b4dc18b8e0b543024dbf8ef2180a3e1c5f1093e16f43e14dbd87f236de376872083a307440e184c89b6b13e49a9416f833205ba6d9c4ff0cd31c543a885e4830319a40c04dab893613cc29e93109b47170c3014d7f87c2494c87083f69ae7119c825470da1be1c326b8d1c305e915e638986bd092615e417b476f8ede178a6b3c6ed0eb245826b2d26f20f5358e0d586489a2f17bc38a875122c12f463a885de916b06a448748b18356124c955817c9153173c30848a787be4a3c398417f88a205fa452c45d2699228e0d08140913f055490e4687831e1a1a01ec4f500791b1606e86c49137403c752489780b64b9a446c0dd2491222e0ca924685bb08b416e46518326194220ac5bf0829079e01f81e6910f064468b48858a6e4d42441c03b25c521f61ef901e840708b4101477181c2421a3b5c0df0ee1072e0e5876a836f06740db4869833a4e2a432c19f2345210e29a93489047036c972480d89e64b723f2c2d50e691f6622992b48ecb01643b2475581a61d523e5c23b21811ece2a393268f5b17d49a047a98a5a43423d3c23921251e9617f83708f3b02e405d820b00620dc23cdc3ad047a033a3cac3a923cd1e461da848c8c4b189483f4785838207d23c1c23303f519063208001001a490a3b5c28d03f11c260e081f88e0714f425c4691a4c2178a0f6c80d03d919de2d684ee8ce705248cd466f81b61872336c0e9013d18ee109863c8c3f0e9c11e852f0ad9187640693608c370eb40d1860f090115ae27f84f917a110561ef841488db1404236456993b213e44e9449193a211b62828a2e87cf06cc11781e887870fa422143b9833a4a221a8c45121ed0cb62568032865716ec87f860283e3137c1a141db8392432a0ecc05303c106de1d2843d0901053615b85ec818f15a4066856a816308cc0fb40a3836607a40ed86750cf90266027809a80ab150c25c403d8b7a126c37c85de801700f4030805f00161c24058809900c20d2402a8f6300c205e47d58e7480ab0d2c01c8061018e02d403183d907aa15d41bb87cb00aa3d647b38e690c3a4e040698f5b1eae086c113913b03cd015603087cb06964ccc0bc8e78807b002c38480b1007a05341a58495018a030c031806100aa02ac05181b7029606240c58f9f1f263dd49c082e31ede09f488c41b780c2030c0108f65032205a47a94055869600e424a806100c601540db8f591ece3d943e5861d073239a47ad808301a6089c31f8675270246e47ab41b78696125406c814b02f206dc030806300aa1f2c1c28e791cda39dc739861d073202243d68e70836f018400b92a70f0639e20a6c06100be002c04ccfab1b46018402f800b0f22375201ec00b007a02c4030805f1baa017c03080b5002e05e404d8da2807b1c240058061016204440628063004a005c011803906920d2c7ce8f731ec620ec06c878708320c8c18f918b096a0ddc7b681b3230618ac31686bf0cea05e40ec8e75273a4a947c08f9904260e5417d835b25c23dea005c00b0162220c3ec80990bd613c401e867706a1045622683e107ed026601e800b0fb21c240588111018e02d4031805f022a02640a3814d065606dc0f88df11bfa133445a88a9062a0f5424a8887081a210a0f8c025002e07c419084a1253907c62658147065606dc088806300be01542138df11bfa1f2c1c284950796369c6fd884303e20e543b581951be61b2430d432b804a005c191832b26da17a4212432b80c6017c0a6832b099a37c2195c11310f906de20b88b10c29053602f8e008133002c3848099036e105c0a641b78fb202642f4800b0e12009400b81b68133002c212800b0f4e045401e80990f3612443ac871308ae124a08ac00b022a121c2138115090e02c40a2800b0e1205360a68614822b02c40a2800b0fb21c2401280170f3604542f48417036f1ecc9b9411581620514005879b0f4e0264212409d889a0f8444f4099813200f400587090f2a0c549b9840d081e1e7428185df0eae1d3c31190810c061ea42a887a50a7a15f204cc00b0e12009400b831f0642105c3ca93730f4e1034207936d0baa1ea4020c6032106178a01ec0b1007a05140058786807b1c241a4800b0fb200f49cc85eb084d00f601e870900161f640588349016a017c00b8da7013a0d2402f9399013201049c08dee8133017c1a48da7070e37ec17d8377273217ac1c880f50132035e18a84248133022402f939d1be6038c243851b0aea0f0c36f91890cd900f605887090fb2002c04c80d7007a0d24031805f022a0ddc18a8df1273217ac9ce91891be637bc11381b70436079c2ba913a836f0d2428d9398822b00940588709007a03d400b8321096a) (q (ReplayFast.packedGroup 6 0x4eee2418444a76703349d953b984020b0289ac0b722694ede0cc813aa3ff41bc8ff53b5a6a2482a9d9c0bb049d4ec60e1820ea75f06640828138a75b066c84253ab85fe00ca9d4c2ff074e0dba9d3c4a3203e4d9a9d2c0f502594e8e1e49398a73f0c2c1b7522f855648bc1535263816e498a9cec2a702aa0aba9cdc23f03ed3ff67fe8446a733090c2b94815881a20529cacbe905962de29c8c5b30cd14e3616782f2a713128c29981c326cd4e16100821e900b20146fa5381a126111a9bfc54713d94c9e2ec934d0b614bc69789326a6f74d6c2d85379859e2bf29bac7230a4d4cce4c989ad059627128c2d333230a25f29b9c2ab26df04242d8506f817202dc174506ba0d64e3c837536d868e0d3471653678a664d862a78208a6b709841318032a4db16cc7ed926ca69b09949a6512b809e44aa9a8c0b9017615ca3e1c5b30f854d361338032a6830e7c1ea4e419bc61034720533385aa0b5c4ca47bd80161ef2996c24103ed44ee2dd913a808316ec0204d6180b63582995c45526194c9e5c482d716414c361d88492a61311946844d0187ee04541ef8d00a60b117c19551df8b5e0a9a580c2cf05aa2c02484c2cb121125267158f3302963faa49cd1df1286119c49c4941929211844a052f788ca118c500464180ba1902589cb7d05ae2c4a978c2d5059e2c32976cb8108ce2dfa975c101020616c2941c5bb250515a62b489d6a5cf06ec34352e5859e4b7a971c44f1c1d4b7629f85e0a5b316cc99552cf87de0dc21afc38b249e0d7c8594d1f8b7616fc68f52c9893a1492961c50309fe275a95dc41905714ace7ed85dea557117c3f2529b846a0baa60dc3e107be306a949c5b51b653a7624e8e9ca21b44343b0528f8b8a37ec30152838b8a171c5aa52819022181293fc2d51c4a370287dc5c508ce0f8c87d8602a4c702ec242525ba4b611342278cb6a4b733bc22c8cc6a117203461d43cd87c20f8c67443c7879a0f1c06746ff8dfe422a255c5b31bc10cb6255832ca4af3d34019524b80a60c848afc03103c137ee8af84128edf16ec3b747758c0e37ec3ba5249824e3d7270dc05323c11a461a9869095e349846e4473f8a8a14dc578462189fe091c31047378a8a16d438a87611c361cdc391857f04261cfa38ec71d0e7d16261128588a48f0d4c6e4437fa4c60dfa920c6430e0e11a2914c5c507c6119c87d90e4a43b4acc87242b5856a17b2766c5d305663b32902c3b50c913db67b685350a7614dc57151df88c6119449b473f893a149a0e3c5f1038e4d422c0c73f0b0146e61239077236f1ae417851a38a02258a23bc74b093a4c321b0c47706c211128cac3a508f9462e1d38d1506e9462637f8524a2f301948db517580620fca84bd29306fd3a762e6909699a33a7466851738b6a386a8b6c24125e933b667683fca2b702ec241514d8be214ec3b3513b8bc6420c30246b98c461ae237ec5bf0df944d606583d49dfb1dcc77e5113848e26da39cc2470e71443686f8436a1ff4a0c8624efd8b8a3bf239ec7130e7943de1da83b118c943d622f90e1859222a2867c3e308c2433a868c2470afd432e12389b8a18f17bc2f88d5aa1270e941b850878be21c5282cc45f0c21415e86385e2a0a7414c2a385391571414e659853b153d40be1f08732a03f0074018831ea037165476a501589424b0a807cc4708aa3172698c5f11a61401680285390a762a92802cccb0a8e2b625a4c5c10b7a2d227fec3a509053fa60458091016603049844fe787be3b526bfc44d1afd074628c81d09fc30f3c1c54dd5889637527edc5bb0b8216f45b94dd5a2de11846ea4fd7893e149a7e9c5b324d93f2e05d847c9f93129c0e94fc78bc617042df8b149f8324f41ab892c9f5717cc2f88d2e9f3f0c543d24cdf99be14e429d8aae99bf2bcc2a38cde95df2bbc29c853b0a6a2aaa7b7cf6f0a7614d457a4f9d9f3a14e429d8aac9f3b2bc42a38cdc9f334b4c8b04f9389de3e1e1d5833e9f0b370416a937a9f0314942c986049a6317bc2f98d309ef717cc7894f758e2a1ad417b4f6f9ab215045784cdb87622292577cf6f19b6151c5774f7385fe0dca7b7c53f0a822aa26a4cd4909fe14146474d499a92140c64f4f6d9eda150429e8ae09edb35242a28aee9ecb16f42f048b188ae22c2681c4631a053d5604b8e97834e3a5a7a9c1a71ffd3d362ec8f49895a16c27a2c46708c634327a1c45708a234927a0c7531ce93cee16a9100980b3cec602844f18453cee225845518053cc628189ae8bc316cc2f04d0b88ce342a787c5371e1d3cbe22e84571999332622b8cc8999f115c22e8c0499931174664473188ae117466747278e621c9c26a4f2d85aa426a675c45108ae33aa310c6210bbd3c9e29b908f26a13c962a287149e472214390d32d0e413c7e1f083df1a113c762a18ed49e37014c1914f1387c23b52787c53b1501389e7748e269e0310347314efd88ca180a776c49b0b7a456a775c4c9063249fa774c2370b153b9e8bc858a9dc306b43244edf8bb20aaa76dc2b508413b562db93048d231a446e44ed38796125a766c50d0bd93b0e1d383709d8301340504d1586163452758c74b0e564d22757c15f08853a7629b8e9c9d5b025c1c04eab81de093a752c097043d3a8e1228ea1875e162a74fc3a7019d334666885450a862aa2668cae10a8e334274ec53b0a72) (ReplayFast.packedGroup 6 0x3b740138019024110d61ab8539231210d2746c0c1017a024404693ba8d63114c048808b07160ebc873468b8432085478c421d843a08049ba868a8a0f00dc2838f810d6218d2745c54125a90e0e04b83829d0f454483a4e079fd605247c14daf828e3cca13bc7eb290e09da3e7d3231de51ec67458fa102ee3c0a13bc7b50f9e1ec43dc80bf017a0b2c1718daf04ee3c326d7c0bf017a0b8c3dc87b1059602cc127889b0f5535ce06080bd1dba105c23e47cf89e24e5c2f6948d017a030424280bf05d61ee43d887ed0f6a1f4c3e782cb1ae522fe22b85f503563dd2418c831040222fa449c8210402224a6d6c1771d190b9e74382e69b5336b47038da9042636ba703c2150432381a6b1c4571ac5226e045808f113519de2d48676a91b024404685a7088d522e27882b3272d521e2e99486a9131014191548789e24412a42c7e30f5608043da4e1f8ffe22ec100882c9c0b02fc05e82e29b5b36b4702821b1c3d520e05f80bd05d152063f087db09ee1f021cec327073a0e2aa3fc5f10a72117438a4f498baa3d229c1d3831eb951f628185bf1e4d2eb622b845b175951ee01783ef28f3111c77284409827115c609547788a2116c5d5547588a2115c5dd4d2788ae349aa39c45708a2308aa38c08f012247d2a37c5f10a6a3f4a940c2cf25024e328b8c4570e291d568b88754a8db0d4c675546b88be4a128d3d1a727f951a68b38e74a22f445c25c5467844e07aa937c49b2621253e1678768838f14dc0e349418b8249ba49cc9391282253aa32c5d9055d518e2e385ef05ae4c2aa30c3a70f49517e15992ac887740b47c6828320990c2e185843b06e9517615382ab033e4dcc09d43b9888e0ee4220545ba52a2f428f1c01d23c5012e02580a083af094482141bf81b608940da803b042609240df81d6a8b3015c06d82250c851a4e3499182a8af0fa4a0d4dfb8b8a37ec8725453809a4a9a86cd0c507be4362871c2d704ba0b027d3c3e321c53a0ea298fa71d0519d633e867503ad515607f81030885514e0bc8e829cff05e40b88e7ea8a3411c2669022a3bf08bc0f74c3d8b4e477a5c3cc3d170e0b5c58e4f8181a601ba2c7c0c70ada0eb4308458d8be214d42c6872b0a4a3e042c791488b1b1ddc3a5858d0c09457683a82cb22b9513e4089346a89b16dc22d87149deb3bd472951f38ade47cc2b84ef59dea05cc7824e839d2605c47414fa782ee3e9a27cc4f9145e29042798a3689f3513451684f91451513627a84ff14694d0e9a187e6a89700ec036544983f607dc14b90fca88f4bcc1045445874a10f49ac54439e9e0d247a35441874a4d62a1fc4e103ed3d467a8840d1e8d1a4e3498248a87b136c2d8543b806e01b2a1cc5410a7a2a52594c5c10b7e2ca2a1bc0b701960f5aa1ac109028150ce1cd87a4a8630d4c220542f812e23baa16c1692853006ca14542b84ba0b0a772c19d02d1375e0d0813e9b8b3b946eb8dc4a85300bc1905427a04a0a0c82354258942142c2645423839208e40fa53b7820a4eda906c13f027a02dc9065421a4a20cdca0fc00d00264472a0ec2ff2125506e1b38446a83311c42215417848207eaa0ac45b1fa54a5e2309296a827115c998541182260ff2a07c2b32607174c2f64d6787be359c1fc4e158b6a4c0c2c985911c2950362dd85ef1fa5502e2de86029d473a8c2495409a6ce0e149d3540788a21c52331c25d08ae4974165866322a20b0a334c5b308ba19a2a02c0532755500e3548436a1c31c5499886b508be438417944778b6a11da704c5f51c1150069fa927a8cdf089c337518f80ae463a9ffd0fd03f146b6076805f034646b29fec39505f60cd28edc19523b53b960a581491dc91b2e37386caa0b30b2482c53838bd63d9a742c5c51d0a181a719cf8b270638ca9fdc52f06e11e4622a8790a2df05848b7516390aa119443050f9a2c643e29fcc147028a38029fbc45b0bc14c1e98385de850f09741658286a7eb1d4437390c4a7e7019403180610bb24f242d682aea74b08f49c9d2f304154b26276932c85bb063c16e5243828a490a675c5372591079e22d8cea81ab03540f3500b8bde402a5f1c5ef17c5056602e8158886717cc21952b18b6a4e4a897c059225d49160c49244a487061c9d246c582921b141a490bb0ec6004400192429e4b16d4792448d891a4ac48724e2f8b6e38ba77dc5b51df54fc62278748a7df01448618120a7db069c33353eb848622a29f4c45921894f9e028831ea7cb11d424b53e38c1e125a937d26f0bbd4f8612382f4a4e3155c93852dd89f24b72333c45107c2044c1fc866706a14f7e2388496a7bb06ac22b848ea7b7118c39a53d9817202ec2b753d7811a024422350ff88a643fa9eac397086236929e9c13305554f462d385a9021d4f3e26484a5063d3dee2268f7a9baf052c0a28dd6a79b13ac2d84025802e009418f48f1859e23c29d3c4a325464e9a9e5c1a305d1403e807845308b231329e4c5d909dd4f1e22a84aaa78b13344e953099e8a4c246925395a72a31129c3c25f25893e5614c85b0843b080410e4dc79f2a37d49c38dc6a7870ccc690533984260bc25f1c5f50be22f8a805c5f30bea2f1a5d2c5470a762e92603c5470a76301a804d0312672402244dc89b20663adc10d900aa75702449d54a4785aa0b3c52353c1859e0b0a9dfc0b3017e093a9dec4fd1471))))) (q (q (q (ReplayFast.packedGroup 6 0xd543b2834b068e377a3b2c6490a9247dc1aa878b0692378a324c6150a9a3ba4005854b03421e24067444b801615342c5854923ee0d5430a878b069238042a5844b1c7a42b40d180e722121ac46dc85d30bda192402881791ba5112e2a491f706aa1e2c1a4858b1dd21d941418e1d089638d23b2c54923ee0d543c583491c6a162c2a491f706aa002c2a68ee90c2a1e2c1a48e01030e03841c8805d0a96112c70e822f0f2637b40ce86b1019e039c6dc8649010601448a38dd30c9e1d923c9c22f010a1db4199867a8f173ba42c5824f0b16416c2a690030a9602dc07386b11db2192402881791e9d1e2693182c509051da60ad807e86ab0d54005854d1dd2162c2a5850720aa1ac430a80cf01ce3b5c7ff864900a205e47a346b1882e120a324c6490d1b09cc9324649863a0c8c17f838a8c2b006401594711ae60c8a283d2190b15112e00b83ff289110b620e847a86ab15342c580810a960d5490c848486ab09dc162c58b0016105c23990af01ce0b141b38ce704a90b161c5831d2552499213bc54b0397162c774854d03950956951831c8397447c2414017a5f2499400b81fd003a00c419140178ba617b40fb81cb003a47e2005c00b002d0096723834b20d1005e2a58861002e162c122802504ee202c12a4277804a005c2c5854b10c209142f4883326fa44144034255900e4df4419401784aa1254005825510aa152c43085c50796213c01280170bba15d4953845d10c220cc06280c300be0ba440e82cf1b3a38ec768910120ce150c283402584aa105c13b83cb004909de12a845f092d09562a5861510b2002c8b1409588b6117465840818f6a1ee43d582771e06025412a8081096a02fc05e8091011e023445087e10a7608042a887ed05d20b3c81e8fb5085a10c43b4425584ee13f43e040958f72020478182770fb6140c22584f504aa17cc2d994810a921d848a887b5290a02540b082c484ab14dc2a287fd0a921fea10fc6bd22d502060408edd0fa50256a4082cf0aa21fb2040c0b3017e093c35887b301021eb413b8851012a095410f8091011a1fd43f8931d10061114167932884ab20f441c8837263a21342dd92d8843f020404a88510d621ecc3d682770b6602fc05e8091011a1c543b98255043e4c74174844508be192404b835526d220c21aac08b011e3adc75982ef06a9192640f894f10e90d56045808f1d1d087e3588867012e087a166c2b125150956a38878a843f208404087ad10a209dc2d9874b0d1a1d848a887890116023c166889320ea087c40781d506a9025604a81d50102214435887b30f5a09dc2d9876122a21e24045808f0f56095441f8899104a080483a881306ab0ac480442558d62020442887b304ee13c412a81ab0f7109563d68354812b1ac404088510f5a1ecc13b85b30e2a1c3c27880950fe61fdc0d58ea109250256358808110a21eb43d982770b661d2c34684f104aa02541aacea10b661922166d4710f3109564358899104a025c9c24095835620dc3cf8ea481031ac43e98789028609dc2d980bf017a02cc3c9947104aa1f8c17192ff0ffe1e8c3da87b90f560804048808b0102023c0468247012a20248194095840240d47d98f771d6640cc1aa818d01ee025416682cb225d1ffe4408871109220b440b88bb0ffe1164422c25d0596436a3f1c0b3017e0954a3887890116023c15887e310e2387c3ff80971d691f8e3c482b1011e1ee43d187ab048e1ed410090308f4751c43f147938f4621b478685f50f2622bc22c8091011a111c1ee8ed48d631ac43e98fe9011a024404784470b5614cc42246b18d621f4a422c0c1017e4c742b7484188aa4812358c08d0122111422f844707ba3b7413b931f1d1a154442084fd10a61ac442d484190fe1ac444e482b876a124a413c2011037091c8ae47898f123c0a3e4c3e102260fe23d1c277110213fc43d4793a68609da3c5c2770a96152445985bb0f2618123c4c78b1de61e8c40d87890f6a09dc76e81a70f923bcc76e85dd017e02f4045808d02263bc415e862705d24c74211481b8f163bcc77b47c5a0f6437483a47a39dee1e7e40d879f28e2211c10087f28f3f206c3d187ab0a920804423478b90c61e7c3c587990f5a09dc2d987b30e961cac3d587c5105622444138829115920ae3e987e30a521ed2414c20110ad1e8e13b884109ea21123ccc54929011e4e13b879309ea209c16788408f2720a416788448f1751c43cf8799012202343c989650ffa1e2c3f8835702c23eb40d387f28f270244045879310de025c3d1878f10560d5c74c81a710351e8e045808d02c2080473d87a3034e211a437c81f040221ba3c9c08f011a215c40f879302c23e940d3883690af0244045808f011a025c75d8e8106ae058441547998116023c3cc88670fea025c4498e8f034e20f23cfc09101160e2c13b85dd0f3e215c281887911211e7e3e08277263e1f5c1d788630bba16cc048808f011a13f428188791156209c3cf85491c1205840d488ad1f5a14847d24879a63e0c542144863911e3b74428c45b08ba115c431931f10f1112e227844b10a24c7c42d488f88ae1144992931f111d22863f194710fb5226613b88a128e2152444c84f5113922ce13b88b909ea22ca457d203115d21b613b887109fe21b23d9d3010f662592786c277104e13fc4164f0384ee1f9c28287c09de7) (ReplayFast.packedGroup 6 0x19066d080d91cb6214472e834b0c8201cc731862b033a192c329d1311c990b666d080d91cb6060c06580c91cae08a417788fb04fa1abc32986010d061a5c16c824d0aea1e9c2b88e5509da0af472e8e4d0c82067473148fb9b42396c177822901b21e14728803b0d26084c72a81c9211241cc1058e5d099614bc9268e5e91e7508c0438e548d5f036417786af05b5214606484ed25dd190606c8183016e03241a5840d0732190436282291cc2487c72b434584fa07d2011c1c91caa0704728802900460d14276815110a239721a2c1c91caa070472880310052008c1a18e5d081a398c85681a3068a21b407848f189da0d0a45dc2251cae05441a240a5814a132ca0b4855833e0502052c0a51176395c88388551ca122ee11288e6915f08a445748b9844a22be72b80ef07424682094c27d00ce01741c880dd117218ac31786c1224604a445d8e4b03da394c14892fd1cb622bc72a41ed869613340f648bb80ce22e431586c102520d2c14a93c51ca522e61a480dd028601ca094c1430722368406e84cb069201743ae833b001a001c008806d0c56192c89188bb02aa392c20688b91cc604a436791d31cb648d41168e5311cf508c72a48bb84fa22e472582950526394c8ef8e5a9173050c09588b3830e393a457c19310e119260758648915b07d4016813c9157018c14d85b1229604241f583f2913b0af40b24189830e0624125ce4b036b0a7472d4151810e13b472e805d09c2399406880bb016e02e405981b51b4203b443c8e611c9e395c1c8857b044a084c0a8910e836b13b472e84e11cca132c06880bb00760d2c037924d0c5618cc72f8685036a1a5c72b822504260814125851d0af60bfc730838506e106d60778e61036a0e44446c4ed1cb906d672780ef1cc2034405b864b0d8200ec2658087036a3974446875d00222274055822d1cb6139c27588ab1c960524206812b1cc609f48e948ab853a0504450c10726dd227602b90eb0d9e392c0c281891c9a396c14e92c0836b03bc730803b09c639941a6884f099618ac89181b509da394a0dac1b5045607aa1a2c0ef1cc2228406880eb1b4203bc7308e4f113a394c05c88ab1cba0d140fb48ab9c9e03ac6d08149030e015c0778e6101a202ec05b83490d8a1034a258e630c6a18bc37188711cb6475c3078575233e120a1a2c03101760d12450c38f0722397c1938e5c913b021c0a4818704564464875919b04fa0e4c72d91d31cc522660a181490272392a429c40d10a5224e0c58e4e911f0e4c85248818346183c2978447090921fe72c91271ca121ee26584cd0ae21614732487980be03ac0674877831208a4367487582d23932438c087045a451a437c2270456395c8998e5490db0e843078495090521ae184909c90cf452c963403580c6460c0358e51006a07048a5803290c73964430c2951c9505460c381851c9639340a893b690b701240ad807c90b302ec91b48578426395242ac03b2499214e0a08e4a90a342b4780482d873220b4731484f81ba01ba426c0e30af60f12424c52f03b5211e14a8e58907f4d94853483d874a0c2a41cc135055120de1488e588027016c323911d0daa004c1ae4717810e1c5a419ce55257e39320adc15b1cb120c61c29432905b0e541c88e5f1cc202448d6482584fa0baa3e5c227223a48fc0dd8e510f963952410d13d1b41207e85a8e5c903b42d472f481790123962409d2fd1ca9203e0cf813f1017055472c48099c9e06147268155275d05460a88e58900f137498d480388aa151c9a547b38be21eca3ffc8eb0ffb151c49747fb8a8a150c55747f78a86239a23bc20108ed1fd67418ef88fe727fc167899a8fdb2e1c5ef82cb16e51fa65b68c3705962f623f1c7e316360b5c5c247e385aa0b3c5834765970e0b543b247e18fc2292453082d715151f865238a5f059629d23edc6b112122452358c6b111f51f4e97893948f832c6416b8b828f731ee410c82131ce11ee673582151ed51ece2f985f517811eb615e82068f470524097479f87564b24276803106891e6602983248f17115c43b46b191e223ca1fdc78b0d610b1616782d51609002e00582c5092a17b41fd8793856e10823c5c1a9034e26e23c4c5c325011ac646a81ab119119460a386508c07180c4ed46498466093a30ac15b00f10b16005854b092a0b12301c2d526f1112e5a68bb305963062209cbb916ae0b2c61043fb8016152c1cf84170d6211ec89a819d28ad0d561f18410858b169c1cf90b1090644d40ce941a856b058487d427788b62a3a10fc45708ba31320e5c5d30569005e0d687e9091d002e2c586150016152422f854b002e09dc20b82c5043e248c48c892b123624742e481ca843f152c10f8c69190a327463b83e1022a172437286f10826049ca078b36843f09141aa821f0c061dcc3bd86e70d7a04546358bf107be0bdc947814507f50d566308c590b92180c3bd86bd17da45ac5c6421f8b86318463e81150dde2fdc10f8b948397180c9578114802f152c20e81ca8017162c91c854923ee0d54324844b06960d1c6fe800b033a37ac00b840502e2373a00bc54923ee0d54324844b068e0d2c00b85e91c61005e2a491f706aa152c00581a30c92112c1a583471c72162c77480171c321334141910516e62c743b2c2cf1611002e774854d0c2a002c067854b0f111926324854923ee)) (q (ReplayFast.packedGroup 6 0x8401180cf0d02191c36a824d0cbe03cc0168e631026397c2188887057a3954105851d103b0d7417d8694902739343d687d188860dd23d6c05b0a3a14bc3b4d2e71ca91a063408e6307321a561a18e5c8d03008c1a18e5d0722398434083951cbd1a063e883cf07a2424c2a58482849b194c0828e4d031e0544729805b010a042408380110c8609341c8838f1cba397c2728326849b00bc0838109020a39340c7808500220544729805b0ca6190c013802100460e343d68e630d2a1a040168e61235e393c72b82ef049a15d43b48e5d072a397c3e884cb0c6e1e8472a47d18ada15c4295860b0b611eb61cc8e5d0ed313941a146538042009c01180d10332033c1d08e60867714741058e5482a3211c0a8422ba5c20d72008c223005a08ac00881f4853b39840768e4f1b4205241a5807280230a7472e8011045602bc0798027004609f41338769099613842ad855d0ce2399408483f11c96121473191db1116195472f86c90a5e0cec72a83470ca639823b4c22b04460a8e01681f6853b08ac01788f082a300b40fa4131853a04c2008c22b044603cc016815107420eac1d683a71cc239747318e5f0ed207f413e87a30022392c20691db053b42f49fe4011805a08ac111876903fa0424151829d1cb64e9400847a38692216c6d0476982a2159426583a71cbe0eb473183ab1cba08ac11180f3005a008c1058e55045a396c176886504fa1abe4458e4a82a308ac1118021004e00b401180cf041639541168e5b03ee054443f467383ee19c627393cc8457394c1178e5b0456395401690cc8cb3008c1d0886e8ca722e41158e528c9300c41a146418316223a31ec6011c9e061c13e80b31cae008c033814901e239641488e5b115e1aba31dc0f302d24b2a008c22d1ca900260c9862f00b206644388e550c561b0400480110d9e08bc1148e531cae19246d0863b25f904ae0c9805903320524003863d0c5618bc360864b025600443cf8e5d07221d7443884cb102518f60cc914b00da0d241a68e5d1cca138c1a140078326001c001803b0256394432a92f90d9218ee265875d111918c613381091f29185611b91208673021c109910e8047008c72e80cb23cd0c2e37183be8333038472740c381960d02011c0231ca60c2c725819f1cb608bc0618e611c9e038419c8da106920e4430e80c31cc20c2c7258e4f01c2066472680850306008c729805b033e396c11781a11cc60ce46d08349111e15d406580c9099613342b88e651152146219cc30b1c96054c3d6430b818639841c880231ca6060c72780e10616103473181a3033a396c72692cb045e0a0c042912f028605243d68da08617030c7308e4f072203843628da1016e1da472c42538732094c72e40c381863684182c6151cb1030e06192151cb9094e1cb83051cbd030e1858e5b0336393404281a31cc6067c7258253018639940118e53030603241cc840d1ac20ce2182c30503e10c2e1858e4b1c9e03640cc8e4d010a068473180231ca608bc0618e65075e016c0c180cb1ad235ac8f38e5d07321b3c34786311cae18f43b5854102ea4c5a318c0c922f50c2e03b80231ca6030c73281830192466c06d83388187030c09bc0d91c9d030e18580231ca6060c0618e5d099a0d2ca10822f1cb6094c09b911b00e5030e0118e530616060c85a8e5f0112030c1298e5b0c62392c7c3802f113e3962318c22f050619ec26591ca84a7067c72781491c95030e85a8e5f0112008c72982531cc60c2c0c180c3230601ac728800508fe132c88e9363035f08ac45640c38112008c729805b0306032c05b862b0c6218bc325865925d219c444b822b044e396c72b819f0336030c2c38e4f1c9639341ec92cb0862121c0b2915d035d0c2e05382531cc60e641858e5c84a7008c72981830342068c72582531cb50c2e1cb881c85b31e8472f42538ce6393a0adc0df1c9d04de0c1819f0336068c72592cb0fa2398a096c0db2305030e0cf819b1c9e194c72540238046030c6d08847107d030e01180c90186050c3208e588187030c0118e4f01b2015c0d08e63033e396c0c180b7019201ac319862f0d2e04b40fa942303823954728863b10e2395c1c982530b0e3982096c8470045030e01180c9018602f401d8e51038207dc0fa85d9053604dc433407186120cfa011ce4b016e008c03887a31b4201de0a48e4e804702dc00e802302b601da011ce4f1c96368406c814900e207040e48e511caa00ec035862b0c66192c34b80231cb60b6431d830a8047060c0cd8023259604b2456ce5710a308c472a483f816e032441f4339a2f6395a038c0c903ee138473292c91cba07d413e84cb030601c49ae8da106960ce47318399108e392c206833b217a04ba19cc1a10346392c16c8e4e80e3399406481f5026a392c038840d1cc6068c727815b05b101c606481f5026a392c732827d03ee132c0c1812f0caa42ec364863102b636841a58071000e0ce2185ce650616395a3d6c0b700fd1e8e0a1807e8d0b488c72e4641852a22b219dc40d06750c2e05b920885b30b646d080d91cb6060c06580c900ae190413e91071ca200eca0b81f5284601ac26584eb09da06c472a862b0c5e43f472e822d10e21a1492683991cbe398c185819d0a3a1eb472646419b4203640c186411ca200ec89f806b1c9a18ac0ce864b1cc61e8c206879f1cb9) (ReplayFast.packedGroup 6 0x82c8ed864f02ca394c0ca840d00b200448a988711caa08e4101420b82ca394c13e802d031f09040fa416582ca395c0098e4b032a07bc72e840d002203cc01182370ca6080c8a9827d031d080e016808701120b6472a416582b6004c725819503de39742068011005a02c42668e6502ca021c0448e551cbe08f43d041658026392c00881951cb207bc72e840d01e61b0c8a9814304fa46fa058d251283e0cf202dc05b0162394c0098e4b031a02140f78e5d002203cc0108027004608dc3298165019e21e40778da11c9e39840a48391102a44bc731827d045505960098e4b031a02140f78e5d00b200441c683a7075a0e843238e5f1cc6398436482fb081a1e8c19a405b9cae004c72580b11ca605941418e5b04fa016c13f41659cae016c0588e5303de39740098e4b02ca396c101882d1b421d7c72742039cae059472d815b0026392c0c6808503de397400880f30042009c0119153081a398c856886d10b603c20b2c05b02b602c472980131c96063404281ef1cba01640088021004e00b401181650c7e19143b682850da21a0c2068e551cc6080c10580cf0a3a14bc72f82fb06ba10ac931860105b60bbc727416583de39740098e4b0042009c011838d0722033c73080ed1b420eec727405b82b602c472980131c9606340f78e5d002203cc0178023019a090c11e8e5b1caa0a0c15e805b050a05941cc8395072210ac7318e5f1cc20dd42b1919c831f0a0c1718e5a82a307bc72e80131c9603cc0108027004603440cc80cf1cc20e7c1cd8e631116397a058c02d031e05440ad80b11cad05460af818f057e00b41518239047e08cc72a8e5b1cae054414242a3831e0a8a16ec39f092a11f215fc1ef1cba004c7258021004e00b4011838d07320e447318e61048246bc0fe80cf04ce03b40878da107e218f4931418f805a063c11f829d906e07d20c7c18f09c23992142c0131c96021402c82bd248a393a0c7ce5b03de39740098e4b0042009c01182410ca6063c1c68391019e398414e80ef01da393c3158e571b42192c898814904fa23ea0c7c01303de090432984e70996392c0c680851cba016400880f3005e006c0108027005a008c32286470d9e190c34186c90c5642ec0c791db1cc60eb4067829d068e0cdc17d8e5f050a180424283f1264e07d2142c2dd1092395213fc02305c508ae1418207a3a6396a0f7c3ab23f50646037800503d1063e016834482c7393c0a4800e82a309f40fc405b8cba19fc0dd828303d1004e017818f0d2a39640aa80130482394c02d823d1caa444413e8023027d016e00982411ca6016c0828e4d0486396c11e8e55057a06ec11b8e5702b605440668085002203cc017867d0cfe44b432d9147040e05941ca851d02c5063e00982411ca608f472a81bb046e395c0ad82431cb603340828e4d0212041c00884cb09ca3974142866103d5058e21583751cbd054600980b9020a393401080270322063c73190ad1cb5004e0138021004608ac06780d10026396c0a88e5300b6041472680850212041c008802f060a07bc28e83c11cbe0cec13f86810b6214b41768e5504fa06ec888867d0cfe44b43689147040e058c15f427f8046004c13f8e5a8677008c08381090026396c0f783c11cbe132c272833b1cb90f06295827f0b6107be18280270042008c11580cf01a2004c72d81511ca604240838105002200bc9cc856f0996139440385751cba399419d8e5f0fa20dc41bb83cf23a6398413e8391068e0f048cc81ee8677009c01080230456033c06880131cb6054472981051c9a00441ca833b030b0614727433b810a19ec13e880e860b009c01080230456033c06880131cb60544729805b020a39340428109020e0044017802d0c1a183c2d88e6303220a8472f83970862191432391150daa0afc10591871ca90afe28e84a910390a8629587d084ff183415082ec845708ac1d58e5c845709fc73081511ca609341158e5503760e3402d81051c9a021400880f31ad235ac1d683a71cc6397c0c884310f460bec32191470c8e447432f91450daa133c268888727fa0d741ac82bf080e14848d2427f8176004c72d80272381093612681371b4109360cc83051cc108ae0098e5b04563964149880884570e340a88e5300b6041472680850022191c36a8203871a00b41d583ad074e39747318e5f08620bec115401382a2394c02d81051c9a021400880f3005a063c329824d0cbe004c1c683ab075a0e9c3238e5d1cc6397c36a8431110e0bec15e833b06b9004e126865f0ca60414726818f02a2394c0428109020e004401680230406132c2728e5d050a3954105827f0a3a14bc7318e5f073210c40094285831e0044079802f03760af438b863702ca0e5433e842b1cbe44b41ba851d040d09fe105852d0a5e16c4223883e8407009c0108023019e093432f8653020a39340c781511ca6042408380f3005e00b434088130406397c3d6820b21663954215889c840700bc40983431cba194c0828e4d010a00440c781511ca6016c0838109004e008401180cf0d02191c36a86450d120934356865f01e600b46b482fb0ed2082c2b98e550c02182c0dd82bd05ba080c2d8868702ca0a1413f84990a7610ca3b4c05b004614741ae842b107e16c42968768907f182c24248138ca6041472680850022063c0a88e5300b600bc0838109004e))) (q (q (ReplayFast.packedGroup 6 0x2c4266834b0fbe19bc30c80218042398a030c32900b2000c729822710b636840ad802303220d241c8812b1caa023c11e80cf00c2392c098877f00ae1b3c8a3918f23ba18ac33f800500e6049c0f44131832604dc72d412b8006016419481910256396c1218131026e392c909808d030a393209bc24300460634726808d0d9a033a098c0031ca606ec043839110b636841a48059044e056c02b801100461b3c8a391dd0c5619fc03981e90286049c101412b8006394c0dd80870722216c6d0834900b2089c0ad80570022008c09586cf228e18ac33f807303d2050c14182028257216c6d0834900b2000c729822702b6004401181931c9604ac0f491230c5601cc0a1813a8257064c725827d102d000e1208002814f09ac43340038006398403180b100460204890400380c6016442d8da10046029c7328081069a033c09583ab1cba06c41d683a703fa398c72f827d03b6218c206813127fa000c3648635018904ae732888d0996216c6d0834d00b215ec1d683a71cc6397c8c991450dc21dc472740a789c2029c72e8059004607dc0d8935480b3016472b4129870a0f5a062c349109d016602c92091cc901be33c863280b3216c6d080110046020402c84cb018a394c0c492f9049a394401d81291cba0d2c03783a7075a18ac72f8e630d824ff472c840d10c2214a094c23310b604ac6d040c580b2020401184cd1cba08dc8bc405980b21f7402c80c502520184725885b1b4201dc3c341298bb2019403184f10cee01841558e5d10b6368409493771cc1031602c8137018a008c175855104ad04de42d8da100c6394c03081371c9613c400880231cb64fcc0c9919b03e322647274139828604e20f6d0fd03ed06661a5861c80b3020442d8da10046016411b8e61019e06641d583a71cba397c8c986c7222a07b4926803b1ca24be4729863710a107b6011808100b2398442d8da1074e397c1d58e5d23261b2431a86c7222a451404483ad1cc60e341a68199046e15940f68e5309d6213c42d8da10022000c01d8e51220e0704433827d05361aba0f6c85b1b42008c44b81ed104a396a0f1c60f090506d61d3823710f1064672e8e53032206d47284191844e01740cc838d0176004401183a7075a397c731808905f61e8c44986450d9e451c88a862b228a0cd4429827d032220820dac227074e397c1d68e630f4602240cc838d10b2368401d8893231d06c61d38e5f075a398c3d182fb011206c402e8199071a00440118d691ad6078c0e081c91ca23954112821311260ce432291470b1215ec3449145040a0cd419b852310a6102c203840d0e82392c15d81b483b706540cb824a82570eac095802326a90626011812b234100d60ed818904fa395c0ad8011004620dc0f88e59052a0a5c1468e4b006a18ec97d41f19cb639540468e4d057a1ed20edc14910c504ae3c18e4f01de398472c827d052a0a4414b828d1c9604ac72d415185220b8a058c0b101da36840a88e571cca0e842c18e5903b6394c1138e4f02b6004401181f1099617ac28d84c71ca206cc0f591230c56460c0a18149040704ec72541f19cca160c1568e5883b702e427081fb0ae20a5431e8e4a81630e84732802303b6054472b82271cca3964727815b0b060e8400880230bd60f6428c84950996137c7318e5d04a6062c058840d1c9607be0aa813a83b7394c12084e126a9059617e81f082a308dc8bd8e6481e708cc14e40a789c619240fb405b83164ba202cc0ef0c2900867278da100b200849bb8e5680b3016c0118059046e46ba02dc0110052006401580910102397c73283951cba137c7ec402180c6008472940599c9e368472b8013071a008c06780211ca6016402d863d092a0e34011848280b7396c1778da10026052405380af11f61e147328e5109c21a4c839885680b3393c6d080211ca6008c3078013106e0bb2010c75f077609f410340138482090c72983bb1cb5004601781ef1cba016c726810b021a00441c68399072a0e447318e5f1cc210f41ba852b0b62182c24a81b68023016c72680131c9600440798021004e008c0a88e6300b2076c10183ad019e059473091b501da393c72b8da1029219320b2ce4f03b6080c0a88e6302ca01640f78e5d0026392c00880f30036061c362820b0d85076e115805903b6394c0098e4b002203cc121823d1cb639540c98283235108ae0ad822a80b30544731805902b60594115c2371cad01660098e4b1166016472d8243045609f402c827f1cb508ae02c8e5b03de39740098e4b03b6394c0a88e63002203cc0108027004608ac10183ad10da183c856912f050a21ec0a1935d01e101660f78e5d0026392c0ed8e5300b2004407982830456080c8a3912f0c5e19fc0a1828506660f9c0c882391ca10a1600881db0cf6394a11cd1551b4108ae1158087047a3952115c1db1ca6004c72580590022451c33f823d222239520edc24103b5082e0a1807d1b41076e02d8e4d021a042c016867282cb0084013802301a20664067839f1cc1054601681651ca6082c11f834502ca394c105823f0026392c0ca81ef1cba103402d8e4d021a042c00880f3005a476c32a86c902a2454c0438089001a395472f833d0996076c0fe8531053e16c20a8c02d02a1082e0b28e53005a082c115815b1cae08cc0a8c151099607da115ce5b03de397407980131c96) (ReplayFast.packedGroup 6 0x16f431dc4f50a8a178231bc5d126d64e84120c2410f0918a680185eb1fe118760d584e2836314fc0d8461983e6074a30ac33321b1168e12e90d68b1316dc93e457f8b8a0b3c8b5881121c915be2288161221914c696985de8a5b116494a41318b6e04c2293c5b31a2d148e2a087488a4309748f544ed88b6044c31292b489d7069c83f9167271910462e283df08221bdc6df44e5893613dc26944e3a89e1f9226ac3e91c35134618e8323009e0e2a267c1611a6910ce7038e2a88630e84915442f8366086c01f8674881714dc2a28a84880f127c26a43e7a4661112110c09708ba423411043c18b6a16dc62f43bb8a8e45c21d1c533047a15c21cbc05129110a8e15187b91cdd0e3628784c886ff0aa4155823f03d90d467ea8f710292384a1a2d1bb24910cee0b081a705960d44933942a866f0d5c19b4339a4ea4fac92a43378dfe1492184c16128550c1622985b70bea35c487a933085db36148e142eb8bea09743a142db804616aca0d42d9a37a14ca15fc3910d890af624d85c90b450aee2709416855b05a40b6819d08810a8e04987b91ed2086c7bb429d803a00b4090429b805a00c480f8eeb06450a4602891f8850b17d438a427f8baa1842135d1d50c21095e5c881ad16f5094e16582d717fd09361cb92d0849713c426484f884731d242cc84b88467149c35382c08457097c9c39256843b0c241a1421987e20fbc84c421596022c52105c2cb20ea18a417a4207a6123512101c20309e613ec4e8420393a6140451441fd89ee28b20f8c4550762425c98641eb806207a611e820883c712c401141db89fe1cea0e4c02d003607820ddc5f51fa506c61da857c835f0c341b9419980a64a7a0cac2cb034e25020c9c54f2401064612f82b1023609ea0c6c1a723a106260d38d06830b16542c8845b24f906062df8a0082c7413481d82bd1f85056e927838a82a314fc76a413188b604c209bc24727c21ae42bf4131822649f2031c09100c6090474f400980123b1475382131d7904ae0ce919481e7169c2d782a8816b4d2424f8726816303240fb40af9ada35bc0c040ad889e14e41ab837f1f4d016603180588157151c36d40a98a8e025c22e8e90814b14d47eb40778402438a032c2c92275018684f90bf0b1500d60d1848280470d9c299402188b6115c67940138b5a169415340118a82127c10e400f8d621f6c16a82d711f90026004903704324042004c21b042a4032003c0e1242d001602793aa8007001c13e80131ca604ac7258005000600248838e511176239a004c00704fa004c729885b1b4200140018e5701e208940078e551cba02c40528e5f0a5e20c2003c12b1c96216c6d08e4f0292001400180d10022001c72b80f10452003c72d8e5d01620d2c03992730c56449472640078026394c002812b1c96000c0038e5b0012395445d8e51038203ca004c0071cb6004c72981c92199001e00180ef1cc2004c729812b1c96216c6d08e4f0292001405780ab01a2001c035862b00124dc2009c013000a089c1288e56802704ac725885b1b42393c0a4800301a2004c72891830c6a1b8c002822f1cb602d432c8e61044e395c05780bb004615d42c28e65069a1dc41e28e63090e078a009c005044e06ba007c0050452396c1128e55044e394c41b9088800b001442d8013000603c40108e5f001e207a010c12b1c96216c1cb8020802700d400280ad0256392c00180d110b636840778e611c9e0e4c00981491cc6394c8e9919b1cb500d600280ad0256392c00180d110b6368413e803502c6394a01ac00310b636840098e6101de393c3d380348027003c72e83931cc613b48fb400f8256392c42d8391073200847304005800a394c03080030172008c0a88e58800b04ac725885b1b4201dc030812b1c96000c05c8023001e00140ca91c71cc500160098e570256392c00180d10176216c6d080570d9e451c8948d610c5619fc002807303d60ccc342400f8256392c00180d110b63684043808501523954726842f001d004e030812b1c96000c068885b1b42393c0c3800f04fa004c04380851065004e0958e4b0006393c0c380ef1cc2034405d885b1b42015c367862b00e60d2400940618006034442d8da100ae04ac7258e5b032604c48a3864f00ca394c141806080cb019442d8da1026e00ec72881c1000604e605c81f4826f01940958e4b1cb6064c42d8da100ae000c06881310022008c0f89128826301940958e4b1cb604c472982830f5d04c647980659cb601940428e4d0022008c0b4406584fa04ac72581930006034442d8da100ae451c32780618256392c42d8da10022008c727913110e901660e088668007018472e800300b20ea44498e6280b30184009d1e71cb9000e0308e5d05fa018472e833f0026018472e80590006394c0ad83a31cbe02241a184cb00ca1f2c72d4065802601640018e53044e216c6d0815b00ae0044011911d0cf6001413e8283225204e472540138256392c0308e5d00ca016442d8da1004604c47318393072e398472f91370026393a098c0610f2a3972095c011004604c2030c01100460184056812b0263202c09d406180c2398442d8da100b2056c0018e53044e04c40cc80b082631334058412b80c2398402c80031ca6089c42d8da102b6392c09584cb016206641cc80208257392c0308e6100b2000c729885b1b42)) (q (ReplayFast.packedGroup 6 0x12e263fc44d122a32445fa8a9528721ce25e0c2cb0f0d2ee65c98b8f172e2dec29e844d122a1ce45314b73972613fc5cb41c793920f045b98bb918f632046418c7f08b613fc0e34bb988da27645b989d1089a24545dc8c9f0a6e4e425dcc3c1178227425b9c3c117722dcc6408c831963116c6304b7397722dcc64ec53d1937151454d4b7388da2dca646cb3309fe2cd2609cbfb09fe2ff25b9c3c117722dcc609844d190b24549c84c61922a36ca5e0c91517812dce4ec844d16e5304e2ad8c9a97bf17042f04bc1889a36ca5dccbb90ab632325dccc7b1922324c226891525b616f4a1c85e0972b172c3964b8789ea274a5c1cb730aa231825b9c9151e821d225afd0f718b92d5e0169174969f067c1354b4d8a2a4e5a58ed2f31633158c1044b158a7e150c64845f9835617e2584c36724d21112583c51909912c1628c92a294c311c42d5852b0881291e2e783e911520f0c93a852b0d9216c237cc5f70b3239d427a86f894531ef48de494f80e618bc369473d8d12091c8db46b98f8e1ae434441b18e7a06c248ac5f5132d17e62fc84930e7a41da484d0ed092523f65f9847117fd2286450813a91f716442cd930691e70f7c2c448f18a7a5132473c45720ad22ee1f081308cc3080433048b9893643146db87029167069c6b248af85964ce483a42f78be64fc2176c2ed05ed11562a184548c4b1894456c45b2189227e24d930e913b509c7c7489988a20a1244bc5b51b55224e22b85e0911f276451784f7146d1ac65128a3d141a276450c869513d513be2d685a90b5e45b4277423d8a6608f4a23423b84761ac2446cb8b0a062e8a445cdd7239a22a2443c4a7038213223e7c05f25151ec63d887ce90ff21fc0bb81731e2121fe00181711d3521d66a48d4b1bfe35623d8c7b102f205c473e44919d9e05e47fa446d88da4b0c2488a2c88db290423689d889cf4e84191413985fa02ec19f405f8382011c09c90a701724bbc2738875008e429c02f80b304be1764430915510d216c41f580ed0176010c837855b02b6486a43dc16117e121d602f80470382429c059813901724bbc273825f0bb22184455487181fe4e2a02dc48900b521be0b0922890db16d42db8cf68d5f16fc35748698bb2219612f917e90c70f8c60848618b62216e1f883ef006521665ba8c4305962f923c1c5ab0f05215e5208977048e270a077d22d019a03ba429c4a310a3157c1d1484f8bde17d45f4484986660b9a423cbfb0356322241fce411c9120de6d78e2a90671e9c10682a6905b0e9c9fd479b811e1e6a1c7c0852281016e1c780e100b6465a415c0b9019a4ae2412cb2d16be0ccc5a74821816e032c1ec481f9a1634f240ed07b065f420c6e041bf9b6a498405241398272429a0a2c45d189d048e22d8e78821b1a2c0014087810e48f47df8f3702e23fc2043cf371fe2021c0bc8eca810f3fc40218e31010e405c13d928b04c2043405c80b701ce082417190412072412417781be821b021c13d82630b524a2c7f8804302ba3cdc7c48145013e203c0b88fbf2476066c43490490c22003a043c04d01363fc479b80871f1248f41974087817202dc07390411fe23cdc0728e310296048c0ae8087121605c40d582ef1f7e247c824816b27be3762043c0e51fe23cdc71880e72082034405d80b70172013413690c12072021c112810d065f05c47df410d8296015c0b4802d005e0434197862b229e40a40f081f5202a07da197c1870c961b3c921832f067e414240bc087044a451a077c0ef07b120561e5858b0716039c4074813834e4a02408ce2525bd203e04c838a9017202c66a854715c9202e2a2854315591cfe39f8ae50a76352a365c5450a8625921a7d0c50d960d3a404c4f7093601523f4c5d70fcb11c430847e38e5e51b238cc3e308c243ca385c3330b921c6438584e48fbf146493247dd82c21da23edc5b50a7a0a123e8c5b5038d1cce35186fb0586168439947cb87c217d493e46a185961a843b447c988be4f72386d02f0e1a4f723d7c2cf0f5d1ee61db8d628f430b2c3d047b5859625023d7c2f322ce45823d6cf3113751e8e2288b808f43116c0b083e1280650aa3c5c0d324211e1e22b8e768f07043c196477f975a117418b845717411dc622b82848edb06ac9a34769859650aa3afd44d0e1e16dc1d88e2f092605e49a5474783564e323a1cf1527f23d9a39bc5ad06fd1c9e91d90d502d11c760d594128e2f116c60946f78796162a36dc611033609aa36acf331fd605147c1422d845e08b480e46cd99ce1102364c19b24751b1e25184c925464aa2362c7e30fd11ac62d485af27251abe2e085bb16ad1ab694185cd16f11a5623083b101591a4e9848d368d131504868452d8a8614b2343c44d0f91101e2e1840683fb13ec0fe468588a60fda1b1c36328f51a0e043945881b7036c039468188ae497233fc3951b4910c60778430836b02440da467d81de489a33dc0d3287519e62de92dc8cef16dc6f046758b6e1d1a339c26726e519be2f887368cc314dc38e426584ca3d3232fc5031c21197685a9215071504ae21e812a80d71b2431a806a82530e6c094465b887a42ca32cc5a50b5a087232ac5b5117d194e2fa8d7088ab1154a2d464fa71a459c93d464d83561e2a324c4551055191e24d93e909e636dc02a448d88ca1232322c2cb0b45190e1db93168c7b) (q (ReplayFast.packedGroup 6 0xa6a196c7bd0659345e3de937a84571ef411541938f7a064a685c7bd226d00163de800490cf1ef443340a78f7a029a675c7bd280932c63de932699371ef493b4c7d8f7a49c2631c7bd275531663de935a878f1ef41e34c518f7a4d325c1c7bd1dd52a4e3de92588f271ef485647918f7a42ba395c7bd2131033e3de80ce80671ef401943eb8f7a0faa386c7bd20f91bbe0d587c68cd7150c29e8c54838f14dc29e8c9e82fb11c494241319392274409881c702fa0f0433586ef08b6273c63f89af122a06ac87046ef8b9e155c23886110aa2115423bced307b511560cd816907e21c9a1edc47128324b3c222417d87b6317c0e3813102fa152c631853718ce0f041828c5d08ae2e0a1edc1310a96116c4cb83c1122a11541ed8c7519420f7c29b8ed487b7116c48a8c7f0e921d4c1ed44558262116c48a8c6f07be152c54a8c8f0a763b52182c4711da505f609883c102fa317c623854318ce11745c1417d8262265c1e083050cd605f21edce7508ed05f60be845b122a1d24374875308aa39d42a883da8cd7152c09844558e1a315a1edcc5127d231c2182c45b1926313c63785bf152a151c0dd417d8a8614dc62941319392275c4d783db02fa4e5c2788131132e0f04a1c845512c6091c0d5830488ab116c48a8739152505f6098879307b504c63c883db038e11c420e845502622fec4938c7308b6069c08992b50dd61bbc395866b02fa057c222835306ce33ac64f427786ce1112098c3db18b24e5c0e389970f2211542e784710c220b2420e83c1122a14f413b891b08b604c43b091510e5909de27887bd07be14f42e784710c220b249f5931d04ee29dc63e885f16222fe412e8c9884ef173c23886110592107413b891524fa3a2c08988e498b30f6c2e781c708e21844164841d132e31644938c7308b6044c95a86e505661a642d18b3298b30f6c0e3899708aa0f0422d8c5899331274100823284ef1cf413b4c659ea23bba62cc53d0b9e11c430882c9083a245462c88cb122a14f43a4869d122a26bc1598e8b0b46292a62ccbef123631360d3915888ab107448a8c9118de2484a1c84548f230f6c4cb81c7078227443c88c6518aa2c5422c8c4d17f6322448a884721c1313662a85cf08e2184420e82c918e6249c1ef93e90dd61b9438f86990b462ccca4584591e464af468547918f222a3e22d845d188d1e464e489150782274429e87490dd21e445f593e917dd1e464e881c7151e11c422f83c1122a14f43a486e90e2a1c3c3c893dd18991e469f4879118d92a3e4e481c7132e0f6c4e883c10a7a24543b0915111520b2476a83dd0b423abc161472d87ba16849ab941888ab0f7c09843db932e071c1e089d108aa0f6c652853d18ce24545fe872d1916114c38a870f0f9214f448a8c671916114c38a86b5151e2cd42eb861105922a740d593e0951f24543b0915104ba1da483a815f03fe110c16d8c7507ba3a74650472d97fa14f4633891508e2116c3ed87610e5a1ad48a885b90b2e184416482c3030a05c49f08a9c90bf11c41b38a61250a111401185a7257e1842396c7bd08e22ff429e885f122a1d243b091510e5a326459a472d922a09743b4907502be07fca0c82db07ba328424e872c90bb16fc1ef825d10ba12de76a84b70ce921762df93f50bbd0f6e5478c65038e217422f847118e616fc2368c8908a6211c1ed485d951e21742df8c7290bb11b45478c650782071c4cb89d108aa21746448453122a326c2f04bed97f60b2c4238d6490bb1ef45fd885d17da32645994bed959241ec3a886a30ed241d40af81ff28320b6c1ee8c9f093a0baa547ca8f13a213fc29e891517da317462c8c618b7e224a5f6cbed0b7e31842298c6c98c313fc29e8c8497db13fc29e891527ed2a3e0e389d109fe11544cb83c1151e2fb46308cb10b7e3162658c7bd263a11c42ef87510eb61a8c35e8bd1164e32662eb8611048631f617083c727bd2f463b482cb02ea0bca547c9d1122a116c949472187ba110222ac9d1078211546328c4718ce1174630445593a22454390900f08aa2a3c62a8ca5162a2ee676a85951fa52a3e1e089150a7a2a3c62b8c8b076a358a547c3c1201e318222acbeb17fa304c22a8bf28e4324543908c55194a2b2458a92d88e4327441e08cb10a7a0f0448a8c5708b21d24374870da7d231d2352c25f00e1115622c84550b26165439080548a5b14b45e841c7838e272231dc49b0c75071e0e38997139a26bc0b089cf0e1a11844e5463b84ba172c8ec8768838f265c0e389cd083a26bc9f688ca838f071c1e0863b18b6317c6338a8f0a8a11445c14477922a154454b8477192d18ee0e3854b122a2ee463f86a519062a440c0845b0c76154463e4c7f8a8a14dc54c46a5922a1a925dccc7b152a24543528b958a76152c64746a5889a3c4a343c1610d0e1626943942a838f27240e383c10b12265c27893970566275c48a94390b3e468c4e689af12fe091c22682cb2135167e48a8c7b17ea2a54597844d05963a2a2c4c1c707822ee42c48c7b19022fc4548853d122a116c39c4589922a0f842268c7f0b3e2fec54d85450b122ccc12e8845193e05843b486a50ab6326424d8b948b130acc22683e1122a1d2c2c4871f02224a2c0ea9173256e342e64f855b1931167e29e844d07c224543a587610e3e45440b0856f08be22a416482c30b3e) (ReplayFast.packedGroup 6 0x5fc09b873d06090ce60b086fc860b0ce437f417f828a2a546438137172a115c48a84ab18dd05160988419028a04c448d85bf1242210447288ff02fe114442f891d124a11c493a82010d2105fe48d85bf037623fa0a2c143084e05fc22e8451026e0514641830518ad05160bf84510262121c09b860110be05145fc8bf514ee2dec5f8820111fa154493a8bf706a62bc473a414582fe217c22e8451026204dc0a2845518920c146354455834e17f42df907f1b961d44122872f0aa211541e5858b09e234f222ac45d05122e2c5468c5308e208049239274828b05fc2288137028a0c1463d417f8fc6211c0988b990aee31d454e813702fe152c1f4941908e21ef42a88b350bae11520bfc131173215dc5fe81a718ea2a7409b8c8307c6217c650852918ae0f2c2ab815b01263b4c22f817e90bf152c09b445588aa1842423c7e310821bfe42381368a531bfc29448478b6a245438a875120fe39d42a88c7090831cf409b47e3922a324c63785bf1fa604dc5ca8a948f7b35bc12e8bf9093a4c4a39ec54b18fd15de0af81610fca320a19cc457139d0a26228845d1895095e0d387c6826f04c448a8257026e106c20b939705122fd45fd8bef12162fcc2da853d0352504c22f846111522fc41f48a4707860ce43648806851304c409b82890b6a105c48a8577108e322464e87bc8aef105c48a89cf0356115c2bb4579834e49222bbc53d0b6a4ac487a915885133244a1c8131026e105c64381ab04ae361c22b841b171d04de48a813705122fd45fd8bfd17de2fcc609853d18c115be08e82cc851304dc48a856f0b6a0a246528c8b0a7a06ac6dc94130f0e175c82c428988da04dc144856f04ae15e42bb884719123fd422b8511190a156c0e345778bca1d442eb81310b6a245429e8db3280e115c63c8c6d07d216fc2bb4579908224545f68b291b6e177c2f087510eb621d435186bd17a115de08e82cd04be16c40ea90908adf24546498c91190e31bc2bc81ab08ae16fc25585771b950a26213813784ae04c420c89d10b6a245409b8bfb17fa304c548413788da0a242eb89d10e7a04dc49381a70a363fd209bc5b50a7a15bc2288137125224742f293df0eae0ebc98a4289826227442da891505122fec5fe8fc70a7a36cc3a8845d0e5e36945f5847110be49d4a368bf8851327443f18b73191a0974165828909fe24a463a81a71ac11f8e4e8873d0fc636bc65247e393a21cf42da853d1b0a114409b88f5123a0b2c9ef8a63075e46e209bc1a70fc604da39ec8ff0e7a069c3f1d0a31fe9095e12b82b30fc52e3e48a87671b7e1c4c16488a908be4f744e747e384ae0ac43f18426908316d448a8b97173221046d94579922a324c6488bf5190e17940d584570eb21d6c2bc93908fc7095c098891508321f8c5fa8bfb17fa304c2da8a918a7a36cc2f284510eae2fc431193df075e15f23f1c46d0262175c4e8873d193a16d42eb856f08a2117409b8929122e24742f2847107d205f43a892750fc6249209bc1a7026e0b24308847119021ae45484137834e04dc69a47e587d250622b7c91527221c544948c750d6a069c17982c90c22117c2388c8307c615ba39ec5b5122a2e5c5cc88ff1b6606245c782c90fc9095e098873d0836105c6b589af18e616d448a82571a9221d41658787139d31ce29e8b9718e632244938d69166535266ef891511ea2cb40d390e084af245447f8b911082095c870473d8e7a35245b98db719262fd46438df7165d36de2da8bed191a304c6dc82cb1b6d352639e89151a6e16d45f68db92722210443a8d490bca1d443518db585961da40ba8d069a6f2e4c5fa8c87165e0b2c0d58d369a93115c5f9487588ae2cb2420c45717211cf609884190e7a13e45b9855b1a9221d46468c1304ba0b2c14484ff12522a740d382010417091c105473d908204c420c8c4f0b6a298c64e8d850e7a2dec5fe8fc708a21d445f8872f08e2217c93a8bf906a608046e4473d883236145318db508e22e3c59582cb0e7937860878317006536d624b83af1b6a0e1493a4db5971e2cac12e82cb23720a266528c730512249a39ecdb50e7a3292595c45116552e3e2288b8e9b0b24543a493910d3a2e644948c75166a36142d14c4f9726324c5fa8921032a2cba420c1310cd6313c20d84171ad6087c2da8997135e21046efc2cb1b7f245438a86b507f60bca420c841166536ae3d29478989f36ac236866b189e16d46dc8b290bc632143a8875b0d461af422e8b8b17d62f445924db9922a2ff46458d850f0d36de6b284ff108d369648a8da494c7298c53b8a9d149606544724db5922a2ca42ef87510eae188c6d28689172e36be4938195166536ae95d81309b4b501c5f84da1a86e125a627c915192619a46274d9d892e50dc1354d8597322ff41658b34991f071c29a8c8e962b138426c945c8cd72c543358c4e9ae74eb48428d7188ea1842420c8f5122a2cb44208b249adf0b2c3b48fa90b4535ae5c98bf5190e2cbc63789211ad30b2c0d68d61a6be168a6a4cb931a92323a420c1ad108135266488bf5165e209c54a4d3d807a3c9c64b4bed8a7a2e5c6528bed16652dce5b98b989a6f324c5fa8941165d34d65fd8d07194904de683813715391ef6a0990f50f0d1e6e3de879a90c31ef4430485b8f7a216a3c1c7bd0f050b663de82d884331ef410c429b8f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2794595c447165527962d984fd12e222944f24b3589e2019454781db003e09cc9e7423580ca239c11584f104692a3e2ee806511ce08ac0ed808109e22cd42d685a5094e4cb45ca8a8f0b160f448e082a705621092547c4f100ca239c11581db166a2e5486193e7098a0b3490c813a812b2a3c27e8094972b129c99684a30b4a16b415782352746162a11ac235049e4ecc1e88ee683b70194473822b16be076c020422b810239b40298b95005e0c041154b959cda014c25085d9010213c47c98b3518a207cc40a88610a92154c9274b8b87f6124c46a4b37856213c42648191166d2dee373871507fa414a59bc08109e22cdc0998c9a96e706ac9954b35a3fa1322473cb8b166a2d7c2dd85e311ce1d644d7871313962dec4e748e78b7613f45b98b95140e11944734b9783be06425cac4fd16e60ec44f24b378b5a2cda595c5ef138e274c4ea8b2b13992e4e04084f109920c6c64d4b918102219a5c7c8cb09fa236259bc5a5166d2e3604084f117070c445c14b8b80ca177418a841e970f43fc5034b3785562cdc1544b7b88ca4f725b9c4fd143d2d7e9de89da966f221c9cd4b358bba019473680530942176404084f1083e0c4c495c92b1f252cce09d82a8965f175c1708d70965b151c76a4b2b8a720d5c7584b278796389c40a406580ca197a592c031003e0782588c45d195d2b265648a3095fb03cc0f6481f903e348a578c3c3074a2a42564c4f51471197e32f8b870cbe274254ad42d07852a461f483b894c70fac2d84a47816e456a495c1f30f59249e20185b0911b0ffc2d8485f87d216c23d6c3eb19611a2e001868b1e0d0ba60e483f280cb1764437808104be1eb4032811d059a07242a8855500b20ba2032c0650bba109a174c2b104be176415382ab033e0ba23d6c06505ef177420f406580ca117c495886e80cb019420c886f1da61eb44378551124e01942a4927b22760b3c164875304be0bdc9db94650ce20fb41f4816c85ef16cc1e182f71119033e08f885e80cb1774212886f0aaa154c1588551124e097c2ec8081019e019415440cf826a033a4a9c4831283067422342f799a20bdc4cf40cf819e0f4424b492b8aa20104493c9db1243140c518491b8dee039c1af490f859e265a47ec90f0a06242a478c2450ded23964a985031255068e0d180ce830b044c0c248b381fe05b225bc45b096d21ee2338dda90eb2b2468f44b787be12da437c5dd08d908862a3822090bf0464019485d88a221ba423c26727a521060f993c88fc70b3c89d47db90b608aa3dec5ef26151d1e2f785f11a991cf607e82aa8e6b31442d8473381fe048237fcb5f188d1bf648a8f2512c518ee16b93db08c60584399877282ff071c649817f026232a45cc85b5166a24541e086fd190618ec63346fd88b616d4a31466b88b6115c62e41c78262094c0e386ff0e6a1bf493d866b0ea21d3c3ad86a30a5a1af4a15816117e21d1c63c46fd8dfe04c4129927b0ea21d3c35186fd0a5a50ac43d927b0ea21a8ca15874f0a5a379c0d381610832247237ec4190df91cd609889da8dff04c459b8afd1622193c0d381ab11ea1064596466b96f637bc5c841c7838e19ac0988253227604c448a8b9b192a31a422d885d18ed1bf65bd8e0311fd1a465ff88b3125519ae0988253166e2cbc57e8b11164e16ec3b7845b0c9e117c0dd81ab0a862cb47698b2483b7117c76941c7826224540e381db1952324c6528b35173216d429e83c1190618ee2968761166a2ff422b8c8b09c6069c20c89288a5b0b5c84091510a5a1cd22cfc1271d0914b622f85292855138e27186a108be14a60af83c288ab118c27141db88da076a1e0c16108a214820edc13104a60f042e081db038e177c3a886a32856057c22a85290c26117c1e1852d02c23202296c5b30a7a20746d245298d4650ac6538bff0fb605d44a04455989e106469b43c182622cbc64682530e762cda0edc13117262e5c5cd825303b5071e1e08131038e32a46338c93194a2cd45cc853d08b6518a0e3c46d08aa14a42cf85bb22c21d443a790810cd6071c59382d70c09071e8b087510d4616ec48a852d0c761d14871815f03fe1a4462a944d05b6071a348d1610ea22454478466b8d46245462f8c91165e1d14871944d02be07fc33582db191d18ee48a88f11665167e0988915192a2cdc6538c690b8214f49fb452982622e4c5c68b97173614f422d85268a431d848a8874488ab11b409882530a420c1409882530782245422a87510d461c54294853d0b3e2e5c1848c808b3f2ccc57e8b2b0fb514a61e08c5f1922167c5c94521878224546338c93194a2cd45cc8c8308b614f429044558bbe45842e08b36860b116c2288c5a84a7180c588860304a62dea0a2c201060904de0d580af812e02ba098c131026e05142e784550a520fa423c84d508360acc12f940f2516143408c813b06fd14a60a28131026e18ec4e8841b0a9631fc2da8915139e27344e583fb08c2504a22ac131026e05142e7845513a218ec20d847904d6117c2a5852888ab274409b89970aa2115231dc131082e051222ac455139915de1658c988a5316d448a89cf07f6275422b8537266111e623c88a90957066c1e1445582c2115223ec47d04d511562da8915135e25fc4e589d307c618ea21cd42921090c161ab83e302c2379421c417f8a8a2a720a2c9d9028a) (ReplayFast.packedGroup 6 0x5062192d14b00a20c9254ac0cb1529298e2ea8a6297ef16c48a5840327cd2fd636285450fc1298e1968a6297e7115c6784bc788a22f1a5f8c4511a4d2fbe22885e0968b116c2288b4497db0c3c5c74beb88ae30aa36dc3e908e21b6ca0c4bdb88a229a25e4c7570c461a225dcc45714a52e3e18b8c58891741dc24587c696fb5134607486390c6303a5b6c45708ba332a4cfc76902ea37c24bdc8c712f6267c867899c89eb2f6c27a8bd4830b16cc0c2941496cf115c5e44b5f8baa21825adc45116b52d4e22e8b8e93bb277460c4b4988b611745a3c45119552d0622d845d19652cfe22e89e2967b01044c74b118b7e17045a8481f88b62c4427f845d19691fb6681881e8ecb1d943f64b3b92e6025c4f34b399dea39fc6d68fa2966309749894b2b8bea17c44d34b298b2a3f4a58dc45b16212ba64d28fd28b2b16542e085bd16922d0478e8b64934b16f44d24a9988ae117459e4a9788b6117465c4a8d88b63002541c45b08ae2d1a52cc45d08ae27823bac2d50ee927764ee8a7a946728cc52a853714b128ce29d854516cd27765be80771829102e2058f0f1861194e0d58652925f117c43e478188b6117459c469188b62772335c45b08ae27ca030c061151e24bc4b1866b138e117459589d5151a24542d985ff0d5626bc3be89968cd70184278866b164e156437b83cb049e3b4c9ef891a8cd70104030892f0d220c543c085bd0cd624544b18ae913a91e06335891516621e048b249a58b7e17045a9492f89fa01840208a33131625c44d2823513791a46030865e8c0b30e429d8a8280c3181403080410bba05fc18a8b1b00c21a4454b891500822ca47e9469180c21814020892f0aa20c54546897f15321064129913b0d212a66594821f922a087c7e94a8d96762a3429c8a98967714ec2a38c52963711744e3492f80c201040e3c5dd038d23f622e84511989239623888e4914b27a44528974899f133c5f348e58d921842030c06116bd01969b68e3106964142030c6050082177404084f100ca1544736831506264d1447281dd019e106403082b911fa371c96087f491fb2324462881d11c123c622e84511675239604080650aa2181418d83151cda01042d98be303ba0fac35788e50aa623c447e8cdf0e623f4a47ec0410b66207417b8a85180a4522478cf9f12a61102472c98712ba336c4c04747950230c41008b8480cb181403285510832140c47885c10bc61d443a388fd11ca33447e9845d125e380c66b48e58b8213c437b82451b96069c47248fd8d4630dc47bca81186201dc5c248f18a0601042788b1b16da23dc2dd81a7167e23c46e548e591fa20744724b8f88a2330a59fc0410a0629545b3853b167e1174a0640658a0625bc0328a2b143a14ec2e085f1267d18163028b8f139118163028b8f152e2454020897f0b8250525c7c60516bf010428289c112ea263c51d823513512a6e41c8bb8952f2a5c64f853b15352cae020897e952f14d42a08a988c0b18142a88041136627fc40e89828c0b01042a886af0bc61d44373845b0c0a20e62cd83f68c0b2ee486289690a76282217bd1850c09051612e8144846b08043e240659312010603280410bae0bdc11a854b151e12845954235846a0bdc02085d700ca020412f828983ba077c1f584c50b6108d6278806505ee08d454784c900820c542d684990b56472c18d8b9310724d745c785d70bba020408c80a12516109c59786cd18fa05ac1e8810f0b160a4c1228611152e117c5af81db05112d7e5af81a71b952d7e2ca85bf0b7a060465e84351a2520e617b8065010220e45af825f03ba077c1f59015151d2d7e41c82f70082175c0328551062602044f28b3783ba4cb2455c4c5111920e60328235166d1b362d584710d991a96170883885ef2d7c54782f70082019411a84f10bae1594352936b04be4054040821903be07742b384a1165e4a3445583c704e64f8c15445618ac20dba5cad2eb02412e46250936b05fa3e4a5afc08100ca01042eb8551172a0774996825f172200bc4f28b5e973726540b089b6972b01940208551166e2d7e2ee8424952f076c4d7487b90f62a5a542cc0712ca14e454240958626025259acc090a8e2a1a42dc85b08812ba629d8fd290f714d42a08ae880830104547887b00ca12842ec8b2b810213c41898f9303e60252575d34908be50c243dc87b00822a3a43dc06509e212842ec84c903ba097c04081df10c221ec2828305122a27244b189cd0a823c4a43dc06509e212842ec84c903ba097c04081df10c2010450b8a4313f6116c1f083f70dca42045758a0b10f626a24eec45d13b92bae4d7850513812a5e6a8853b15d52a3e54785dd0ad12a3e28284fd1469279615888470e55239e9bf8978846b128498c409589420c6c3d6404191ce13c403282351dd2162c040809506260c6c628824f092e117c93183e9008240545af492b88e6125a11ac8e7079601941d78095046a2d7c2f785b313ca271c45289628f03325c29d8a96846b13c418980810bb239b42508053125508ae147921a83b70b9c1a583470f02373a04ac06509e2076c9d3806509e22a3c25281db2546239c115802f012a4a345af85ef0b6608d42c583af079227942b980c902d22caa11ac06509e22a3c252803103b64a8c473822b265a02549468b5f0bde16cc11a8b35054a4ecc77383af247a)) (q (ReplayFast.packedGroup 6 0x3e0a5b6cfe914512d9e263851685073e24824828320512d7e5688086968f10149f74a7780a629da579d00306923ffa3a1c74302960524777467993b2274c4e3867913ad2b867068e290426388a56cc02f06452b4656883b1076e27a2568ca2307662782566d3f91bc5279e46f89e713212b1e2a6836e856b0ad46414ab99572384a561ccbf19ca119c6634ac1a2ae2be2441cc6323e901be0378882957340941a49028956701445ca4aa98c1a176a38cc49f04ba1c6254dc051064527de50f89f7170e28e253ec4c714ed29ee8258f8b050640aa30ac9a50bc117362e6861494ef457c1914a6f805e007c0904a6b807200dc0014a2b91be28344c88a09024e3e5a504ca0d066628da032c0651c6a416c1a4905493cf049c50649dda39a240e6eb861091f727ac1ab8a18916b1b9c99d48ad84022af2448c051072e00bc09044b98b6e1d2c38f84b90b3a3b521a7c333069d2216a3f8b468fdf11742288aa28fcb11742288b9e8f8711742288c028f6b2cbc23883e7074e0dc41ed872d805e05a2302c451182116565978567078e4f7a20acedd08a22242175c1611a510b4e1f482c105fe111a168c45114210a16962832d196106560ca898d050a0b440ca845b13050b4653d8061032a0a142fe85f111f50a160ca80610be24e4429d895c846b16542f04195846a0a141688195062a1f0a168c285032a0c54168823513f2170403085df0ea21b9c35189a705a628220cac605032a08d417584190b8201842ef87510dce27e420a89e68c0b0bac0ca82350832170403085df0ea21b9c5548ab927d22b1a175c285046a0bac5b6831508b62fca175c2350b82018416885df0ea21d6c35186bd05d62f7c3028bcb15b20b2c3f290748c0b06ac6f889a6850b08d42e0819500c216cc16885df0ea21d6c35186bd0c0a1cb457087b517a60b2c83a82850fcb085c17847b588b6106467a472d846a181416881950f6a1cb420c87c388b627e23dac5c100c2177c3a790810ea21a8c2a28cd11eda29bc1e587691b82058457993df15a11cb611a806105d62f7a302c2d1046a28ac2e080610bbe1d6c35e87510d461cb43028bd108ae2f2a396c0610a8a2b6453781ab0f6918162e080610bbe1d6c35e87510d46221477d42eb8bea269a168c235137d08e62ef87510ea61c6c11c41bf840206fa140c1611afd08d616886050502116c4b3823513350b4616886050b820a0403085df0e9e42043a886e70d4617c46e08bdf0a76259c1758a7505a62b32175c53b0b82177c3a886a312be0b2c3b482eb02c20f7c3968ac085a722d495a42d18c0a170414080610bbe1d4435182d1133e2eb2168c5c10bbe1d6438987510cca17c42f0946f0a761f0c3f281ab27ba497c6f88d071b96124c1c987ef05a60b44071910e8fcb14ec5618a6b07be0baa3e1ca671bee2aca175c5c10b660baa28fc4a116bd0bae3e2851f05d518160ca84190c091bc629c8a648c0b181418a82810de20a0403085f117be17042ef875b0d7a1d4435185b3153651fc5e88ba08de314ec29c90051bee2992302c28100c23014302853b15ae37dc53646058be22f7c5b385f10b6608d4165878715ad135e22c8ce28503170426b828114f601842ef87510f861f92140c5c117d601842ef87510d460a042a889dd0c0a240c53e46058dce22b2140c5c100c2177c3a885f1050229f429d8b7c8503170403085df0e9e1bc43ab87290be226cc22d85e100c214ec302828114ed218e60d886297d7135c53dc4190329135e2f885c100c216cc2ef875117d6135c38b8c010bc214ec3128a7a89af301c26b85f100c21782603c315199d135e18a84d697d717042f8806117d6102c2f04beb9e4e2faa5ffc5f117fd2e1623a891b92361e4253fc31118b1240e5bf8077184122be188872b17050b061f4938107850656160898d0582236c1608195058226fa0cac061032a269a442c973115e269a160c2c1110a01842f287510be216cc4ae853b28fe240c18a8980910b01842f287510e3622144c44903a89a260a47dca9b130d23de0d48a7e8fcb17c43a3d44d13650b1e33489988583018416082c70e8e17042ef87510b6651fc2f8819512be14eca26899b062a2662163c0610b82177c47b87510d4623244b0853b058e23ec4d942c7932a097403b8201058e27140af87e5173523de2e085df0ea217c42d989b917fe25823b8c31318b11d1e463823511850b062e08061180e177c3a886a30ee20b04481819513450b065c2874711ee097416082c7186e0b240af8161184a50642388c098b4e18423b8cc0700c217042ef87510b66223c3b88df113451dc62058c2b0ee22e12603c061180b170479348b5916a1da254dc457272123ee089845b11f651323e1c53b0a6a2a1a26bc53b0a7229e220ac54708b22a6a140c3df0b82127c3e1833309ae0a0420a4c0194fa30745ffc53b22e12fee5d28a6e92970c54577490391d61df448148b582e237c2447c94b116a30aa32fc65f111d1ab62df86ac853700a414d42a18b560a8215fc0d9057d23962d488e490db16cc43642398b6a08e25fcc5ef22b1220602b912890ef115c70440ab88ba02aa0acc3ad110100fe01f81588c6f142c31b43378a720cda15ec5b505790a6e00e829a861b037c43b40078316001a150c30d054110d6227843495e32a441b880cb25122bc2472c5af11ca) (ReplayFast.packedGroup 6 0xee480f8c62975f4a1c83a4bad9a1e33dc3ec8d3a97572f7469687dd16e12e765eb82cb16d502966a58d4f1a8e2e0405241f1835607c2422cc351a962f5c5b5884515c92e066008d4a96df22dc9f48d1916de2d52578caf116d52dbe565877d176d2d9666a8d4b17ae2dac6958ae5028a343a578cd4b17ae1df45724a918be617d45c0466399aa2f5c5b58d3b1a562b9404b8662895f12bc19048bd8a66158c860489595e23454548487388e23672414c8bd105e200443988291129244e74387608f1f17cc2fa859b17422e7c60c8baa8ac31584299478d8f1a399c3c747c7a2b21f1c42c4819a5fe38144178e6710310f365de8b4b19de33a467c8cf7176222dc1e682bd84ba1aac15e48b7969633ec55e877d176120ee41d88b6826f04dc48940af97a63cbc0d380ae96a3000c6d381471cd11f0e5448b211816307c5c487c3184e051461f494d85ce0d2c3db41379e5e23bc499813712992c062388b0091fb35646708b751a3a2bd447e8d33028a2f925a2c5b5111e363224ec5b51f3a17fc3a586ab0e3e2dfc02a8809093a354a594c5f50be22f82580ca9524e91c2e38592bc92b70b8c2c748f9920e256c47788f91226209c4ab4ae79bae368409f4adb82d606746d047c78bfe456435e87c714e60b2c52e4ad7951229cc4778a5d06762b52569c5b119ce51e2481d1cf12052b3e0b5819b033a184255fc5470a82338255dcdc51e1237cc0a38f5a910b16cc2f085df1682116c4428750818b00ec0624ab7821a3c5a444d14b11112ac62d785a9047a0bfc472836f2882032c13547fb8ff62b9a1b2ca2906ca00ca543cdd92796110a16cc03306da0b62538ca2914ce16c401890aa94cf28a40198d15163214ca3f1c7e30e9e42043ab862308b6299a3c0c7810bc91f8e22d8cff0fc62eba533c68914ce2adc9728abe85d70bac2a08a70933f14f42a2816115a51e063c086050fd22f245da47e988b6114455847818ea61d242f985f5170e2e045e48a688a471fa4597847105be49541f34511832a16cc288878102fa23b42fe87c10bf22a1c2f187510eb61d4c35186bd133e2a0c5b4852314a92a0e3e282cb0ed20bc410b8a7182c22b3a4cfc53d0a8a2aec04e8ad291db06543c0817d11da51dc5a2860520f637c43a886a315b523b65438fd28f032a9c3c08b288fcb079c47884f48bf31f9429e854514e113d627a8a870bc63f4c3a887c111da17e46fb8b0089eb13d42f293910ea21f0447687e491e317cc2fa8ba10dde51a45df481f934a144438bc5b30bc61d4437d871703ce1c543e088ed0bf21f946fb8b5922de2d4238bc6a3032a16cc38b87150f8223b43f28b0105b71da416d90748fcb29b42a08bd48e2f2eb438b899f150514462ee85f509ea14446cd46ef8bea17cc5c38a6917021bbc5dd45f99a72150456b456b99921f9466743b58be617d45c38a69173e2e045dd84f5076a17e227ac56b09e91fbe3e187e58fde23f43f2881f11e12c0652a854116d12a362ee850302fd207e16586208f032a3440f87810bca1d44351899f08b611745ce4adb82ea1da20bec47102fa2c2460448ed8a7a3c944768a711be2296a543c5bd0b822d942c885bd0b824a4c5b748ed83562b6a475c8eb11d91f063e085410a8a30ca3e0ca870a7a2a02162cb01058a1f0216dc1ff02be0b6a31ec7650fc21e8c31e4ae799ae151c5734bc7978e33946668c0b183717bc3c348838946074c4414c199b7a015203bc195187e2c8454480771711305647e87e50fde23c440d87c28c4b112c10a86250fa5304e2028890978f2d0c60582d519c92d761d68484959b0a8c0a38da88f4711443d18c29178e0b2c5ae47a3959a0b5416b87a2959b45f458b41a5834a0f1a349c69315ea14f457247438e862b346e94c119c7a3fe40a58f3e981f13dc95e4413864e0d0c0188412980f059c0874c0390ce09ea5b1d1c900f6300a44fc74b113e2d8a602c7650fa61b145fa92bd1fb6423a601c3d10b152b6e2a2853d15b52fa60b3844296f3065457c81951ab62fa4622877d16f12f3e20e8417112125468fc8bcf063923ae4a8853d11d51dc618d87708abf12a42af90c10a6530065eb820115c92f3e19185a506c929fe18c8a7e956b094c10a88490ec924e649c8ab4952b3dcca0e8a950f492e9e0a0815c96ff2e9c6058b43155a1df466e4b638fa2354a456ccfb115a2ec2589c4af06cb07ac1b24b01979e30bc1658b62954702e405d8570882712bc9b342158826085416b8b0116fd0096012834d271e38fa54fcaa30a86151454f466382c2198a57fce3d20ca0d248304ab59c76417c1a4906295472ad42a38cae94cb116c2288cee8c0b116c302444b88962c4c16782d515fd29362f785f51af22ea404b8a748c7715143fd854314ca2934552863b15452fce0f4853296fb318c11e4207840e11ec7e28f3d02ee3b421b4c30f16fa51e41b487a48ffb15143fe4beb8352069c6164bd9929a06ac4894bd3974e2d0c663833b18152f463b284f70d892f2e631936696fb00bc5be4bc59fca15ec7fb4bbd8be617d45e24ba18be617d45de4b878be617d45e14b7d86da51e21b2c3650a652b8e7fe8442955717d45ec4aa79556150429f853d154d2aae5558ae30a8e334a555c5430a8a2aaa476c95111d91a4e2a085451a9d081e98482070d26118469049518a8215144a84837906e))) (q (q (ReplayFast.packedGroup 6 0x28342da871c8f43032410447238b9a05542a5872307964c7c769851717091c8e0aa87198a961ac60ca814592ee286422881448b9b05542e6854b032a1ecc35883150dde309c60b8b211876307c5c48c2d17fa30fc2db87188e3b118438e46ef9432289450684610dd11ac62e681550a9618120a2ca19147a28344c889ab028a27aa302c1950d6117360aa848b0c0a0c545328ed308be1ba460b8b211876307c2e68bfc8dd328644fe89910f4226aa140ca1913fa0a044d54605834a0554245854b083225dc53287c31f3a2ef427aca3d13fa26444d582010b6e244a245c54b032905560aa848b177a1a4c27a8f430ac6270c09884f914821a4c1db86050dd246e4572466393863d0c3498bbd0cc618162da81ab0f8d13d62458155034a106415e89c314ca21b43498bbd0bfe1aac3ee448b82aa1814175c4f9134a23c424581950ad62c4c2ef87510d46144c128834305d613d42f094751b6a2d6a27ac5fd09e9122e3e094730bc10bae4d285df0eb61af43ab86230ea21a8c17585e128ea36d45dc848b048e2094822456b954e15ac2f04605934a06940aa84f90a26094420c8605176a2e1c37787c115d11bbe5c38bb50bbe17843a8875b0bf21a8c35e86ef0a8a267c3b48a5a8ddf2a0c5b446058b66177c3a886ef152218143e087148ddf177c3a886a305d61bbc3f485e10be617d453446ef848e366447642eb8bf214f417585410ed229522ccc9a51692177c2f087510be616642fa8ba10e3601545cf4649944a27f44bb89ab10ae16dc2a088be8793065425188bd06a62a3c4d285df0ea21bec1e48a0b142e41c451143c9934a079c2ef87510eb61bec35e86ef0bc215044b6896b12d245bc4af4011947a28dc4bb89ab10ae00420aac273034a0f243ef81950f663dbc7a18155062a1a9c78f8ed482ab0f243ef81951e863dbc3d988290f8623f40aa86a70b6e17fc3b087c70d561c8c5d5864911f6210a324c1ab1a81055618d8519099216ac2d28c9b159e055408743c984a21f7c0ca84190792146426485ab0b4a1ea456a8acf02aa043c5c18b8d011600221e4c7df032a106435385b714ca3dbc3d987c30bfe1d9c35586ed16de2dfa0d2c649034a0ae413d88f9084e11c41e48ed30a962c0421243c988e2086422080d70a961e941e493de91f30ae413d8649034a240421381c9027a492c0be88f892032404213498d86ce4aa2480c2b904f619240d2821928324b0448088f9832a23e49ef80791b8d240615c827b0c92069410c9419258211c422084a3250a0db42d88aa90e124d742638901138626ac46f8991059620da480ca8f105a2aa4328d03b1e723e348168e350ca24132324c08d01160ae43fa460d957e2ab429f8af48ac72ef46868d2507c62d8469f8bcd1a76172c12e9336836306c432445618a8214fc4b241a5834a109a258c313164906960d282b904f62c941898424834b10940d282b904f612c40e4813d032a05fc32f8517068628aa258c195057209ec0ef831500fa3b0425893af0fe912c66e388de834b109415c827b034a169425184b10392300a0d2c2b904f606940ec82b904f6077c39583eb062a16c42a58ae715b64f420d2c2b904f6007401681c303ba04f40b685610a9614cc28983270ac605fc03e888d0572183430581a500c923ce28084b8916f2fa4135420b9a9e2b945c08d3b186a2f5c5b581ab0415165698e85950ab61ed244fcb290ece1bb48628bb686772f844c68957067634ba42cc5410e71206e2f985f512011a9e5d88b4b182e2af467e88ad1035029661a8af10d4e0292422d3c319511a962eb86a49033203440a471f90da0084422873f177a04c438f84f7113d1c7e38f8c3a8f9709843e58bec901b155c1ba471f977a16d43a585ff0e3e1aac6078baa8f9707e440c46e9973a30d2329cbbd00421d243e5876689e72ef43a585ff0e3e1aac42c44b790da1a4c3a5871f096e30d461d880d188512de43686930e961c7c37485ff0d5613cc45b86531aae34745ba92b70b92097425b4653901a2dc45768d3f0596091c32948b796d60b6c42246e997ba2f5c4068be489e722dc5d8430990da1a4c3a587490bfe188c37486bd0d562eb41848c1f185a1f6460b4309861222dc2798d1d0fb2350a279cc1d1a7e13cc4794c1d83561f645658b5505964f82479c68915b922de5a582db116d1f2e3748701061223cc3e58d090fb23492479cce919de45bc679430997622edc3ec8bcc857b2ef46ab8d1d17ca33f46a78b7506120f7c15e47dd975629945de88970fb921661848859211630d242cc8f317550c265f2885916ea0c2469948f3901a1f72459c4f914ca21b45de874b0e9217fc38f86e90d5622cc60f90c5182d22ce5d592b70fbb2f5c5b587dd1a550ee62388497070a49ac1dc45898b122b548e588b28b1329942c448b3916630840888a65177a307460f88f3182d30862db8bb119f233a46778c67066605846c14c1d94ca2ef439c45899a3a2f9442c8cfd16ea16246994ad594ca29745398a89157a2b2c56a82cb0b1343140b0858898330c6462c4c098a964252575caeb1b4530069f5856c97ab39cc2d84bd387720dc484980cb2512110a5dfc5a7150f090c5434b6599d233e41998c66913f16d444f4ac7958e4d9a3c7c5990f1d202609187c316ca0f3478f83f90dd61b9438f915116fe20245d54bbb8b4e) (ReplayFast.packedGroup 6 0x2960f3819502f6004447280a5263e2fb476989c308be1ba2052c01104c623940b681e7076a065439f82510a2613e405289c3143216d44bb81a5079a0af45328247113e05847dd41a5802223941da81e7032a270c27c851304c2083c0bd87cb022204748dd81a50675079e0bd83b5002209842d6854b16262fcc27c809106ce2e3c43681f103ce1f945de86930792270a0f8c01104c205ec2d68bf306ce2c4c0488b8f06a60ed42a582690a220a020bdc01102f607c4184855704c616bc6d543098e3207c6184817b032a3cbc59483b509f2082c24e813082f70c241da854b02f60c242a583b5154e13e40f88f2f0cc6158a1e4c2bd0e7225da1dac011076a09b413182610b5a16a42d784c906320c446318c592172146404680bd263e111c23e43b5802209b418480110ad60ed209bc195026e1f0a1dac655032a1dc476e88288613004418488e50d610c262d68ab083a351c43b840af9596025c65f4011891613cc34f8010804315142a38cba8023074427980af0916004408883c900420ed418485f513550f260e884f309160f240088111103e16220e8c4f3015e122c008869f02220744324459983f20aec44341d1832a128c2c48367004607445f94589934a32b42b085e31fa61d442fa859b0dce0fe44cd45618ac225d42a389e8815f02bc245841e826f065437740af8b12122c008811d015e0c543d240af8222012c2a581950f862b5c7ce80af026d162624583c900220444279858909f221b42cc881f0d26194a2ccc86d03ce2a9c3c786150ca51626279848b002204442cc811b022e17dc2c481951ede18122c4d471162629c439585888bef13cc2458011022217dc30686058ca616dc4fe45f78022166408b811b09e60654251947114e2162458288bc8b3313cc24584228b13146495044f38022122c08e84268917122c00884f308e21624202849707960c72279c589002213cc08e848b022205fc28b85990796205424b854b0c16462a2ccc54b032a20222c4c01109e6047424586a70022122c279811d02362542279c0110916304a25bc0090f55122e00884b70236047408b84f30772122c1e5931f092e326c30588888917122c0ca8011096e045c2798279171a0ee408e8f6f0b1115ae932854b0a3113ce00884b7022e047408d848b0d621b345dd8bf6896f035c5a380108917152c00882790fbd0f2613a801086d7152c1e442eb94e617d438b421f9a7606ac61a41a593ce25dc4d582011ef90556228845b13e100460d2815504f60dac008821f0d3e0baa1e4c1950e3d0bae43681d50a2613e4175881f0d2600842798d9b096d0bae27c851305d60ed64fe8a4113d628dc517864714190bae6568aa7134a366c2f0421f8392087c92585170f4a0fa4a3c83850b16486403d8ba6843f07240ea924b043e0fa4a3c83670c99087e17589c30d262ef438e41f1934a0ed42b5401186d6004434f801102aa09ec1b583150626152c761860524ea182c455401186d6055413d81f1062a087c0ea801113862634377421f832a26341e441f186d6107c0aa836b04f6075445585b903e20d4c954864c83e3087c3068a2513d6270c0f889d8843f16cc24583d316be087a245c5f70bfa158433c8ad111490dae0aa827b034a122c592836b0b320f2c9ef83cb0a96203420c84d08b3306940aa827b09160dac59281c90b3211c42a58ec324d651e22ccc1a502aa09ec245871906d707541b5859902fa19322ccc1d50832144434988b286d707542cc841906d60654052812316522a9c27c90b686d71b3423881c9117a0dac43985a7283205a405b92b88b332a9c27c81d508321664459448b82aa09ec0d2848b08321c8c1e593df0a9606545948a3d138628dc506899112ee26ac4fe849f0b9209743be85b71e3e4762391cec10e324c7423882190a9611040ca93b1064e1f02245c15504f60754245864d832a00460088a40891706940aa841904f6128c954848b02fa2c12245c15504f64aa41a981a50832122c1c382810a322a3c248c4911e71122e0aa827b2552128c0d28419160905560d281550e461934245854b032a197c51e8a25145e115c3e8471794ba29cc5448bc115b91c0e5178a0d135627ac4fe83df0bea3c72245c64d034a0554391848b062a1a7e2a58655832a2cac51e89c312ee008429d84f489171c8c2458a25138626444bb89ab13d606ac2fa82cb0a8e1a843c382f302be16dc35d89fd0e261f241e1464d834a0554391864d02f606547b7865482f705ec349865482f705ec27c89a50bbe1d6438987510e36144c128869f0e2e17d46cc89a9132a091c4af469f86ce13e41f4927528f205fc22f802d17e61264381845727ba1a7c4e0470394461c0c50e417b954e05ec32aca25145e270c4d588570ca905ee27c89a50a262a9c0bf83d3268a2b446cf8ed9200605ec7e9464d834a055439185cd032a193418a86488c9b065451289c310ae2764568864c8c93270c3248a408e47106439193df07960c741e586cd04e61f1e2c184c88f8328f44bb89ab13d627645048201012e3ae2391c4190e461f040be86a7832a02943538b29148228dc22d88968f83106418e472388e24c742e687230a3209cc45784c907e2169445b472388e221cc2d393df105611041cd856c8b9b09cc3ef415582aa173439187a58a9606544e1873f0f661c7650c8a25145e)) (q (ReplayFast.packedGroup 6 0x1544008804b00620a0406b85d705d2135420f42e988e2152c76987b485bf11c42a584768063012c14080310022175c12f8b250392152c27983c88063004412f80310562175c166860b0bed0a0614080d70022107c12f84ec8503004401882b104be175c02585570d4a156406b92ef108e05a40ef81dd0ac60a042388476850300c400885d704be0ac4025855901ae4bbc14088470ad50a0620c803081af004401882cd023a107c0188011059a0474025855901ae07dc30583b9203d035e00880310562097c16685d70bed012e00885d70096035c14082df0b2a107a16fc33909a90a0606b827901ae0a0402580110bae097c33882df05d20a04008825f0062035c02f85d705620b7c2b5813302b90b7e455805323650a0600880310562175c42380d704be0a042b58b2507e60b7c00c91e085bf004412f804b00620ac42eb88470502035c2b58b2507e63d2443342818502004406b804b0bae0b7c01480191722078216fc01100620ac412f80d70962012c14085d7108e3e4c25688668503035c025801104be12cc14080290032129c80a81e08503012c008825f00620ac42eb82a70966156c27880d705be4304352841f0c1e05ac24b83af078e2d2457787b3050216cc29144b381ae12cc0148019241d12ce008803101ae12c42eb89e50a35035e025801100620b340c8811704a2035c25b81f30f4e13d425987da89eb004401882b104be012c0c882cd023a045c27a851a896f004401882b1059a097c28940d7802200c415885d704be1a9402582cd0a3e07cc08e80d7022e064453884f51eda1e9c94484b681af129c06b45238c8e221228fc01104be00c4158804b059a144e0a78ede89eb175c25088890ab6486c2ca88331fd2186428f404b89ea012c0bec1c12659012e008803109ea182c158825f0d4a0b34944811d0c0a4bf420f825109f2144c238852302fa4f7c222804b075e04c41a980090c29191e98b88748c2b25bc3488971269e2592305c2cd023a175c9968b5721f9181627a8b37002200c427a82cd0322045c58381cd839a326c05f81f68bef053c1554589811e12ca27ac0110bae097c01882b10556053c0088031059a13d42c485f7083e2c94291817d0f3117de0188011059a162459284f50562175c42383f31c35162627a801100620ac412f82cd0bae211c0ee81df0ac61624291841e8bab326c43045898022097c2eb80310562211c16684f50ad713144444563a8e2299a27ac01100620b34029803100220b3427a85d707fe478227ac0110062097c16684ed8bae22aa259c08109650dfe2da8ee0806310941bf8551006200442eb837f0ab213b40fb840121f913b6008825f0bae00c408c8275245d0dfe1bf8424896f21b414080610f010dfe213801104be175c01884010b62094408f811906fe12a47a4901514c642540f0846d0a3612ce04584b686ff00c408c8011165e04ec20085d704be09d41bf44a7804e00ac1f942e9964a0ba2018c42507fe00c224dc96712d2230c2768976814702dc7e54031884e028c00885d71c3600c206bc671265900c69ae80a30262004412f85d70b6200c406b849b095215948f3855104a211b4253800915c244aca218af30296231c46b866111b5129e4b7896912e651f44bb449b8022175c12f914b26ba028c0988b2f0b6200c432f91cb0936434c25987270276478ca0c88191eda0a042d985e50e861d44463889911a5126e530849b0a96094224dc54b09360024570912b28862bcc0a5881b11ae237c46988dd08a24a4a24dc96f12ea25ac4b889770df2114444b40d78022097c40385168147004412f85d70b62129c80a932d084e004412f85d70b62128c05180d70f69028e008825f0bae16c426284250022097c24d85d70b6212942518b2f02d613d440c934526ba00c418d80a3004e02049df813b0a231d0c00488c2814700442eb825f0b6212942518819268a4a2c597816b096a09f464d810f05262ce431387b70f6208bc53580a289eb1ecc0188281084a0184128831512964d14004866912c9126e008825f0bae13042d84423928e0d5c4994031a12a004424d803107d2108c59784710a5e0f9a018c01109362c64016803109e70ffc1f9449d87fe109224dc5d71639122e4f5809712ed0f8666a8d2b06ae352a1e6c117023600ca0c4c8cf031226ca1e4c1c524410dae4f18a1d278e281212cc86d177a26444d589fd143228bc1b58a36809b013412c43b592f626821b5c49b07c2172c12e911686772e243c38bcc866f28347f389fc861334ec5b58d2b02c205ec61a42bd88ba114466341f18b5a1e0a008c0110aa207c2105c5410a7a25ba0f8c1f10022156c0ca8f6f165225dc4fe89c308b613d20f8c1f10aa200420f8c2bd03e2082c00885d506120fa49d2833686733b74250877110bd0cde1288f6f165225dc5208a25147a26ac4e1885713b20edc1008d951ac50c2615e81f104163dbc594814513860c5438e42bd802217540f8909504161b6c567828184a225dc51e89ab10ae286410081611f65082e0ca81f18ab600420f3c16107c60cda0d2d1510ed105ee0d586a0814b284c4d18a0506722872008c0110b5e05ec0f380a503e200441da817b03ce02940d2819506d609bc3e541a58b5e06940f8c36327ae2e3c32a41a5832a082c2da8b290e7e3d0c50c85630ece1c044d5916f1419) (q (ReplayFast.packedGroup 6 0xb0c557433998c6216a19bc5410a7e29e20c2c5b3030a1d442ef8591203506163738184865b033486443258b561cda11ac3e9046a217a184c4d719fd0bde1d6848285d716cc2dd930a858f06841e142c38a8e14fc57b42598a4e0a049c84235a4762b8a0dfc7550f1506f622e838083130d9c1d18aa30742203a0c2c8390e29012e2ee8031037a097c02585d90942096415882cd202a452c09a83cd2906053c434413583e6186476f8c3d026a49e2079d351013d012e02580f3037a08d4052818504b20b3408885dd00622f8c2d991610ea21b9c0c481bf0e2a19ac1e5849708be184ca2687f3136506fe2fe83fd12ce14ec4fc41898d222dea0c2c5dd00622f8c4ff8979147e28e429d845b1ec9012e0798235030a02942ee803117c616cc8b087510e9e420402587150fc61d1a025d079009621ec9728535134d06162ee803112f226b451f8a39037e290a079c5dd046a029493285190312499411a81bd0bba00c405281850b06096415882cd0a9e4584161874f0cd60554840849725224f2c0a780f2858704442ee803122c21d4437383fd13661fcc39d42598bba08d421241898bba00c44ff8a3908b64d4c3a886e7218a283a0c2c1bd094617740188235014a1a4480f90c3179606440c2852704b2126c2a381892802277a0c2c5dd006227fc4d688e111ce17d40c24235862a08d405285dd00621cec12c8527058611744d842c38bde0b3c1634259a356151c4cc82cf136108d618a80a50bba00c44d689ed11ce17d433441bd814a06f48b0874f210216ec17b41bd814a177410f8055062a177401889c512f2264c4d689ff08b617042fa82cb0bc206f410b87c4843f51c40ca42078a8a25920e8cba30a8e29b208fc6cb023d06ee5fd8ba50de10296278926500c1015605281d100aa048c381405583a206ec052805504c6096c018821f1e5e1064103421f80621f4c4059283109e081c20c82350b6a2dac5eb8c350612087c27142358bfe440419d86ab08be4c2429482c2840f1f4c172813d0572279c7c141d1814a074402a82610b5a081c0188123109e0cda10eccb7012e2af2103c031109e17ec7ce860d26ce0d4c4f580ab12ed07463b88054837702940bfc031148900868b087510dce17f454f80210b3a0fe2052c0a500ee0c7209bc6910a4d047e4b7854713c501de05280770062065420c817f023e081c35781370bde29641b585030a4d04de3fd8731037626b208fc6af0cbe047c09b8a590a4d04de5fa865f0e75047e3fd8ac90e620a042f040a580aa029401885ad0b5216bc0ca926509e208f41a9811f0243189439d411f8d5e2a5c4738136814b07440ca4077832a01dc02a80a504de098415c803105ca098c09e935d0a9207e428b83c90cbe1942052c19500ee015415c803105ca16b42d485af047a11b428d90b5209a13bc602407780aa06540e8842480ab01dc05290c28043177c6b3875100421c6c56280551541029603b801b014200bc016803102320fb413d82b908320c8405282351cda176c10e85b10946083c3e040a58062065425192650b6213742ed4077814a047c12c82eb0242046c196831d00621f4c172884f024639b4192825110ae18346cb85ff0d562de484d80768243014409042eb84b2047c052842502360cb4348819500620444192819505d617bc2a48aa70d5e3f4a175ca970ff61abc1754325a4ca13745fb42eb8b66178c3a886e70e2a17d42cd83f917650ba62288a1a84b3101408fc0a5023e096418e42818bea26b212cc03105ca39b412893450c4a293412c812310ae18346cb909b182e3f9c60f425980624d141728625149a4e8427885b30d5e177c3a882590d221c5212cce6d0ac1051627f8a42823f09ec15c80a50062047c20c83e9268a51e40a282350a92518211ac7d305ca094442b860d1b2e3afc5e3809705d5051613d82b9014a047c1f4947906a60da401884190d5e178c3a7814502fe0c8411a825915321cc4296877e84b304dca068920846b0654103c549154d05167368b930ac2296409bc5e30ea21b5c2f0940d0bea29d47568ba8823f00c4172900b02da047c15e87d3026e202c10385490289081e12888571b2e426c6138c45183e4b8c60541379cda094442b93451d7e3ee40bb8f2a823f09ec15c80310d5e065408f813716a615243f741378d5e402c20c8fd317ea1fec31d87ed0edd047e0ca80310d5e402c73693a117260aec18d888303fe158460a85e0814b04dc01885db014a047c19280310bb6029409b811f203e01442ea411f823e217c5148894826f029409b831d014a04dc01885db040e065480f820f043a4d143e04207806209ec2ed9345094616c42e6901f26ce087421f82e5156a189a09bc0310bb60fa456940a5826e029401885db040e08d4212811b0d6228a419c42358062402c27c8aa702aa08d412c4207814a047c01885db0d6228a44934137814a00c42ed83b9023e326c49340a582da00c414080a5050200c42ed820701ae04da103c20706260c6c01985991f91081e140816d00620ba4052c2e5268a02943e98206814b402c052863b14b249b21e4d1e326c10ba601885db05d200c42ed8313063600cc1ff92f285030f24140831c879300c42ed82810773035c35843398b620fcc5ab8d1526cd0ba606b901f041d0a0695d827a81af128c444404b92c214ec4df40318096) (ReplayFast.packedGroup 6 0x173c48185eb082e09d49ef83e303b60ae42e7901f2186029c932847504d6117c2b1c97f1196272c43e89c883b70ae42f585cf12064f7c0ed83e3915e2b3c1318273265e043a0edc2b90b9e105c9ef85eb1206472c80f90c31ae6029c93283e30e8611d44ad80b9013e076a23ac0cb08ea30021f1c81b11a2234c46e88cd119e0f8c0a845599bd23efc1a48fbc8a7f3b246d883491d9514b61d085708a5340941cc902a8a47010439d44f99eda13e228fc5170cbe0022289c5150bd9140e2ec84ff8a1617b227cc9bb143a27d451685b70f7113d64b7824714590ea61d4849682eb28dc51e849f02e913ce46e88c3048e232210ecb65115a087475c44af88b64362246c9eb13fa28344bb83df16590a2620d8417091a174c12f828904f502c612f85d3096202c412f84ae87c32f5c69583e1170205847db43258b4a0c920a8c45902a113be43f8faf10fe3a2477f434f937a26cc1a789b489db272c23089cc866f0cdc59a44e5a4324ecc24244e395ea08846704175941a29144f58a1902ea28f21a1c4a3203e0c7c0178bca864f47dc1938343060e110226bc5f501ad10fe1b3947887f3151c1fc41f7894610fa012c02520d5035e2db88588047128c0fb85d3245e4bf499680d70046407a0fbc5d3005a4cb433941ed83ee2d5c0f644cf8ba60c6c1ff83130e690e0641780311182212ca4182cf0702200225fd225088104862ec8120896f115c512411f8052097c05f80270ba6047c917943f272d0bae50582eb147512ce9f689a88963097c23184af84f60724917910325de0aa4064813a894f237446385f50f71123612f85d3084202c60588119080243f49174463853a02c6058939b0e7a48ba058c2a9054e02c48f844158a7a15144ba410d8ba62bf415240038006043410d8f288827118c5074235846a06d40b4801b095d0dae2e985ab0b5e5172163d3b7058e06d2175c3df1e450ba629e88f285b70ccc2e490c50dd61ca427242d18b860ccc23290d885030fa42ab8daa83a34a14011941b148e06743cd41b587d22b8a090cedf01fa48ba08fc25f004e02f4a418b328027520c26d801280ab03240658572802301542ee84b5032a00440da811f09fe051459e89c10242285c22882eb0a8a0daa090c4b5028a13fc59e82391351047e2ee8011023e0744168812083a31774008811f036a16d480581d1050217042ef87510d460b6c29e82e90e290b6e5f384cf0ed10a0608f85dd0022264a0e8c5dd00222712090c5dd002206d42ef87570c461d443518055032a047c09082db138904865bb8b230d12297a08fc11f0b76177400881b5096a048499085f90a4e1e8c5ed861325da11443108bc28243047c8b087510b7606d40e8828108262d6c310895c823f06542ee801100aa047c1f4812085b70b6c4d644138bba00440da82cf094d0a062da8b17163e2bec29e889883a307440dac1b5096a2a320dac1950a9210542ee80111fb6177c3a881b5050217740088bf120163c944bc4281882a06d420985dd00223f6c2ef832f0501104e2ee80111fb6177c3ac87130962123452f42818bba00441408960836b12d42ee8517082a004402a819507961bdc40a81c705ca104c8059219036a18f457f44158bba00440ca80550a923f6c2598415032a17742a480111fb6177c3a7908112c237044bc44b386ce12d42ee85490a2e20542a2803d147217bc4498a1e850315144e28281137110560ca805506ce12d42ee85490a2e20540088fdb0bbe1d44373897d0962295c5258a5f14a62ee420a81ab149e43e4342845f0e4112c62ee80110a8a264c140898684730b6c3558238894f402c5858b0f160614f42dd8bee891b294c5248a5108c64f7220ac19507d24a1422f87e10c250da60af941a85a317044c9428188ae149a103c45705a107468b087510bde3c94293853d14b504de1f4811fa60a4a1203bc3e928d5015625a8281091a0a042ee803113da008403b8aa700a901de140802103aa06542ee8031023e01dc776854919b101de010805583aa45843a8871b097d0086010804b026e278a010c04b026e2cfc02a8041009604dc2ee80310042149c68885bf040e178202ac5dd026e012c02a8b1b082a01da02ac04b0bba04dc0188207009604dc0108b111fa5008602a85dd0062151c09b804b15021fec2dd81370082012c56281d109d60da42b782cd0222008224dc35303fe14ca02ac5dd00620b9402581370d8a01543fc8381a77e226a11cc77b1b81081e2f78aaa82eb119c1c041378bba00c411c89ed026e05d42b78239008226c44cc87af034e233209bc23902ea081c2ee8031008204dc65c8a97175217d433b8cc0840f081c11cc45d02ea150c020823882eb0a040ba848d8a06271a0bac281091a26042e089b10bbe1d6c35e87510d46177400889ed0a4e4d1c0ba874513311236025811e8503150c140850308ba1774008897f13b617bc8b2428188ba150c2ee85270022264c1408bde85d717bc16a82ea847316cc11c85930b224c42150c3a70541120e20d803088ef1074018443f8b0650221e0c5f507810c3e1878de0886b176458a43f988b21d7a070c0e10c810fce28088b887db033442943c98b8a123205ac5c301690ee63968e4287471774018438187c610d20a2c14514610dae4b784ff12e90da63ff87fd0fed0cee76e83e91961061622c81848587))))) (q (q (q (ReplayFast.packedGroup 6 0x276408689d28033043c4e7845700324e5c4ed89cb08ca171490e890f135d043e00c841d082e4c0c46589c90306043a00cc1b10032107420b85e7119627240898f0b030612c4286817a8033273c00c89ca8363143c0bdc9af02f6275a0c1c97f11960d144e5417b84a2258c1238fe2821f044c785410d89e20104030865f24ca1c248e58fd5099a3fb2013c5190ad23fd200cc48709e200641d083ab074e0eb47f88fed1fde3fcc206846509da11847ae89db24ea155c21089d70286054c0d883bd1bea253c33f4019890e009c00c89d70a1e143409882f713b600d406481a1021a26bc93f897e804f13c47f9846509da276c09888a927d6143c28589d70ada06c458489c6803313c40bd4017a30a4cca007c2730572005c9ae9425004e0ae42f58275002e09a42e8914b1f0e0ffc2e885b109524e942568417041a0064128800f111616241fd810f165611e4135845f0306084c01f912b159a1a2a0c1c8d511ba235c22b92b0821f0fec12883ff0b222b3c087821314c6079c027894c801f12a49d28183001e20c441084be801f0b1c1728251274a0fec109800f11ba2f142e641838952060c1e98821062e3fa409f816b03e1060e12885f9042604f409f801b285202dc065809b02b500662e885b1095a12a410684170aa215542a98019058e060c2c58831088215aca3c4183858e0b942189219036a057c1f18743030608541629185138a26b46b48992803307d49d2918b046a162c8958281275e00644a680088503081c1fd83af0b120a04187815f07c600fc1bf82a285030b9489a84390b2a178a11ac43122d2056c11a4027a6ba09a401341f9942e270425989fa8053119c20840278572005c13a85eb0052009c21085d105360c742ea91f9027a013c32e870d0b6212a41d482810aca0ed41d78495106209fc15682c90b2a07e21dad3df02b50a06172828110620ab42ca800f0c4d0a06140849687533b4c1e582819dca076a0fcc8dd11ae140423a418f80e221ac1d440298ba22e4414d818e804f09a413a813104a60b9421082b90bd6005c2e8829b063a17548fc804f0cba1c342d884a9004e125c41882ad0c4d009e12982e51dca189a00cc03f1185005e00b80bd017e0b8c013813d003201f401481f901020ae413a878d0bd61d0a00bc273002d084e3a18abb007e0a0441d8fdf04263f42140c34d068e38841098e0a8307051c41d8ff6828f0d341a38e36807f25b44b4895d12c235a44af4017a6ba16742c982b907e6005c2fb85eb0bd20a041d7847f04ea44ac1ff93ff076a0ddc5f68385079e16c4249888b0a96161c8699479055a0fec103814718fa2d441bf8f571eb63d847ac8183007d124e2d8847f0aea141c249947924ea15ae60392248a0f0b942ba93af027a04fc86980c924321474a2383fb0a0e1d9410a86c517ea253438545079fca208c283449385ca16c4249810f21a6057c0b5851d01924864a2383fb07c61d0c55d882317a2141e7ee91391f9d124e156859a876b44ac23f9429226a04f40b4859a86ff1ecc053856b1212124c38886f5076a0b2c519837f13110a0615c85e90bd617dc2ce859307e6005c60991cb07fe0a045f6858b1dd216c490c824f22d23f84295872703b50a068e59429268a08d42a58281159e076a11ad345285217eca3c8a950a0e08d22fdc16d03b517e623d82e5001e24e22fbc59d082e0ae22f1c8c3118e231446688d31ef2236a2cec42105720fcc00b85eb0bd209a418e83cb102a0a6c24b800b107a2f52106c41704190fce00b859303fa4d7428a82750b3a175409e874307e5175600d8ad887e7233c10188d111b2235c1f988dc8b3b07f428a82b9082e2d142ce82e50b9a0b1400787650d8a2fd422b81a91b1e49ba2e6c3fb1ff116765a2888b0e8623ac46a84a71191164e00b8131119625fc4d789d313b6069c16a88108407116c46741fd83fa080c51a459190420b74135456b930e049c5014017857215ac00b85e904ea164413984210a1e472c9ae9265099213bc59385ab225620c4861813d055a164c2cdc1470b2b25343a1459385ca094c31345918a1e105c3b8831306360c541ff88ab0b62499464d84ef1d8644d409f92252466043a2b8c8e108ca23422b5c2b90bd61a3400b80c68a2302e490344efa76a162a23ac8c3119246e446e420d8ae2232a0f3c8c311921ae446e417b935e1ae44b141479196234442488d8814f25f409389b4802f09d415c85eb26ba029c2e78903002e1254135867d04e622a40cd912b23964994418820d08ea11141e5838d0932051c4a68510828f265c4e389cb13aa079c4e64017875e173c21083ff0ee20c4c18d8315225616c44558c9b07a644d424c84a3021e3024761923302be19f422f83fb07c6005c5a88b3b028e05ec4ae8acd04362ada0bdc4ef02f622c4566895e828f25f44ca8b3112c1029e15c85eb0b9e240c053842107fe1dc418d8315080a02842d884a31936043ca30815f159e059c919856b07f60f8c2b88ad11e2237f40a38f628ae3273c4bf89af132e35a44e5456b88be162c12280168ac723d448f890b02f623fa00bca5907f60f8c5a884ef002e26c404b896089df25b404b89e087c7231446488c702f62352053c2b90bd6173c48191cb082e09d49ef83e3218635cc053858b1dd245a490c826b08be158c0edc7b709de0d2417340a78572) (ReplayFast.packedGroup 6 0x400380e51faa039c8108e1301d240a4812839100ba0c842ba857b205a020c81191d70996201c8c983ff254a409a041c2ef106a0c32038cfd5062e384a003c001017647dc2748070800303a4814902b000212247ea4001a05604e481280011d523f54041805d01d240a41c9832101a202ec0c580c501c2001c8a3863f0dba016c89683bf1c260ddc1bc80eb204e4084024857b040a40b2062c0e920520e4c19080c51c2603ac8108225203a08b437086df228a1b4431c80d5204e0bec1bc93fd049a0d642068fb1085605bc7b840d5817214bc18780d50422401a187c37705fe20b2116c32101d240a406883bf078a21341bb83790aea40b41cd9026818b062c074902907260c8406880bb1b22364c02d86e10e0a0efc1bb837906f60df481382ff26b220b4215822d08d611a42e2930a80b7019c19080b70c5e0c3a000c139204a40ac00090271faa039c810805d01d240a48158393064203449a28377077e016c36f82290da2408c9ea92691f61003670980c5200d00067ea818b01ce408402e80e920520e4c19080d100020efc1e2884d06ee15d4816839b203a089440b800d228a0cd21cdc82d0c3e137468a400d81ce408402e80d10176003431f912d009e081219ac32101d240a40739021072603441df837719ce0f142ba8fd50316039470980bb016e0cd43ae840d09963dc430f8aa3203a1804341870708d610ac9cf836f0b6200bc2eb814080033f540728e1300ba03a481483930642034436e800101ce4084112901d0a5e0e1c3ce438fa3e20d42000c001071e050c1a893b71f61000602b86e10dba18bc003800100d90dc6790839b204d0c8605d91e701d20e7c55c420585fe20b41b88321203a14742638205200d0e7e0728ea91faa4d740ab82ea873705cc4388fb081d33f5407483999d5205e4790837f816e05cc9448fb086e705cc7d84345829e47c2195c05107c90c5e0a18351029645dc790430f8cf6050c1a8814b23e23c8206fc0831c26015c367868f006e408480380df11010bae0bc8f2085c73f5470983510296471479042d98e56012a163c5d305470acc28942979db64ab2140c5ef1e5909a6263831c849313840be41a3873e068a120c3ff0645000e5668003156d05c60b8824106960d1c6fe42419ff60d346fc423582e63b3a119c0610e7508be2e884fe844f128428585d104823e4a10cd0a7032201fa106c2b3036907061289020836f0b5c11941058ba23b3428680ed829a003c2f640cb89ea26ea048c09105fe03b41b9836f0176032c0c940ed81da162c17f81050a923b0a0b8caf31c0104160e092f902e2013410681b701da024477483a70ae6472c03d823100a6057c0ee82d928aa041413982a502ba371c03285628383339c26441718382132404881710432110a0e0c2ff0b56128c849844282e30134076820d1dd2291c12741679e723f0c0b88ff4809b03b467383a726b2162c264804d2546132424b843d080a09cc3fa40ed81220e6c41884a324ca08bc9ac82ff01da0f4412a854f0786342c0b3872a81db20c4932839b26b208bc251809104aa14441ea83e9078603b411a8227038233ac07f81050f0a133c14b815d084d089e4189265045e0e6c9ac84a304aa09241e181dd19d60414113424990620e6c251926526b209541f4822f078608d42a483d501da083496085db04d210142f4841b049109a61e192c1080a17a420d8dc70ae22352124ca7b1b8e231211ac5b1038a042c675422f812208bc10692250a9e2a4a039c0d900e508be1cd935908e644d2113c2730549084e4e189ab059e2912106c54b28c107c6287803083cf01740448395228d037e06f821b034e09220d9c1b3085e519a0e1c0310aa2070c0f393970ab60adc46288db1192231c46e88271185079e01885eb0062070c2a8942504f6096c0f8813109e2156c7b68b2b041a106c33584f903ce0bac4fd420d918a236c46488c7118615dc46b41f1806211dc46280271191079e2da853d0c860ba44f941c3828600c4007888b26ba371a0dac2b7001d06c6159928a832f2a9c2a48cd082f7010470a415180c216ec2f04125838608242a793b0821f47d41f690c0821b0f7c0a840e391de08044834069817202dc1714027882e009c46588d1118e233c10185f5118601a446e850d0a1e236416d88d680d313c406b4027882e09f401382c90596005c454899d125e266a013c27d0bd6009c4ce81a7024e3fac8e68f5c804f105c13e85eb00d2222c013857913dd009e0348579034e044c3438f0b140247b423893df004e4fac8bd406984fa0b940d38fea804f121c13e81a71b8e37d47f18f5d021e0a7402b8069024e04944ce87cd13de199c1658a0108660b94966847106a2059471982271fda0e64920401982f6065c013854b13b626bc00c89d9021a13c48b0875b0d7a038a0cbc01913b20434278813113b645843ad86bd135e038e9c68996804f275400c81b10306006408684f113b2274c2de85df0e9e42043ab87290ea2009c2ba849f0f761efc6c3840728164b7c26981970b06161411783991fe23f8c071947f232106c64ea810d09e200644ec84cb0a12275c29a81b113b645847cc875706561cec114862309be13840cb857d1fda3f541c980e3284106c600c8030830700c44ed410d803227647fa804100c225fc086855b13b620744d7410d8032)) (q (ReplayFast.packedGroup 6 0x66402580490202013c028947101e203a400284968203128c3e340ff81d21e840b440e981d20b9a07dc45d0a8e1d22026c04d098e03ec20c834281f701342878549009628dc2a68341268a034a026d265009a4aa207cd42f1265013606194710b160f440c984a30a9e013412a93a9034612aa061c58524ca03e402681df05fe128c11b947104aa4ecc75580c306de4f7c54340f9894614cc2c2823124c903de167823281d73f0c11a8ff481d328dc506833313b1039625185af0b52098c5be40e1902a0d9c59340df9dde133477140c595fe051c82e834b1c71024e229836707160fdc04983dd06d21a02044c0890bb2128412f888c811302240628a370062213c9a291cb141a27ac4ec89c30916237c109845d066635ec62640dd953a315c4948f5517f9036e5fe857f1731035606a83331252069c5fe40d5927e069c60f40d3941a27644e1848b11be0ccc74b40d189162d42062c2b3023e5094144408981120acc08f850305110226044803103ba077c12f8313098a131c09287eb07d602542d88427018a2b1c2998bbf0099031676193b50b1612542208174811307540448ce115ea17bc1398ec1012e35dc42b84e2818716ac1f581dd099102260188d5c810b179493d81448107509431b805323c901ce167852280cf127c033407188e2090c30840678a76080412e81b680af3ce40bc8ece808b51448264005833a064a000cfd5000a3aa40278001013500ee4a9847a806f143499a400781ea10346be87d4800b0bac0028057080a0bf432e93e6800b000400380451c26121c0029025006e40a455c839101ba10140338377077e1b84317803a80cf03740038487000a000404f93e71d520bfc33d90270c6a0de41854037a04a00040038045092a3f548158051225610147548067029e3dc4206803727ce430c80f802b067205b41b94067a2563aa420280511faa1ccc1b940578002442a01dc67b22163aa2003c4050002108420f803b00ae0e1404180072152143c9cb85ed0b4e019a003c03b01060c4402b8385080a10840a78f710002001c709841f00e601c48128051205610344e5834b205a143c2f384c107b2208485c826111124a24222408380e240942028421029e3dc40038e13083e2a6c042902b081a272c1a5902d0bce020a042c40515360c0401d8057070a108420f80670b9e020e137914a80cf019c216405780760ddc20284211faa053c7b88187000e384c20f8071204a40a455c82bf081a40ac02b8a9b02620c0417f842d088e067417b4057a04a40a41c880d9083e001403589d70106131c28585e7200e512c315862f0d7e015c81392a502560dcc754405785f6079c33f835b044610ac28e861b0b1d00ee0038e13080a10847ea80d9029e3dc420f8071204a0174028866b022200146c993e7063a0be417f902701120e5402b902915720afc206840f081240ac03589d70dfe0ff437290df010609a42f39007243600eca25825b0c5618b433a86c10d7e06e43ae8617093e03dc21b835c810740b49cb857b204208dc1d690a10ba247ca035c50f00164e5c1d6822f1dcd015e00083d32682143c815902d081a0d2c4e540379c2600141c48ea9070a409c02b834b072a0bec1bb8d911b2600dc19e878b030e18ac32586bf0ec604bc1ad80f901f6172c24f8740806f384c0698037000a01aa039c4050baa01cc86180fd1ee203fc0818071204a108420f81571c26020c97584c10bd9020e2f385cf205a0d2c4e5840d205611ec223941b10620e9477380c680e71014039407180a210148c08071239601ce25092eb0ba2107a038c07100a2460417e831f000222bc16c910b073a142c2848857038101c617e80c1067d01b67e0893680cf2504912405b843606fa02bd1a70cf500167ea80051c26050c000807e800b050c033814b06a23c8407e800500ae04f409d81210185015e03380712056052c79083510a52015c0cf90230192062c06c8067000209e4885824f1d52408411480de80af052c790814300ce0e3a006c40515650016033814b1e420d440a1825f2375000605b8001001a3aa4072805b001a3aa40728e1301ce4084002902b1faa03a4814832101a2015c036901c80af015c0c58393102e18bc039406d800202e4041405b8286097c171400d801a3c841bf8fd4801b05e47ea400782ae47b2002cfd5000a384c0728398800b3f5406d8f71030e019c06a8057000203a481480d10f2a40941c8805b01ce4084003862f102e40740e7800d011202148138fb102160012006c00100ce3f543ca902500b6039c810805701b63dc40c380e920520e4406880d5000e18bc40b901d0b5e0314811823b0d920562003c06700020c84074902901a201b40068039000d03160338fd50f2a409402d80e7204203a4814839101aa015c186862b0189036e00080b7020e097c0a040d5800216b42d480b7028622841a840c59c260c840394083839e082201ac1010655001e1388f2080030e7c01a8007204a00047ea805b9d52384c074902907220c84068805b0da61b8404183bf02e60ddc1bc8fb1288a409a041c0e92052121c051842b01060de4813843d06e5020e05b81790cfe0dc201ac001064203940738e13204201c406d80e92052000400390251faa039c81083910642034405d862b0c6618d434b86e301060f14243876b2046183c01a40838d82) (ReplayFast.packedGroup 6 0x16bc13582b300460b1a031c19b04ee50da02ed3df0742169453080710ad9011e00283d68073255c07c80c101c63aea003c3b924650016023850f0062001c023850f00c600e40918005218e1232003c00500c6001c01c80470a1e1424193805d083201ac07980dc80d700e4023850f0a1228dc20c80d501b5017601c80470a1e142451b80c300ba0ccc4228419183e24fc4098bb680bb00e4023850f148a001401c80470a1e28f402385090072143c51b80c3093e13c426987290eee1c94397800700ba018c0028f9d15d5017600380470a1200e428785af0b4e063c1f783e900c60c7c027800507e2407c02880ff1f3a048c1ee90c70249011e023800700c601742208471000e018c02e804700d600bca3c406b800e011c031805d08821254003806300ba011c220846f067e01ac239845f27ae00e40028ee90b163b9c12288791cda014c09d831f08320ae403280be808f0bfc023406b80c6001c02e806b1cda09b480a406b80c6001c02e800500d620c424a844080d7001c002849708de3b9a02ec3e92519011e03180052126390c24b4039800a0184031804b268a131c04f40158bba00c402584c7000a065400380150096014c1f48edd00c20c4c6289015064e106401c8ca31aaa346c4ac8c4106663d4a01cc00500c60054003831305824edc0258b6307d201845e98743122203dc4824015800e018c00280150f6a065200ac063000a2d040308be3272200140318cdf150a03dc0dd4007823e022408181070276105c044810300c6407c996805d00d600147b98107002a001c0978047013604e40368039015a0d2c4e940ad9ba210346dd4039899a0ccc06f8f051b86052401c406d93960d2c6e68dc3099a04aa02ec0630112040c083901f02764cb40448103020e011c0358063000a3dcc00a80ad0276001c09789cb06960174036893b099a385a02ec0890206041c0358063002a0172056c007025e040c0838063000a3dcc044806b008e04ec05a834b068e0ccc02e8955128a24c40568357081a377202ec0890222011c02e40b58112040c083813b0222018c0358047000a00e402ec0e71b8d00e60858923123a24644928917093e113c29c88a70a49001e09783290206041c03180051ee6022403580470136121c09d8139082e0c7c17c8145002a1d0c003883f00ba042c01c906c80bb0ccc1a48955128a24c40568357007310347cd4007800e272a00ad0c3027a4c0c2e9822a800f01743a1806d127624f43cb892d20da40047228f9b066214e40c5803901b203d43618007016a079400a4145a1863dcc7a58f390bd2486c0a387430289051e147813c828b3194036412f825e022408181070276472c07390548277018c11785d1082e2e4490d828d010504be08181070112018c040812f045e174420b8b91251a020c861828d050904be04491cb027204bc07380470206041c03180051ee601ac8278fed1c5a052c0858065254e05e476441398112040c13c838c825f02248e580e71e69040e08180888257344c68283571979042e48e892506ae245a060c42312ad02260318089009600140308ec1013f09cc13c8490811300c4035809b00c600142ba809f092e3e74336808905720b943e98ec70182412a04fc2bd006234c47ce809f128e33bc0898e2e813f3e7404f8f7b1269027e4fe8f9d117501ae03585a5099209cc035812b0bae106403185a5218616a49469015000a01548429351013e042c264412b8832018c20e8005032a496c7d5848c824b3b5410e406b824a018c20c928d00d5049620c8063024a16b490d4125883a018c029804f094a10649f3801b000a06bc94682ad0096128432c80e8820f014c264404780c6041c08f8047099216b42d280490832486a023c11f00f6011c2c583d1214d047e2c1809b092d041e04d8079092d030656080971585026e060850f0136154427284950b15026e060850f0136001408380e7272d041e02a8106818300c400280630182047c2848174823f498c031809f01360014083819d00aa39b4139810b84f21fd2083d263233a1e42060c5dd00620014031804b01820184272858b233a514c0ce827301d503060028509074601545ae409b818202f42428031017a02cc28782dd2416162a035c4c904da16c2031c06303e20f2c03193df27ca3b4c98f80051235018e76983cb00c6143c073806a80c7041c736800500c64d4404d4063820e0c541e58ed3000a0d7c2128e6d07160e9477384c112560bfc41e931f26a246c403183191a2e29fc2ed8fc9079a0b32083ced307964c7c002810707160d7c17f883d0cb60e9426284c700a624ac3c88ee720de32c40ca87d304f2189a083c3cb2286131c2c541038b4a039c2f6410185ca272c10a80c481cf503c0da40db99522ff43c48b988187170c2e48d20817f272c06d8ca8809b02fc0608572800b013400280c301ce026e18c809a818701342a7824f000a0f2c1c583671da6152c931404d800a0f2c02680c307160d9c18a86f70a1e152c769854923ee15349318485246e067408089cb060a012c65482b5173104060ed827501e3201429f81730ab1030e00284a306220c5437b850f0796152c769854928e20e1c299880f25fa02dc931842503d200b40e7843f0b4e0b6493c939d1322270c4d582391489013600284c70ded001602681df018615242a68341009a))) (q (q (ReplayFast.packedGroup 6 0x234446c8333082e472c1fd8fec804f00a446f8027000a006400a850511a216fc461809f119100a601480a911b100a601380150052238400388d30be6001400c84fb082e233c22688c301ae2322014c027082e024c46688cf005202a6106822e8053234400a80270c02001446c8333018e128c0c4802911a5024e0138005003217bc4688093021a233a049c417004f024c00a88d511a2009c054820d11920fec11788d923960ccc6c48d8b0f7102a62a088c2812702a446f927b0ea217bc04988d511be16cc46183bb062a2332049c0930cd602a446688c311be151ca06409391be00c4470927b0eb21c4c3a886e70cca19ac46788d50b66230c46483fb17162ffc94c83af11b6024c46940a980622382052c333002902762a288c28113106c0828083856602c2013c0190a1e503c00c80230032022433580270a1e00540418a3913fe27142e483330b6e06ac07685a70b4a25e425790c508c21bb43738a1b229a1c3c51f932b03a227b2041c0190a1e020a04dc1ab12f90226013850f083600549ae80892396517c18a83fb02e244d409f80831472264c4708333024e3d82044c015062612842a883150046152418d89ed147e0cec34a8a1a804f143c3008465004e39b42e884a100a6027420d8313062a0ffc00a802326ba2e44044879f0135027601382970045009e287940f004d026e28780250016424c1d6803a811316c40e2826718a242e405983d4804f1804287802708364d7400a91cb07f605c418a83af14b2005c1e4402788ca19ac77e86e7218a260c30e89b280332704044898f004e237400c8a23135235a450540279352009c52082b7013a046c08b811d13f6275c00c8a230b6e0444044898f04ba270416585f508ae009c52087e704de09e44ba83f921b627a451d809b16da0d94516822f0b32074c1fe81ff175d02760138a41056e027420d89fa813b25d4044898f04ba270416585f50032288c22b89d70fce16dc1fc90db13d228ec589809b145a306413d898d2552285c1a9816124a61aa4a15409b9382006451189d712ea0fe44f485b70356115c20a94131daa3dec22f83dd250a285a044c9c11416006451181ab08ae009c52085d30566097c3f38089142e026c17986b50d661aec37390810e26181c9ee8a4308be4e5c45482e1135217d404e928b049225d415583e71e4a48f41508d15145a19cc395409d8032288c08892890fb20f0c4fd409b804e29042e982b304be0b2415382a913520b3c5219397115209240d083452515022600c8a2303564a5c38786fb22de26a2013c019144617740188a431416119401380ad0e9e42044e08ddb1351009e2ee80311486282c4c7801914461dd44e04019814a27044c78019013a23740548a170062290c4ba841913f602249be84671415006600c8a4308ee02944c789c10b9e003c01385ec803302944c789c10032237404d89a881bb054c90640db8602090206cc4a1039902fe22e80be81ab12b442040c3834250d2060c5af026902fe2a38382816b014c53e409b8152285c0b08451014a263c23b8a430136282a054c41913f626a4054841d148102a62db89c1000e290c2f780a5131e17740088195145a08e402589e903aa25d40448220814b02940038a430152237420e8a41138201cc4d440a9938202940038a43013a069c4d48a0b271a105c35a88b513f502960528a43006211dc46e841703f1029650b8451138226a40b082cf2452282a04eca410062290c052809d13f502960188a43148202945208031015241fc50540a992ea290c2f785b30ea603ec18a89e8814b28b400880411382069c3d789a8813b116c93d87510dce504200cc1a7003101869c690e90c89006650582d5268e1adc34e85a31351005600a8061041a0062030c061135d020e2e780ec80c300540d581a7139e10744654015922a276400a89c700c2275429c845d02a2060a030c01513b201840ea802080c3276403089d1002a271c2a18eed13a612a40e3825f02f6176422c844f0b6227241f489cc80c3276400a89c70b662454251809d12c500564ec89af0106273c01889db002a45843a88061000a274437e845b139210644cb89cb09d6232a030d1610eae188c4b189af0d12275a00ac9630062020c4e789af13b216cc48a804100c20044301851d13a2005405289d70ad20c5403683051d15020e24389d90062276c4e789af0356193c4cb40238a1602a40118313010502b60209160815339b41888226813f2f242ef409d8152126c055409b85ae48a2044c247131e215c0ca80890a8a1584065809b014a2a3c83d806d0ea2027450b409b90ae022410b8247131e17042ef87510d4641d44d44089848e263c42b809b048e215c04f89e901121164a06409f832a004406580a5151e01b47bd8a16813701c4044c031148501c62e0832f0bbd01b61b3855e80d7091c4e240638e860a4c608405da2aa47b40d84023844e4e82003d31d004615942b3805d08e2156c9ef83c7000e0f6a02ec02308e209fc0cd84451256154405b812880474c7423893df074200c4454802307a231f40cd82de804711c401888a90b9e4f7c1d08c0100ba018c035802304d60a2c2d883f102d1008e018841708e24fac9ef931d11520e846008063078e2d3420e85cf04d61b1c2f5825f004501ae23893df006222a41d08c0100c6107420b85cf2832) (ReplayFast.packedGroup 6 0x107a017c09d0082009c001c00312ed00ae3d68424803f3e1c00f825f005600bc18382852395030e27d865f000a006205ac9c3148a069c5fc40b38bde1482058c00705c90236287808c815b02b40d481a7184502b648681ab128502a627b8a14814f444c4b54057a6ba015c7fa40a3931628e45038a1f024e167c23285a11bf5015e021815700ad026e89e8218811f14d4843408da54217b203ad0750e9a0a1a037c0110a8a01bc02081d500ea001c12c4089800e289a03ac0410cd6115c003856f144e0fec4dc87af134101be25a806f002201042a28e1508ae001c01080750ea21c6c32b866b0082081c5138137144101d60039161144d01be2a2801100823854228866b1dda2c9403785df0b7213540c0406f88ae15143a8871b097612643358207143e014c19d4069938606ac512405d9386291460d8a2480932fac5ec403f8102022c047808d02c64cf43f84035a5061ab46904031898e4b5a016c5830a59001e018802d08ee001c159800e800f00b423b80070062173c9cb8417006a097c01f81b114de118c09090ab287900fe016847700624e5c01a825f00ea173c06f82a304920dac4034035806200b42e78035082e00fc02485ad052101260168031082e11dc2e78ab3006900fe018802d006a173c20b8007007e09bc9758888807f00c42609396806b00c401684770b9e27749ae80a2805b00c42e78035056e00b40ab803f272e01d402e81c304f614541309237009202e405b80e512b501760188035056e4e5c20d80b4807f1f3c02e402d806200d42e7841b007e02b401f8031006a0adc2e7822f00d200b4996884680d300d401882b7272e106c05a8031006a0adc03a803f0b9e08bc12f86a5083606c40b4814f10ca0aac11f932d25fa07b480f81e306c215b201fc031006a0adc9cb85cf015201bc01f8263022e057413d80c323dd00fe0188035056e00fc04d801500de08bc05480d7014e4e5c278841b0cd601d405883af104203bc854834f028201a40448f7e816300c401a82b700de4e5c01f8015045e029c278841b0cd601d412880b1076e27cc4dc896d09ae2682058c66b069e4104044c1ab011101be01a806f00620adc0a7813100ea02a406b803f014e173c20d809b063a2a6c1b180b10c1e16441db828280df01d40188035056e4e5c28a80a900de070a054c0350152045c08d8031056e22a406b803f014e173c20d807504d601a405e8821033602cc13c914b0522486c019822f101e187c7e440b38b5e098400a809b18c6112405883b7035626d45cd8dd5136d02c633589f31342340450889b90dca05840d2409b8136261a054c031115200d415b85cf169e057201fc03f002901be0ae81c91145016e037812c807f00c401a82b7007e05949cb403f814e00c401a82b7272e173c20d807500b61454056831d007e15941b185910152201405b923680b713c415b8143098e3f3402d88050c52055c91c9237076e0ecc13d8fe30166432c53f8aa480b70f4c077909f07120ddc7f18df500b63a4a053c075003100d601a80e3001d02763a18026807f3c6c1cb81c2806b02c40189397006a142c098807500320edc01380e3013a13c405381ad2706039c093803f1409039e01880e3006a4e5c2858989007f01d400c853d0162009c01880e3272e00d4285809d02620edc05381ad09e21604123803e814f006405389bb132a360429e887681af039c018403581ae038c04e80ed26ba009c01a8dc681db00c49cb8421098e101413d40e38062173c159825f01da037c117928b01c60a9c15582e123e103b6018825f05664e5c2e78075086a0a8a073c2bb272d02c605889b881c700c42e7932d21fa100414e40df80620acc117939704be173c0ee84c3265a517206bc031272e01d428a40b181ae02c44c340d781ae287c01882b304be10d49cb40d78fae00c426580b1130e0acc0418289084102c64d0802705960fec17986b70d3a19145014089a19625b2043c087011102a62e7847c8113238c0d588e8810f069c47b407580620834018808900ea455420d80b080eb00c40448043272e021c1d7850f0a9602a420d847702ae09ec2d782630aae035c03a831d0886056a06bcee50d9222a2054d35d0111017612f82ab02a6017204ec88b0061022601893970a1e173c04480d70139022604480ac813b00c404e8483080a02a204ec54b00624e5c287809d09e219ac4fa87d113f102761fa8031272e143c2e780ad013a035e23b89dd179e028a058c031272e143c53b40ad84be0a4496b81b0813b00c41fa93970a1e027405680b5036102b61fa809d006217540568855114622a2056c15d084102761fa80310b9e0272054c88b0145021e01893970b06021a051cdc7004d021e01893970a1e173c0438405013b09bc1484075863a48dc03a80a306c60c8a039cb830a3d009e03980a9020a00a4101802711ae237c018801111c2010404e85268153236400a80290406233c01388d705b62342039c02711ae006403983fb119214f401482030b6a13cc12882ec80e7009c46b80190052080c467807311c217bc17480148127140400a4073803200a4101802711ae14f4467802711ae16d400388d30be61d9c37690c511a100a601388d70052177401888e11192004403988c68053237c4648015004e235c2da8029003214f420b84a711a900a61068015020a)) (q (ReplayFast.packedGroup 6 0x7e00180070026001451389930356005c6b240138016001c0098a450016001400184b71322289403482d51b821dec3bc86bd0e263a8c17a40139386002e002850f0026001c0018023001613bc02a92248027000c00980070046007c9da4021800e005a00fc50f00264864003929b003e0244010401f8026143c2a78eab0046472c91c9219000e4a6c00f80c50029007e28780130946153c75580250836008c8e592392432001c94d8005029a169c0e8801f04a5009601180132432143c003929b276a49949c4850f000a024418a84208043143c9c49264803f0404062866b04a6112c3b282c5004a0b442308a1a8027004c287858b00f20014001800f08420c542029135027e371c0144013800e143c0e580230026162c1d0841b056e02340ee91e9002e07dc172805526a220c402381172466189a00ec0032565004ea38804c801b0b0c2a3854119c50026521806b12f1000e00a8003001200740048003029e00241588003001a014c0f08a77247a106c06d82650a2e197c0b3400d80120ac45cb800d06220284001825f2296174c18082ff0626004c0998007055a51e48058b49003e2d9c13c848d00823f0c76781771e71007e001800904be00348a585d306260c44099830105fe51e45a480072016012c246400d800600241588133001a00760a782cc80270ac4099825f000e17642509015229608bc00682cd009603041c083cc801b001c26380130e550026004800d0006007412f90150566127200ec4a10bb2097c80a914b0212007413d84c70e5648f4045808101d500762018ab28027520c9df803e801300342ec800304be001c004801d003e4a2c02880fd0522100c2d880130509007e006800909b2097c00685d922960024159851b0b62160c00f83ff09a1007e00482b30a3600342ec85490aa6097c2d8914b06ea0fa4212401d84e6097c21a4009801a176400f825f01aa00248a5802a801300340048555003a44ac8b4858a803b003400e800326ba0a5400f80090a924f242d58303072e176470d923d084a109c3d480210796076a010d23d000e065c1698ec3004200e415e83e10b6a084c05a4009800e003400f800304be4d7406a801d08da17648a5802b052a4f2425493d9072e16ac00382511c361ea40138063013200248d5402b872e076413d401d8bb24412006c00d01060074006851503fa4d7400392310056009c00c8063041646ac10980850eb61af4017803d04ae26f2017c0cb146226ec8b589a2805748c400e800d0a2a07f49ae801f00ca44ac248400d803a003400384a3018d003600e800d253a4d7400e800d003e097c0038065005609ec262803080570074006940f2461003628c84c70982174c00681b0803b000c00e80330056143c0174033803a000ca078c13005f00148c6401da6ba000c00f801d281e00bc00280330092019491e912b0fe9012614c81dd098a097c3188867017a07ba019c25f000e09ec0258293247a01240b8912b0426189a017c01d281e000c12f8007005e0a6402785d5063a10a407080331111013e001802f05320074a07801f04be4edc00383ff084e16c4139803300424d140744033902a14ac593402f803a503c9ae801f2516019492583cb084d007600e802b8106145a00ec4c70096143c0028a370852007c18a831b0142034a001c05b003a0acc01780030a2e146400284268007007413a85d9005e0074159805b04be001c00191ff28ca136c24e85b0800700ac019802f003a0acc02d935d009e01640138abb10ae152484a800280b3001c8379483059213c42d9804b0042146c2a48be300de01642f28d070ea2102c8b889b880df1e4c7694059810e01bc447404f84be00bc27094648057097c2ec914b005e0074159805b000e022c027809920de51940f984db005500be02d935d006600bc12f80590bb2452c04e8051080a139a017c08100b200cc00e82b3005e01cc9d0846c80e7014402c803300b6097c73688910232100c142402f803a0acc02d801f00b2035401993a108da1524107825f0bb24d74003802f093a19c2017c2af20de47fc04c802e80b30074159805b26ba016420280730082197c18d80c3004e0c5402480a101a101ce02c805b080a4d7404e4059803a0acc02d8424806709cc00e40319546031c29683a10252214200ec05b04be001c00e85d91dbe0aa40f994830066016404a807300624c0a019d14b04f601440678b95006612842ea409583e6176412f8059084a01ce04a81c8803b016c12f801d05520a942e9817d246209ea00ec05b04be01cc00e85170a322d9c0028f5f04f50076192825f0ba60aac9cd9103003a09ec2028b9480e74c0c02d935d004e48c46e34047915e011c1ea405b800e037c837809b0562036414f8001290617642e985a523fe0264071805b04f2057202dc2b102860644264856f0baa197c191831d1c6a406482181eb00e6016a06fc0d90bb2174c06f80e38a2e14645b380050ade107a06fc2b1054a03642ec85d30b4a037c84f923900ae017c2c5824a81bf03642ec82b10ba616942d3801f00ca44ac0ae811d00a2045c13c829b0992318c32f82ad01d5030e02080c3146d036643282b104be0aac11f80072906007c837832d1bb2026c0ae811d00a20a4408b914b063e03643958033115e16c4060809901be10741c683d901e1037e28c80d7800a) (q (ReplayFast.packedGroup 6 0x4e02a80c10026008e01185ef013200a400485b5003e1d2c36c803f136a01dc2e28e0f012e440422f801106a606f201fc0290132002401f81a7004e00242da8007003e106402e40238bde026400485b5003e01ac0408787031a01b420c8026802700a400480550096013400980230032024c3374013809a028400485b50182007c2f78013136a3a2c04640138b8a383c0099100809b028400380090b6a0132025c0550052001c00485b50096027c032804d809a019c2e287bc80cb0154025809f0012001c2da805d00de018c023404b8a9202fc052804a80ab001c05e403b90ba012a00ec55d003a032c01d804f81960042017c12701c9009606490ee803f013c00c80250052007c01785b7000e01940018095016601c2017c0070b6e015428e8029003e0274a2685ff0d361dcc3558003013a0254745806f00a200bc96f85c700e90156003805500ca00942db801f0052021ca3180ac80ab009401185b700de00a404787731b820364001805481b300a400f85f10bfe1aac0478773059e16343de860906a6165c22f93c102be058401840b38b8e1ef2027c00700de0124059800510da013c023801f00c7001c04e8005001200a479287610ee645440018029012a014401792ab00c502ce6af8024815b000c038404f800e01bc2f78025009e1164056406384ba02cc9dc83c102be0364011401f803e00242a28048803f018c001801f004614ec024406380c6006200fc549003d018e2ba800700c6026c2a0806b00063e1402940e7a68a35d2045cfeb1c5610cc0a591c51e65016e02d808a81cb014c04b808280c7019c2a0806280b7016c79d89b481c7018404b806681c3008c29b80bd00b9037e0d58d6c81b7106c0134091931600f601e801880b3024402c846100b5007e005801e8023007400840d9819600c200ac3470029035e1a4801481ab0d3400a40d386960052068c42b0901033e215816a8063111401840cb86ce00c2054c3f100610036180800c8053032c0548419000e000c013806f00a2012c0238029005d032e22d8024818f11944da401f803e011a062c3b10029030e00380590f0e0192004c009145d0306004817e803f002400f4035801200d2034c00900d10176004805c815f002405740bf801228da05ec009042502d6004848a815b002424640a9801212da053c0090c1902860048692813f002439f409d8012213a04dc00910ad0266004880a812b00243e9409180123d12046c0091a39022e0048b54810f00245c44085801230b2041c009168502060048aac80f3002465f40778012302a039c009199901c60048b2080df0024522406d80122b72035c0091511019e0048af880cb0024622406380123572030c00919c9016e0048d2080b300246a2405580122c32029c00914b9014600489aa809f00244f5404d80122b2a025c009141901260048976808f00244e1402f80122642012c00913f9008e0048a3c803b0fa4018401380ee00c2008c441006100362018a9a8013000c008804b098e00340048011004a004c18a80070d5e177c3a985b30032007401189c512c226c42f780fa8047006435785df0e9e1a6484087510d461474026809f097a01d44af401d92fa027c4ae400d804a004400a84f10a0a004c00c4009801a0024008804b004a007425180072546043a00ec011098e012a006c009004600940038549003a1d6c35e804f002200942a480090096077c251821f001a16bc2d48c59047a0db40178030801301440088023000e1abc2ef87510dce011c2ef875b0d7a112c178913b0011011e012804b000e01540368052804700440258025000e011c2ef87510dce012402889b3000e0154036802280ab128c0c48053822a00c2028c0110bba035a024c007008e005400889b30bbe1d4436b8053000a012402889b080a70cdc0c289b080a345843a985ef0b6603ec4b0404f8022001452c940d009e151c4ae876d12d9013e4c0876d13c1013600c809f12f100be0038fdb0bbe1d443738115009900360088007002a00bc027800d0a12001400e87510eb21b5c389804913da151c5b98ade809f001c026818513d9013600389fe809330345458c2f076202fa017c0110096077c01280070026486c128800d001216e46cc853116ee0c248b24011802200ba023c5bb0b822c8a017c02f131101060138017086500fe2da854517f100f627d8014801f000c007403387660052018c031143200f44f8803f056e00f400a8007143617bc019815505d2006401b80a9097215144b540338066284a01fc03d0006001c50d89b713e205544c28027034e044c6769346807b083420d8417000e286c23d80ad1fe64bdc508403985ca365a019c0330006001c50d8019130a26dc0538f84806700c40058a188063000c0088031005e2d62018c0330aea00c2019c019002a14140038a1b0b7626dc04f896a8063000c0038a1b003200144db8a111bde2612017c27d002226ec13e8011005e001c518402f84fa065403885dd10de152432f402b82ae010c3fa4029834e0182012c0030329004e2a48012804726cc22d886307ed007e0028a37000e29144c882d500d225dc00f8a1905ca26ac0338a3d0472122c9a28e94803f01a40038a4508aa2892009c007003e271400f80130006001c00a80231379007e0098003003e001c00a881d1316008e27e80170e75) (ReplayFast.packedGroup 5 0xa08340018005001600642e880010f0a07d497a822f04c2003413d4001803202c400b800b0002001401b8015001238ac0098007003a48541e98821208e0e1491280d320964134007850b002229da000c001000a00dc009801d245a0f4c1c4801a803b00540048e2b2092035406b904d02ca411a00dc0151d8e40fc0d99012803302c400a80192396411a00cc0b1002a002471580170026035c002800713ee028c06d40178016132c0fd80b1239600540048e2b0996001c823804501ae00b4824400b8162032400a800b0012022c013400b800a106c00b80cd019202e400a8013000e0024715802500160f6482480d723ce411a005c005002a0024715800b020a0d0482380d720920c742ea838502d200c200bc0cd01920054009800701a202c4007904a80270054002841d0006001c17280270026000c13c86d5241a252200ac0030041004e0018007002e004c0048003000e0b9400a827b04c604f441b8026802b004c0048003000e0b948dd804080271074002400f800e003c2098a02801f118423380888013003c84f8008801f08340024009808600248f6807d00fe006c05b81690fe9002691b8005016e00242f38157001e09ec01580cf02d202a48f781c8801f48ec0154009800a055c00485a90bd90026002841d0006001c13d805f227a01ec2c585ed0176291c06e85d10682002404880568013000c00382e5087629ec01e8a070eca227400a840d1f210016003806f0092007c0098009001e001400385ef003a117c02c801106a64d1400c8073012e02ac0348d6c80330064024801d00264d142f7846500f202bc06280df1005006600e8009001e001400c401d800e02f4004800f000a001c001803521ca1dec3bc86bd0e2601a4004800f000a00a4179848f0109006606380848027002418a801e801f094404d80070012007c18a800f0bde038c073400f8026002400f8315014e026c00780188027094404d8007000602f401c400f800e00a4001800f00ee01841408082801f00a401980b526950026007801d000e027405e8023003a001c00485b50186150c030400f803e004c0038003017a0b94017803f001e411c85a801100a200ec037402f800e007400182e5017a000c00f93450832009c0078dd71d8e3e0c01780ae803b001c0018047003a0164004804d0a8a012a026c06700d601b430e80528097001c01a8047003a01642f98029002600242da871500b61bcc1aa401d801216d4003804701c2001c00f80bd008e004c027801d21e2197c8e5851720c1011e00380090b6a00fc007804b00de0124023854500c5012e04d846d0a36075a01fc419003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33263 : (runProg 6 (evenMask 217) (s33263,get4 s33263 0) p33263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h80 h84 h90 h94 h98 h100 h107 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s33263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4248 u86 86),(R Z7477 u80 80),(R u1 Z4 1)⟩,⟨Z1032,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1032,Z1032⟩,⟨(R u108 Z2166 108),(R Z5598 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3211,(R Z6791 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z194,Z4580,Z194,Z194⟩,⟨Z1355,(R (R Z5241 u86 86) u96 96),Z1355,Z1355⟩,⟨Z2451,(R Z5684 u100 100),Z2451,Z2451⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5422 u93 93) u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2678,(R Z5789 u107 107),Z2678,Z2678⟩,⟨Z3739,Z7065,Z3739,Z3739⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5091 u20 20) u84 84),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1949 u34 34),(R (R Z5513 u93 93) u96 96),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2904 u64 64),(R Z6193 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨Z3931,Z7243,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨(R Z1102 u30 30),(R (R Z5174 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R (R Z5624 u96 96) u107 107),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3333,Z6822,Z3333,Z3333⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4660,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1386,(R (R Z5259 u86 86) u107 107),Z1386,Z1386⟩,⟨(R u121 Z2535 121),(R Z5703 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6946,Z3589,Z3589⟩⟩,⟨⟨(R Z488 u78 78),(R Z4843 u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z5441 u96 96),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2729,(R Z5816 u107 107),Z2729,Z2729⟩,⟨Z3782,(R Z7097 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5535 u93 93),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4030,(R Z7293 u80 80),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4448 u96 96),(R Z7692 u28 28),(R u1 Z43 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5190 u20 20) u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5649 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3385,Z6867,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z326 71),Z4732,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1469 u30 30),(R (R Z5277 u86 86) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u98 Z2589 98),(R Z5724 u107 107),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3642,Z6987,Z3642,Z3642⟩⟩,⟨⟨(R Z545 u107 107),(R Z4875 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1814 u100 100),Z5459,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2787 62),Z5848,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3833,Z7152,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2053,(R Z5562 u93 93),Z2053,Z2053⟩,⟨(R u57 Z3022 57),Z6734,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7359 u28 28),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4510 u100 100),Z7780,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2402,(R Z5667 u100 100),Z2402,Z2402⟩,⟨Z3447,Z6896,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4767 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1598,(R Z5299 u86 86),Z1598,Z1598⟩,⟨(R u119 Z2646 119),Z5750,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3691,Z7039,Z3691,Z3691⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨(R u119 Z2865 119),Z5959,(R u119 Z2865 119),(R u119 Z2865 119)⟩,⟨Z3873,(R Z7195 u80 80),Z3873,Z3873⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5141 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u57 Z2089 57),(R Z5582 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6761,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R Z4172 u20 20) u84 84),(R Z7432 u80 80),(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4328,(R Z7502 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2204,(R Z5605 u96 96),Z2204,Z2204⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z6796 u28 28),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5245 u86 86) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R Z5690 u100 100),Z2463,Z2463⟩,⟨Z3524,Z6927,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z428 65),(R Z4825 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),(R Z5426 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2693,(R Z5794 u107 107),Z2693,Z2693⟩,⟨Z3756,(R Z7071 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5096 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1963 98),(R (R Z5519 u93 93) u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2923,(R Z6321 u80 80),Z2923,Z2923⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z7252 u28 28),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4404 u93 93),(R Z7592 u28 28),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5631 u96 96),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3341,Z6837,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z308 7),Z4674,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1390,(R Z5264 u86 86),Z1390,Z1390⟩,⟨(R u121 Z2544 121),(R Z5707 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,(R Z6961 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z512,(R Z4847 u100 100),Z512,Z512⟩,⟨Z1765,(R (R Z5445 u100 100) u107 107),Z1765,Z1765⟩,⟨Z2744,Z5825,Z2744,Z2744⟩,⟨Z3789,Z7107,Z3789,Z3789⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u71 Z2021 71),(R Z5541 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4046,(R Z7298 u80 80),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4460 u96 96),(R Z7736 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1203 u20 20),(R (R Z5209 u86 86) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2347 u125 125),(R (R Z5654 u100 100) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,Z6881,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R (R Z5282 u86 86) u107 107),Z1553,Z1553⟩,⟨(R (R Z2608 u118 118) u122 122),Z5732,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3651,(R Z6994 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z551,Z4882,Z551,Z551⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R u119 Z2852 119),Z5857,(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨Z3840,Z7160,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,(R Z5566 u93 93),Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z6739,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4152 u20 20) u84 84),(R Z7398 u80 80),(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z159,Z4526,Z7824,Z159⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5227 u86 86) u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2423,(R Z5671 u100 100),Z2423,Z2423⟩,⟨Z3456,(R Z6902 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z364 71),(R Z4777 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5303 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u119 Z2656 119),(R Z5759 u107 107),(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3710,Z7046,Z3710,Z3710⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1908,Z5496,Z1908,Z1908⟩,⟨(R u119 Z2872 119),Z6029,(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3877,Z7203,Z3877,Z3877⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5145 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2115 121),(R Z5586 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3107 108),(R Z6769 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨(R (R Z4182 u20 20) u84 84),(R Z7442 u80 80),(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4342,Z7520,(R u1 Z16 1)⟩,⟨(R Z1075 u93 93),(R (R Z5165 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2210 u44 44),(R Z5609 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6807,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4628,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R (R Z5250 u86 86) u100 100),Z1372,Z1372⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5695 u100 100),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3546,(R Z6935 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z440,(R Z4834 u96 96),Z440,Z440⟩,⟨(R u98 Z1744 98),(R (R Z5431 u96 96) u100 100),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2713 u100 100),(R Z5806 u107 107),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3760,(R Z7077 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5100 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1984 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z6409 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4002 u100 100),Z7260,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4420 u93 93),(R Z7633 u28 28),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R (R Z5182 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z5639 u96 96),Z2310,Z2310⟩,⟨Z3355,(R Z6843 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),Z4686,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1423 90),(R Z5269 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 Z2551 121),Z5712,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z6969,Z3613,Z3613⟩⟩,⟨⟨Z519,Z4854,Z519,Z519⟩,⟨Z1771,(R Z5449 u100 100),Z1771,Z1771⟩,⟨Z2764,Z5834,Z2764,Z2764⟩,⟨Z3805,Z7126,Z3805,Z3805⟩⟩,⟨⟨Z811,(R (R (R Z5116 u20 20) u84 84) u96 96),Z811,Z811⟩,⟨Z2041,(R Z5549 u93 93),Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6721 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R Z4132 u20 20) u84 84),(R Z7322 u28 28),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4472 u100 100),(R Z7749 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5214 u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5658 u100 100),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨Z334,(R (R (R Z4759 u20 20) u84 84) u107 107),Z334,Z334⟩,⟨Z1558,(R Z5288 u86 86),Z1558,Z1558⟩,⟨Z2633,Z5739,Z2633,Z2633⟩,⟨Z3663,Z7006,Z3663,Z3663⟩⟩,⟨⟨Z580,Z4891,Z580,Z580⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5475 u107 107),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u119 Z2856 119),Z5863,(R u119 Z2856 119),(R u119 Z2856 119)⟩,⟨Z3859,Z7170,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,(R Z5572 u93 93),Z2076,Z2076⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4158 u20 20) u84 84),(R Z7406 u80 80),(R (R Z4158 u20 20) u84 84),(R (R Z4158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4544,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1322 90),(R (R Z5232 u86 86) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2430,(R (R Z5675 u100 100) u107 107),Z2430,Z2430⟩,⟨Z3472,Z6906,Z3472,Z3472⟩⟩,⟨⟨(R Z386 u80 80),(R Z4799 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5308 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z5770,Z2666,Z2666⟩,⟨Z3716,(R Z7053 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1920,Z5501,Z1920,Z1920⟩,⟨(R u119 Z2876 119),Z6049,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3881,(R Z7217 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z943,(R (R Z5149 u20 20) u84 84),Z943,Z943⟩,⟨(R u121 Z2128 121),(R (R Z5590 u96 96) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6780 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R (R Z4200 u86 86) u93 93),(R (R Z7448 u28 28) u80 80),(R (R Z4200 u86 86) u93 93),(R (R Z4200 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R Z7529 u28 28),(R u65 Z20 65)⟩,⟨Z1082,(R (R Z5170 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u108 Z2281 108),(R Z5616 u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3322,Z6813,Z3322,Z3322⟩⟩,⟨⟨Z270,Z4652,Z270,Z270⟩,⟨Z1377,(R (R Z5254 u86 86) u100 100),Z1377,Z1377⟩,⟨Z2507,(R Z5699 u100 100),Z2507,Z2507⟩,⟨Z3572,(R Z6940 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u90 Z476 90),(R Z4839 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u98 Z1757 98),(R Z5436 u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5812 u107 107),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3775,Z7084,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z6527,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4020,Z7278,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4432 u96 96),(R Z7647 u28 28),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),(R (R Z5186 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2320,(R Z5643 u96 96),Z2320,Z2320⟩,⟨Z3373,Z6851,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),Z4708,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5273 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2581 u34 34),Z5716,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3617,Z6975,Z3617,Z3617⟩⟩,⟨⟨Z540,(R Z4869 u107 107),Z540,Z540⟩,⟨Z1789,Z5454,Z1789,Z1789⟩,⟨(R u62 Z2780 62),Z5840,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3829,(R Z7135 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2048,(R (R Z5558 u93 93) u107 107),Z2048,Z2048⟩,⟨Z3018,Z6729,Z3018,Z3018⟩,⟨(R (R (R Z4140 u20 20) u84 84) u96 96),Z7344,(R (R (R Z4140 u20 20) u84 84) u96 96),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4486 u100 100),(R Z7760 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5218 u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2365 62),(R (R Z5663 u100 100) u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,(R Z6891 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4763 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1574,(R Z5294 u86 86),Z1574,Z1574⟩,⟨(R u119 Z2640 119),Z5746,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3675,Z7029,Z3675,Z3675⟩⟩,⟨⟨(R u108 Z588 108),Z4900,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1893,Z5482,Z1893,Z1893⟩,⟨(R u119 Z2860 119),Z5869,(R u119 Z2860 119),(R u119 Z2860 119)⟩,⟨Z3863,(R Z7189 u80 80),Z3863,Z3863⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2081 u100 100),(R Z5576 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3059 121),(R Z6754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7418 u80 80),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4564,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5236 u86 86) u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2443,(R Z5680 u100 100),Z2443,Z2443⟩,⟨Z3495,Z6915,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z401 1),Z4811,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1659,(R Z5312 u86 86),Z1659,Z1659⟩,⟨Z2671,Z5781,Z2671,Z2671⟩,⟨Z3733,(R Z7058 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1928,Z5508,Z1928,Z1928⟩,⟨Z2894,Z6067,Z2894,Z2894⟩,⟨Z3885,Z7232,Z3885,Z3885⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5153 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2159 u44 44),(R (R Z5594 u96 96) u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3182 62),(R Z6786 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R Z4232 u86 86),(R Z7459 u80 80),(R Z4232 u86 86),(R Z4232 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4252 u86 86),(R Z7481 u80 80),(R u1 Z5 1)⟩,⟨Z1044,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨(R u98 Z2171 98),(R Z5600 u96 96),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R Z3232 u55 55) u64 64),Z6793,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R (R Z5242 u86 86) u96 96),Z1358,Z1358⟩,⟨(R Z2452 u107 107),(R Z5685 u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,(R Z6922 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),(R Z4820 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5423 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2680,(R Z5790 u107 107),Z2680,Z2680⟩,⟨Z3750,(R Z7068 u80 80),Z3750,Z3750⟩⟩,⟨⟨Z705,(R (R Z5092 u20 20) u84 84),Z705,Z705⟩,⟨(R Z1950 u34 34),(R (R Z5514 u93 93) u96 96),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u119 Z2910 119),Z6265,(R u119 Z2910 119),(R u119 Z2910 119)⟩,⟨(R Z3939 u107 107),(R Z7248 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4394 u93 93),(R Z7588 u28 28),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z5175 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z5625 u96 96),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨Z3335,Z6827,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z304 7),Z4662,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1387,(R Z5260 u86 86),Z1387,Z1387⟩,⟨(R u121 Z2538 121),(R Z5704 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z6948,Z3591,Z3591⟩⟩,⟨⟨Z493,(R Z4844 u100 100),Z493,Z493⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5442 u96 96),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2738,Z5817,Z2738,Z2738⟩,⟨Z3784,Z7100,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2016 71),(R Z5536 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),Z6714,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4036,(R Z7294 u80 80),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4450 u96 96),(R Z7695 u28 28),(R u65 Z62 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5191 u20 20) u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5650 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3386,Z6869,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1470 u30 30),(R (R Z5278 u86 86) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2590,Z5726,Z2590,Z2590⟩,⟨Z3645,Z6989,Z3645,Z3645⟩⟩,⟨⟨Z546,Z4876,Z546,Z546⟩,⟨(R (R Z1815 u100 100) u107 107),Z5462,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 Z2789 62),Z5850,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,Z7153,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2054,(R Z5563 u93 93),Z2054,Z2054⟩,⟨(R u57 Z3029 57),Z6735,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4146 u20 20) u84 84),(R Z7360 u28 28),(R (R Z4146 u20 20) u84 84),(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4516,Z7788,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2404,(R Z5668 u100 100),Z2404,Z2404⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4771 u86 86) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5300 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2649,Z5751,Z2649,Z2649⟩,⟨Z3696,Z7040,Z3696,Z3696⟩⟩,⟨⟨Z615,(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),Z615,Z615⟩,⟨Z1902,Z5493,Z1902,Z1902⟩,⟨(R u119 Z2866 119),(R Z5969 u80 80),(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨Z3874,(R Z7197 u80 80),Z3874,Z3874⟩⟩,⟨⟨Z917,(R (R Z5142 u20 20) u84 84),Z917,Z917⟩,⟨(R u57 Z2095 57),(R Z5583 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6762,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4176 u20 20) u84 84),(R (R Z7434 u28 28) u80 80),(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4330,Z7503,(R u1 Z13 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5162 u20 20) u84 84) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2206,(R Z5606 u96 96),Z2206,Z2206⟩,⟨(R u119 Z3254 119),Z6799,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R (R Z5246 u86 86) u96 96),Z1368,Z1368⟩,⟨Z2469,(R Z5691 u100 100),Z2469,Z2469⟩,⟨Z3527,(R Z6932 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4826 u96 96) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),(R Z5428 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,(R Z5796 u107 107),Z2694,Z2694⟩,⟨Z3757,(R (R Z7072 u28 28) u80 80),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5097 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5521 u93 93) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6323 u80 80),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨(R Z3984 u86 86),(R Z7254 u28 28),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u93 93),(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R Z5179 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z5632 u96 96),Z2295,Z2295⟩,⟨Z3351,(R Z6839 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),Z4676,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,(R Z5265 u86 86),Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z5709,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6965,Z3596,Z3596⟩⟩,⟨⟨Z514,(R Z4848 u100 100),Z514,Z514⟩,⟨Z1767,(R Z5446 u100 100),Z1767,Z1767⟩,⟨(R u119 Z2757 119),Z5826,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3800,Z7119,Z3800,Z3800⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5543 u93 93),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z2961 121),Z6718,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4124 u20 20) u84 84) u86 86),(R Z7300 u80 80),(R (R (R Z4124 u20 20) u84 84) u86 86),(R (R (R Z4124 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4464 u96 96),(R Z7738 u28 28),(R u65 Z66 65)⟩,⟨(R Z1205 u20 20),(R (R Z5210 u86 86) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 Z2351 62),(R Z5655 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z6884,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R (R Z5283 u86 86) u107 107),Z1554,Z1554⟩,⟨Z2613,Z5734,Z2613,Z2613⟩,⟨Z3653,(R Z6996 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨Z1828,Z5471,Z1828,Z1828⟩,⟨(R u119 Z2853 119),Z5858,(R u119 Z2853 119),(R u119 Z2853 119)⟩,⟨Z3841,Z7161,Z3841,Z3841⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2070,(R Z5568 u93 93),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6741,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7400 u80 80),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4528,Z7830,(R Z162 u20 20)⟩,⟨(R u90 Z1316 90),(R (R Z5228 u86 86) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2425,(R (R Z5672 u100 100) u107 107),Z2425,Z2425⟩,⟨Z3458,Z6903,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z366 71),(R Z4778 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1604 u96 96),(R Z5304 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u119 Z2657 119),Z5761,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3712,Z7048,Z3712,Z3712⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5065 u20 20) u84 84) u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1911,Z5497,Z1911,Z1911⟩,⟨(R u119 Z2873 119),Z6031,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3878,Z7204,Z3878,Z3878⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5146 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2117 121),(R (R Z5587 u96 96) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3117 108),Z6774,(R u108 Z3117 108),(R u108 Z3117 108)⟩,⟨(R (R Z4184 u20 20) u84 84),(R (R Z7444 u28 28) u80 80),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4344,(R Z7522 u28 28),(R u1 Z17 1)⟩,⟨Z1077,(R (R Z5166 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2212 u44 44),(R Z5610 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z6808 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z247,Z4636,Z247,Z247⟩,⟨Z1373,(R (R Z5251 u86 86) u100 100),Z1373,Z1373⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5696 u100 100),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3547,(R (R Z6936 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u14 Z453 14),(R Z4836 u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u98 Z1746 98),(R Z5433 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2714 u84 84),(R Z5807 u107 107),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3762,(R Z7079 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5101 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1986 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6411 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4008,Z7262,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4422 u96 96) u100 100),Z7634,(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R (R Z5183 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2313,(R Z5640 u96 96),Z2313,Z2313⟩,⟨Z3357,(R Z6845 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),Z4692,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1424 90),(R Z5270 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2556,Z5713,Z2556,Z2556⟩,⟨Z3614,Z6971,Z3614,Z3614⟩⟩,⟨⟨Z522,Z4857,Z522,Z522⟩,⟨Z1773,(R Z5451 u100 100),Z1773,Z1773⟩,⟨(R (R Z2770 u118 118) u125 125),Z5835,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3806,(R Z7128 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2042,(R Z5550 u93 93),Z2042,Z2042⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6725,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),Z7332,(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4476 u100 100),(R Z7751 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5215 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 Z2360 62),(R Z5659 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4760 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1559,(R Z5289 u86 86),Z1559,Z1559⟩,⟨(R Z2634 u55 55),Z5740,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3665,Z7007,Z3665,Z3665⟩⟩,⟨⟨(R u108 Z581 108),Z4893,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1871,(R Z5476 u107 107),Z1871,Z1871⟩,⟨(R u119 Z2857 119),Z5864,(R u119 Z2857 119),(R u119 Z2857 119)⟩,⟨Z3860,(R Z7173 u80 80),Z3860,Z3860⟩⟩,⟨⟨Z859,(R (R (R Z5133 u20 20) u84 84) u100 100),Z859,Z859⟩,⟨(R Z2077 u100 100),(R Z5573 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3048 121),Z6746,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4160 u20 20) u84 84),(R Z7412 u80 80),(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4548,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5233 u86 86) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2431,(R (R Z5677 u100 100) u107 107),Z2431,Z2431⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩,⟨⟨Z387,(R Z4800 u96 96),Z387,Z387⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5309 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2667,Z5772,Z2667,Z2667⟩,⟨Z3718,Z7054,Z3718,Z3718⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1922,Z5502,Z1922,Z1922⟩,⟨(R u119 Z2877 119),Z6051,(R u119 Z2877 119),(R u119 Z2877 119)⟩,⟨Z3882,Z7222,Z3882,Z3882⟩⟩,⟨⟨Z958,(R (R Z5150 u20 20) u84 84),Z958,Z958⟩,⟨(R Z2131 u107 107),(R (R Z5591 u96 96) u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6782 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4204 u86 86) u96 96),(R (R Z7450 u28 28) u80 80),(R (R Z4204 u86 86) u96 96),(R (R Z4204 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4372 u93 93) u96 96),Z7534,(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5171 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u108 Z2284 108),(R (R Z5617 u96 96) u107 107),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3323,Z6815,Z3323,Z3323⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4654,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1381,(R (R Z5255 u86 86) u100 100),Z1381,Z1381⟩,⟨(R u57 Z2509 57),(R Z5700 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z6941 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4840 u100 100) u107 107),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u98 Z1758 98),(R Z5437 u96 96),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5813 u107 107),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3776,Z7088,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2007 71),(R (R Z5531 u93 93) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),(R Z6563 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4022,Z7281,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4434 u96 96) u107 107),(R Z7650 u28 28),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),(R (R Z5187 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,(R Z5645 u96 96),Z2332,Z2332⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),Z4712,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1458,(R Z5274 u86 86),Z1458,Z1458⟩,⟨Z2582,(R Z5719 u107 107),Z2582,Z2582⟩,⟨Z3618,Z6976,Z3618,Z3618⟩⟩,⟨⟨(R Z541 u107 107),(R Z4871 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1790,Z5456,Z1790,Z1790⟩,⟨(R u62 Z2781 62),Z5841,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,Z7140,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2049,(R Z5559 u93 93),Z2049,Z2049⟩,⟨(R u57 Z3019 57),Z6731,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4141 u20 20) u84 84) u100 100),Z7351,(R (R (R Z4141 u20 20) u84 84) u100 100),(R (R (R Z4141 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4488 u100 100),(R Z7761 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R Z5219 u86 86),Z1235,Z1235⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5664 u100 100),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3443,Z6892,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4764 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1578,(R Z5295 u86 86),Z1578,Z1578⟩,⟨Z2643,Z5747,Z2643,Z2643⟩,⟨Z3677,Z7034,Z3677,Z3677⟩⟩,⟨⟨(R u108 Z592 108),Z4901,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1894,Z5485,Z1894,Z1894⟩,⟨(R u119 Z2862 119),Z5871,(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z3864,(R Z7191 u80 80),Z3864,Z3864⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5137 u20 20) u84 84) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2082 u100 100),(R Z5578 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3069 u107 107),Z6757,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4168 u20 20) u84 84),(R Z7421 u80 80),(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4568,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5237 u86 86) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2448 u107 107),(R Z5681 u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3498,(R Z6917 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z402 1),Z4812,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1672 1),(R (R Z5418 u93 93) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2672,Z5784,Z2672,Z2672⟩,⟨Z3735,Z7059,Z3735,Z3735⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1939,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1939,Z1939⟩,⟨Z2897,Z6073,Z2897,Z2897⟩,⟨Z3886,Z7233,Z3886,Z3886⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5154 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2160 u34 34) u44 44),(R (R Z5595 u96 96) u100 100),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u62 Z3188 62),(R Z6787 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩,⟨(R Z4236 u86 86),(R Z7469 u80 80),(R Z4236 u86 86),(R Z4236 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4318 u96 96),(R Z7486 u80 80),(R u1 Z6 1)⟩,⟨Z1046,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z5601 u96 96),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6794,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1359,(R (R Z5243 u86 86) u96 96),Z1359,Z1359⟩,⟨(R Z2453 u107 107),(R Z5686 u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3517,Z6923,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z424 65),(R Z4822 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R Z5424 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z5791 u107 107),Z2683,Z2683⟩,⟨Z3753,(R Z7069 u80 80),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5094 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1951 98),(R (R Z5515 u93 93) u96 96),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u119 Z2911 119),(R Z6307 u80 80),(R u119 Z2911 119),(R u119 Z2911 119)⟩,⟨Z3947,(R Z7250 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4396 u93 93),(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R Z5626 u96 96),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨Z3337,(R Z6829 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z305 7),Z4666,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1388,(R Z5261 u86 86),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R Z5705 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z6950,Z3593,Z3593⟩⟩,⟨⟨Z499,(R Z4845 u100 100),Z499,Z499⟩,⟨(R u98 Z1763 98),(R Z5443 u100 100),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2740 u55 55),Z5821,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3786,Z7102,Z3786,Z3786⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u71 Z2018 71),(R Z5538 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6715,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4038,(R Z7295 u80 80),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4452 u96 96),Z7716,(R u65 Z63 65)⟩,⟨Z1182,(R (R Z5192 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5652 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3388,Z6872,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4753 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1471 u30 30),(R (R Z5279 u86 86) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u98 Z2596 98),Z5729,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3647,Z6990,Z3647,Z3647⟩⟩,⟨⟨Z547,Z4878,Z547,Z547⟩,⟨(R Z1817 u107 107),Z5465,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2790 62),Z5852,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,Z7155,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2055,(R Z5564 u93 93),Z2055,Z2055⟩,⟨(R u57 Z3030 57),Z6737,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4148 u20 20) u84 84),Z7367,(R (R Z4148 u20 20) u84 84),(R (R Z4148 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4518 u107 107),Z7789,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5224 u86 86) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,(R Z5669 u100 100),Z2407,Z2407⟩,⟨Z3452,Z6899,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4772 u86 86) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5301 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u119 Z2651 119),Z5752,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3707,Z7042,Z3707,Z3707⟩⟩,⟨⟨Z625,(R (R (R Z5062 u20 20) u84 84) u86 86),Z625,Z625⟩,⟨Z1903,Z5494,Z1903,Z1903⟩,⟨(R u119 Z2868 119),(R Z5971 u80 80),(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z3875,(R Z7199 u80 80),Z3875,Z3875⟩⟩,⟨⟨Z930,(R (R Z5143 u20 20) u84 84),Z930,Z930⟩,⟨(R u57 Z2097 57),(R Z5584 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6764 u80 80),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4178 u20 20) u84 84),(R Z7435 u80 80),(R (R Z4178 u20 20) u84 84),(R (R Z4178 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4334 u107 107),Z7510,(R u1 Z14 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2207,(R Z5607 u96 96),Z2207,Z2207⟩,⟨(R u119 Z3255 119),Z6804,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4618 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,(R (R Z5247 u86 86) u100 100),Z1369,Z1369⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5693 u100 100),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3531,(R Z6933 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z431 65),(R Z4830 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),(R Z5429 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2697,(R Z5800 u107 107),Z2697,Z2697⟩,⟨Z3758,(R Z7073 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5098 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1977,(R (R Z5522 u93 93) u100 100),Z1977,Z1977⟩,⟨(R u57 Z2933 57),(R Z6341 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3992,(R Z7255 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4412 u93 93),(R Z7595 u28 28),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z5180 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2304,(R Z5636 u96 96),Z2304,Z2304⟩,⟨Z3352,(R Z6841 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),Z4680,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,(R Z5266 u86 86),Z1392,Z1392⟩,⟨(R u121 Z2548 121),Z5710,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z6966,Z3610,Z3610⟩⟩,⟨⟨Z515,(R Z4850 u107 107),Z515,Z515⟩,⟨Z1768,(R Z5447 u100 100),Z1768,Z1768⟩,⟨(R u119 Z2758 119),Z5830,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3801,Z7121,Z3801,Z3801⟩⟩,⟨⟨Z777,(R (R (R Z5114 u20 20) u84 84) u93 93),Z777,Z777⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5544 u93 93),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7301 u80 80),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4468 u96 96),(R Z7739 u28 28),(R u65 Z67 65)⟩,⟨(R Z1207 u20 20),(R Z5211 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 Z2354 62),(R Z5656 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z6885,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4757 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1555,(R (R Z5284 u86 86) u107 107),Z1555,Z1555⟩,⟨Z2623,Z5736,Z2623,Z2623⟩,⟨Z3656,(R Z6998 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4887,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1837,Z5472,Z1837,Z1837⟩,⟨(R u119 Z2854 119),Z5859,(R u119 Z2854 119),(R u119 Z2854 119)⟩,⟨Z3854,Z7164,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2071,(R Z5570 u93 93),Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6742,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R Z7401 u28 28) u80 80),(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z163,Z4532,Z7840,Z163⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5229 u86 86) u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2426,(R (R Z5673 u100 100) u107 107),Z2426,Z2426⟩,⟨Z3469,Z6904,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z367 71),(R Z4781 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1605 u93 93),(R Z5305 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u119 Z2658 119),Z5765,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3713,Z7050,Z3713,Z3713⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5066 u20 20) u84 84) u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1914,Z5498,Z1914,Z1914⟩,⟨(R u119 Z2874 119),(R Z6041 u80 80),(R u119 Z2874 119),(R u119 Z2874 119)⟩,⟨Z3879,Z7210,Z3879,Z3879⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5147 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2119 121),(R (R Z5588 u96 96) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6777,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,⟨(R (R Z4188 u20 20) u84 84),(R (R Z7446 u28 28) u80 80),(R (R Z4188 u20 20) u84 84),(R (R Z4188 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R Z7524 u28 28),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z5167 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z2213 u44 44),(R Z5613 u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,Z6809,Z3318,Z3318⟩⟩,⟨⟨Z263,Z4644,Z263,Z263⟩,⟨Z1375,(R (R Z5252 u86 86) u100 100),Z1375,Z1375⟩,⟨(R u108 Z2485 108),(R Z5697 u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3548,(R Z6937 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z464 u26 26),(R Z4837 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u98 Z1755 98),(R (R Z5434 u96 96) u107 107),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5808 u107 107),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3763,(R Z7080 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1990 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6449,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4014 u107 107),Z7275,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4423 u96 96) u100 100),Z7637,Z35⟩,⟨(R u71 Z1163 71),(R (R Z5184 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2316,(R Z5641 u96 96),Z2316,Z2316⟩,⟨Z3359,(R Z6846 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1430,(R Z5271 u86 86),Z1430,Z1430⟩,⟨Z2560,Z5714,Z2560,Z2560⟩,⟨Z3615,(R Z6972 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z525,Z4866,Z525,Z525⟩,⟨Z1787,(R Z5452 u100 100),Z1787,Z1787⟩,⟨(R u62 Z2774 62),Z5836,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3823,(R Z7130 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2044,(R (R Z5556 u93 93) u107 107),Z2044,Z2044⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6726,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),Z7334,(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4478 u100 100) u107 107),(R Z7752 u28 28),Z88⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5216 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u62 Z2362 62),(R Z5660 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z6889,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4761 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1560,(R Z5290 u86 86),Z1560,Z1560⟩,⟨(R Z2635 u55 55),Z5741,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3670,Z7019,Z3670,Z3670⟩⟩,⟨⟨(R u108 Z582 108),Z4894,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1874,(R Z5479 u107 107),Z1874,Z1874⟩,⟨(R u119 Z2858 119),Z5865,(R u119 Z2858 119),(R u119 Z2858 119)⟩,⟨Z3861,(R Z7178 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z864,(R (R (R Z5134 u20 20) u84 84) u100 100),Z864,Z864⟩,⟨(R Z2078 u100 100),(R Z5574 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3055 121),(R Z6749 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4162 u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R (R Z4162 u20 20) u84 84),(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z178,Z4552,Z178,Z178⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5234 u86 86) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2437,(R (R Z5678 u100 100) u107 107),Z2437,Z2437⟩,⟨Z3489,Z6912,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),(R Z4801 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5310 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2668,Z5775,Z2668,Z2668⟩,⟨Z3719,Z7055,Z3719,Z3719⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1923,Z5506,Z1923,Z1923⟩,⟨Z2878,Z6059,Z2878,Z2878⟩,⟨Z3883,Z7224,Z3883,Z3883⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5151 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2136,(R (R Z5592 u96 96) u100 100),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4224 u86 86),(R (R Z7451 u28 28) u80 80),(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4374 u93 93) u100 100),(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R (R Z5172 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2287 108),(R (R Z5618 u96 96) u107 107),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3326,Z6816,Z3326,Z3326⟩⟩,⟨⟨(R Z295 u78 78),Z4656,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1384,(R (R Z5256 u86 86) u100 100),Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R Z5701 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z6943 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u90 Z482 90),(R Z4841 u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z5438 u96 96),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2719,(R Z5814 u107 107),Z2719,Z2719⟩,⟨Z3778,Z7090,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2010 71),(R Z5532 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6589,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4026,Z7285,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4440 u96 96),Z7654,(R u1 Z40 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5188 u20 20) u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2336,(R Z5646 u96 96),Z2336,Z2336⟩,⟨Z3382,Z6854,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),Z4716,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R Z5275 u86 86),Z1461,Z1461⟩,⟨(R Z2584 u34 34),(R Z5720 u107 107),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3619,Z6980,Z3619,Z3619⟩⟩,⟨⟨(R Z543 u107 107),(R Z4872 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1791,Z5457,Z1791,Z1791⟩,⟨(R u62 Z2783 62),Z5842,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3831,Z7142,Z3831,Z3831⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2050,(R Z5560 u93 93),Z2050,Z2050⟩,⟨(R u57 Z3020 57),Z6732,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7355 u28 28),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4504 u100 100),Z7777,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5220 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5665 u100 100),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3445,Z6894,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4765 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1579,(R Z5296 u86 86),Z1579,Z1579⟩,⟨(R u119 Z2644 119),Z5748,(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3689,Z7037,Z3689,Z3689⟩⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5058 u20 20) u84 84) u86 86),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1897,Z5487,Z1897,Z1897⟩,⟨(R u119 Z2863 119),Z5872,(R u119 Z2863 119),(R u119 Z2863 119)⟩,⟨Z3866,(R (R Z7192 u28 28) u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5138 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2083,(R Z5579 u93 93),Z2083,Z2083⟩,⟨Z3071,Z6758,Z3071,Z3071⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7425 u80 80),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4570,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1341,(R (R (R Z5238 u86 86) u96 96) u107 107),Z1341,Z1341⟩,⟨(R Z2449 u107 107),(R Z5682 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,Z6918,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u93 93) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5419 u93 93) u100 100),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2674,Z5786,Z2674,Z2674⟩,⟨Z3737,Z7061,Z3737,Z3737⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R Z5089 u20 20) u84 84) u96 96),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1940,(R (R Z5511 u93 93) u96 96),Z1940,Z1940⟩,⟨(R (R Z2899 u55 55) u64 64),Z6149,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨Z3895,Z7236,Z3895,Z3895⟩⟩,⟨⟨Z969,(R (R Z5155 u20 20) u84 84),Z969,Z969⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z5596 u96 96) u100 100),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u62 Z3191 62),(R Z6788 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4240 u86 86),(R Z7471 u80 80),(R Z4240 u86 86),(R Z4240 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4322 u100 100),(R Z7491 u28 28),(R u1 Z7 1)⟩,⟨Z1049,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨Z2200,(R Z5604 u96 96),Z2200,Z2200⟩,⟨(R Z3234 u64 64),Z6795,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5244 u86 86) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z5687 u100 100),Z2454,Z2454⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),(R Z4824 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),(R Z5425 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u20 20),(R Z5793 u107 107),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3754,(R Z7070 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5095 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1957 98),(R (R Z5516 u93 93) u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u119 Z2914 119),(R (R Z6309 u28 28) u80 80),(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7251 u28 28),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4400 u93 93),(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R Z5630 u96 96),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3339,Z6834,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),Z4670,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z5262 u86 86),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R Z5706 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z6957,Z3594,Z3594⟩⟩,⟨⟨Z503,(R Z4846 u100 100),Z503,Z503⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5444 u100 100),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨(R Z2741 u55 55),Z5822,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3787,Z7105,Z3787,Z3787⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5540 u93 93),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u121 Z2956 121),(R Z6716 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4042,(R (R Z7297 u28 28) u80 80),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4456 u96 96),(R Z7734 u28 28),(R u65 Z64 65)⟩,⟨Z1197,(R (R Z5208 u86 86) u93 93),Z1197,Z1197⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5653 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3390,Z6875,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),(R (R Z5281 u86 86) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u98 Z2602 98),Z5730,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3649,(R Z6992 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z548,Z4881,Z548,Z548⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨(R u62 Z2792 62),Z5855,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3839,Z7156,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2058,(R Z5565 u93 93),Z2058,Z2058⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4150 u20 20) u84 84),Z7380,(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4524,Z7794,Z141⟩,⟨(R u121 Z1277 121),(R (R Z5225 u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2413,(R Z5670 u100 100),Z2413,Z2413⟩,⟨Z3454,Z6901,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z363 71),(R Z4773 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5302 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u119 Z2652 119),(R Z5758 u107 107),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3708,(R Z7043 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z638,(R (R (R Z5063 u20 20) u84 84) u86 86),Z638,Z638⟩,⟨Z1905,Z5495,Z1905,Z1905⟩,⟨(R u119 Z2869 119),Z5987,(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3876,(R Z7200 u80 80),Z3876,Z3876⟩⟩,⟨⟨Z935,(R (R Z5144 u20 20) u84 84),Z935,Z935⟩,⟨(R u57 Z2099 57),(R Z5585 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3105 108),Z6766,(R u108 Z3105 108),(R u108 Z3105 108)⟩,⟨(R (R Z4180 u20 20) u84 84),(R Z7439 u80 80),(R (R Z4180 u20 20) u84 84),(R (R Z4180 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4340,Z7513,(R u1 Z15 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2209,(R (R Z5608 u96 96) u107 107),Z2209,Z2209⟩,⟨(R u119 Z3257 119),Z6806,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4624,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1370,(R (R Z5248 u86 86) u100 100),Z1370,Z1370⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5694 u100 100),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3545,(R Z6934 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z436,(R Z4832 u96 96),Z436,Z436⟩,⟨(R u98 Z1743 98),(R Z5430 u93 93),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2703,(R Z5805 u107 107),Z2703,Z2703⟩,⟨Z3759,(R Z7075 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5099 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1981 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2935 57),(R Z6343 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3996 u93 93),Z7258,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4416 u93 93),Z7625,(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,(R Z5637 u96 96),Z2306,Z2306⟩,⟨Z3353,(R Z6842 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),Z4684,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,(R Z5267 u86 86),Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z5711,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,Z6968,Z3611,Z3611⟩⟩,⟨⟨Z518,Z4853,Z518,Z518⟩,⟨Z1770,(R Z5448 u100 100),Z1770,Z1770⟩,⟨(R u119 Z2761 119),Z5833,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3803,Z7123,Z3803,Z3803⟩⟩,⟨⟨Z783,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z783,Z783⟩,⟨Z2030,(R Z5548 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7302 u80 80),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4470 u100 100),(R Z7748 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5212 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2356 62),(R Z5657 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R Z6886 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4758 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1557,(R Z5286 u86 86),Z1557,Z1557⟩,⟨Z2629,Z5737,Z2629,Z2629⟩,⟨Z3661,(R Z6999 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u108 Z576 108),Z4888,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5474 u107 107),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u119 Z2855 119),Z5860,(R u119 Z2855 119),(R u119 Z2855 119)⟩,⟨Z3858,Z7165,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2072,(R Z5571 u93 93),Z2072,Z2072⟩,⟨(R u121 Z3045 121),Z6743,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7402 u80 80),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4540,Z7846,(R Z164 u20 20)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5231 u86 86) u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2429,(R (R Z5674 u100 100) u107 107),Z2429,Z2429⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z370 71),(R Z4782 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1614,(R Z5307 u86 86),Z1614,Z1614⟩,⟨Z2663,Z5766,Z2663,Z2663⟩,⟨Z3715,Z7051,Z3715,Z3715⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5067 u20 20) u84 84) u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1919,Z5500,Z1919,Z1919⟩,⟨(R u119 Z2875 119),(R Z6043 u80 80),(R u119 Z2875 119),(R u119 Z2875 119)⟩,⟨Z3880,Z7212,Z3880,Z3880⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2126 121),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6779 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R Z4197 u86 86) u93 93),(R (R Z7447 u28 28) u80 80),(R (R Z4197 u86 86) u93 93),(R (R Z4197 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R Z7526 u28 28),(R u65 Z19 65)⟩,⟨Z1080,(R (R Z5169 u20 20) u84 84),Z1080,Z1080⟩,⟨(R u108 Z2280 108),(R Z5615 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z267 14),Z4650,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1376,(R (R Z5253 u86 86) u100 100),Z1376,Z1376⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z5698 u100 100),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3550,(R Z6939 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z469 90),(R Z4838 u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u98 Z1756 98),(R Z5435 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5811 u107 107),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3764,Z7083,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1992 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6497,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4015 u107 107),Z7276,(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4428 u96 96),Z7641,(R u1 Z36 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5185 u20 20) u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2318,(R Z5642 u96 96),Z2318,Z2318⟩,⟨Z3372,Z6849,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),Z4706,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1436 90),(R Z5272 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2561,Z5715,Z2561,Z2561⟩,⟨Z3616,Z6973,Z3616,Z3616⟩⟩,⟨⟨Z531,(R Z4868 u107 107),Z531,Z531⟩,⟨Z1788,(R Z5453 u100 100),Z1788,Z1788⟩,⟨(R u62 Z2777 62),Z5837,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3827,(R Z7132 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2047,(R (R Z5557 u93 93) u107 107),Z2047,Z2047⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6728,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4138 u20 20) u84 84) u96 96),Z7337,(R (R (R Z4138 u20 20) u84 84) u96 96),(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4484 u100 100),(R Z7757 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5217 u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5661 u100 100),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3434,Z6890,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4762 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1566,(R Z5292 u86 86),Z1566,Z1566⟩,⟨Z2637,Z5742,Z2637,Z2637⟩,⟨Z3672,Z7020,Z3672,Z3672⟩⟩,⟨⟨(R u108 Z587 108),Z4899,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1879,(R Z5480 u107 107),Z1879,Z1879⟩,⟨(R u119 Z2859 119),Z5866,(R u119 Z2859 119),(R u119 Z2859 119)⟩,⟨Z3862,(R Z7188 u80 80),Z3862,Z3862⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5135 u20 20) u84 84) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2079 u100 100),(R Z5575 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3057 121),Z6753,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4164 u20 20) u84 84),(R Z7416 u80 80),(R (R Z4164 u20 20) u84 84),(R (R Z4164 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4554 u107 107),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1328 90),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2441,(R (R Z5679 u100 100) u107 107),Z2441,Z2441⟩,⟨Z3491,Z6914,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z398 1),Z4807,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5311 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2669,Z5777,Z2669,Z2669⟩,⟨Z3722,Z7056,Z3722,Z3722⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1924,Z5507,Z1924,Z1924⟩,⟨Z2891,(R Z6061 u28 28),Z2891,Z2891⟩,⟨Z3884,Z7227,Z3884,Z3884⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5152 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5593 u96 96) u100 100),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u62 Z3181 62),(R Z6784 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4228 u86 86),(R Z7456 u80 80),(R Z4228 u86 86),(R Z4228 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4380 u93 93),Z7572,(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R Z5623 u96 96) u107 107),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3328,Z6818,Z3328,Z3328⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4658,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1385,(R Z5258 u86 86),Z1385,Z1385⟩,⟨(R u57 Z2518 57),(R Z5702 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z6944 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u90 Z486 90),(R Z4842 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5440 u96 96),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2726,(R Z5815 u107 107),Z2726,Z2726⟩,⟨Z3780,Z7092,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2012 71),(R Z5534 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6683,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4028,Z7290,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4444 u96 96),(R Z7688 u28 28),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R (R Z5189 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,(R Z5648 u96 96),Z2339,Z2339⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),Z4720,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,(R Z5276 u86 86),Z1464,Z1464⟩,⟨(R Z2586 u34 34),(R Z5723 u107 107),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩,⟨⟨(R Z544 u107 107),(R Z4874 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5458,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2786 62),Z5845,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3832,Z7143,Z3832,Z3832⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2052,(R Z5561 u93 93),Z2052,Z2052⟩,⟨(R u57 Z3021 57),(R Z6733 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4143 u20 20) u84 84) u100 100),(R Z7357 u28 28),(R (R (R Z4143 u20 20) u84 84) u100 100),(R (R (R Z4143 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4508 u100 100),Z7779,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5221 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2401,(R Z5666 u100 100),Z2401,Z2401⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4766 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1597,(R Z5297 u86 86),Z1597,Z1597⟩,⟨(R u119 Z2645 119),Z5749,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3690,(R Z7038 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z599,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z599,Z599⟩,⟨Z1898,Z5489,Z1898,Z1898⟩,⟨(R u119 Z2864 119),Z5957,(R u119 Z2864 119),(R u119 Z2864 119)⟩,⟨Z3868,(R Z7193 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2086 57),(R Z5580 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6759,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨(R (R Z4171 u20 20) u84 84),(R Z7429 u80 80),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4572,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1352,(R (R Z5240 u86 86) u96 96),Z1352,Z1352⟩,⟨(R Z2450 u107 107),(R Z5683 u100 100),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4814 u93 93) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5421 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2677,Z5787,Z2677,Z2677⟩,⟨Z3738,Z7063,Z3738,Z3738⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1945 u34 34),(R (R (R Z5512 u93 93) u96 96) u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2900 u55 55) u64 64),Z6151,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7238 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨Z1023,(R (R Z5156 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u108 (R u98 Z2164 98) 108),(R (R Z5597 u96 96) u100 100),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6790 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R Z4244 u86 86),(R Z7472 u80 80),(R Z4244 u86 86),(R Z4244 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33263 ok33263)
