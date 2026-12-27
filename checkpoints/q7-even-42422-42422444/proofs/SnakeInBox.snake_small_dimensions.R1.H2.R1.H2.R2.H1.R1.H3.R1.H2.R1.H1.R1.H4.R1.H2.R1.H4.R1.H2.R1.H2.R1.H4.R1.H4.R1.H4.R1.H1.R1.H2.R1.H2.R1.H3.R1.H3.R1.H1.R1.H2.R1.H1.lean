import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37099 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90167336304676) (lf 90117)) (node (lf 100616656707747) (lf 1026937269984591900) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630151012419) (lf 981884780365283382) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709957996704) (lf 747672307484508168) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 42334217805837) (lf 3482023) (lf 882809987951788094) (lf 42334217805837)) (node (lf 1053944579064430763) (lf 8486322021404397453352) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724082829) (lf 9150566947541339553850) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 666609718046916620) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 945853788618653843) (lf 1116992772206690358) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3959873587) (lf 8043591158634331406380) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 8486457149184428113996) (lf 5704933445) (lf 5704933445)) (node (lf 8523800631) (lf 7453376399873705295892) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805829787) (lf 837764092583575580) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1035926877187407924) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 9371954913417183887446) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195157) (lf 7969786158045244817434) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3293521) (lf 8191264187117543702566) (lf 1335431)) (node (lf 22542605918217) (lf 1117012562409111580) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 8634031089679745056822) (lf 57729259987013) (lf 57729259987013)) (node (lf 8634112179769926238370) (lf 7010510420318724866056) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253963) (lf 3219847) (lf 972881980499361854) (lf 253963)) (node (lf 11611234445) (lf 1116985074618269736) (lf 11611234445) (lf 11611234445)) (node (lf 6375989319) (lf 1035940071326974024) (lf 6375989319) (lf 6375989319)) (node (lf 15772434634) (lf 7010501415318493364236) (lf 15772434634) (lf 15772434634))) (node (node (lf 954862087049461892) (lf 1008922873824018516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170917) (lf 918828887084433452) (lf 12148170917) (lf 12148170917)) (node (lf 48934106488855) (lf 9371954907919625748556) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 792723697592205334) (lf 8121032793) (lf 8121032793))) (node (node (lf 2886000675) (lf 1035926877187244060) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196298398) (lf 8265096207105371308084) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690034775) (lf 8634112174264247173210) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 6493992592248802672672) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7453376411968333201450) (lf 9463472261)) (node (lf 57727649128457) (lf 1144040757645852700) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 9371927874227233570870) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616135) (lf 7453367386077380771848) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 927837191354318982) (lf 136347495137291) (lf 909835983359918150) (lf 927837191354318982)) (node (lf 7449600047) (lf 8043744278822639026216) (lf 7449600047) (lf 7449600047)) (node (lf 62127843385361) (lf 1053959967663112264) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 7969849200743446724620) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 135252682399910) (lf 8265105209906579554348) (lf 135252682399910) (lf 135252682399910)) (node (lf 1777753) (lf 8855419056655101018196) (lf 1777753) (lf 1777753)) (node (lf 17114579134) (lf 909831583300042774) (lf 17114579134) (lf 17114579134))) (node (node (lf 88253503491431971867082756) (lf 1116992771199516700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8412697181293080428596) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 8855491120846208843872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260715) (lf 855771897110446112) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3342697) (lf 855780693606121520) (lf 1368199)) (node (lf 58827831861283) (lf 7822230227550390878248) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314784459) (lf 9150666024534118629430) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454243941) (lf 74774173515784) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715081) (lf 954862086109429812) (lf 999917871512141912) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 8855464068462118993960) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653840) (lf 1080989262411497544) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 7453178241490100633620) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 774711497837576220) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 8043600170231632674868) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711885015) (lf 9371981933915436531796) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 111058056986646) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 126450682888220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182403) (lf 8855473082258443518004) (lf 125908377182403) (lf 125908377182403)) (node (lf 9371954918371161129118) (lf 9150666050922397696102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 7969786163542802956324) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7231979452087373643814) (lf 155659)) (node (lf 127005875314855) (lf 1117009263874179100) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 1080963973643829302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 74773770190856) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136196747268) (lf 3424627) (lf 891817186803892286) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 9371765736944066543656) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 9371972912422530613306) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 108807751488355205487820872) (lf 909804095509020684) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46732801187861) (lf 1116994970222805003) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 8633886968994110799916) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 9371900864724097204300) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114800375) (lf 972858890352525332) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966579355) (lf 1035922479140667420) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 1144013269854912564) (lf 8523341855) (lf 8523341855)) (node (lf 794715) (lf 9371981935014948159574) (lf 794715) (lf 794715)) (node (lf 3211543) (lf 8191210137324945391642) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3359063) (lf 999890383721447462) (lf 1597603)) (node (lf 57727649128487) (lf 1053965465221333020) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453641) (lf 8043744286519220420662) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603338648727339076) (lf 7453250292487068925960) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647215) (lf 3408255) (lf 7674737355146901635140) (lf 647215)) (node (lf 11611185293) (lf 8486421100596199784488) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 981901273039798344) (lf 14027448519) (lf 14027448519)) (node (lf 129207784521898) (lf 7453232280287582666764) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10256777044239291965446) (lf 1117009263874179083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517749035156) (lf 8265060173910305767468) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712122584) (lf 90166933094422) (lf 16712122584) (lf 16712122584))) (node (node (lf 15235063971) (lf 1144013269854748700) (lf 15235063971) (lf 15235063971)) (node (lf 516145) (lf 8855392017465150701620) (lf 516145) (lf 516145)) (node (lf 69825498701911) (lf 9150666044325327929434) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 738678307201253408) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 7969903260431649685546) (lf 10000375941)) (node (lf 97318121824393) (lf 1117024657037197340) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 7453376393276635529224) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 92368037019688) (lf 8191327255104513048646) (lf 3288473613)) (node (lf 11745452199) (lf 9150548923247225389096) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 1008926169741606984) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 891789699013197836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590831888008332066826) (lf 1035953265466703883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623157) (lf 9150593961442522431532) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348809) (lf 8486511196778003169364) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 104460987121686) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063587) (lf 1008908577555300380) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235375299) (lf 9150566944242804670516) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862863) (lf 9372026976508780085344) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391789) (lf 891800694129475616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3457387) (lf 7969903263730184568880) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 8412526037910170271784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981897982156300482) (lf 1116994970222919738) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 1035926879402246196) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 9150620980841263448104) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 1117019159478976584) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7453205263087864905748) (lf 2023603) (lf 2023603))) (node (node (lf 10477894764999764770828) (lf 92363808899100) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325083) (lf 8633895980591412068404) (lf 12819325083) (lf 12819325083)) (node (lf 16711950553) (lf 9150666041026793046100) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 7010483408616565243930) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 954875276826345500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 9371999930721760002100) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 9372063010803357253738) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 7453340379872779288612) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3490121) (lf 855775195645329446) (lf 548883)) (node (lf 6715398561535624495238) (lf 1026938369496236060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 8265060179407863906358) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 6051252706886319079432) (lf 15772459235) (lf 15772459235))) (node (node (lf 112159850864772) (lf 3375481) (lf 909831585313407038) (lf 112159850864772)) (node (lf 1351106279510458404) (lf 9371783751342576058408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 9150639005135377612858) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205353373736) (lf 7453178237092054122508) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981059645083369476) (lf 126452897726536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 7822239236948668891180) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 8412697194487219961932) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783975) (lf 909811792090447894) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509830173) (lf 819754091852234780) (lf 6509830173) (lf 6509830173)) (node (lf 105015911309471) (lf 8265060178308352278580) (lf 105015911309471) (lf 105015911309471)) (node (lf 794709) (lf 9372062999808240975958) (lf 794709) (lf 794709)) (node (lf 3326231) (lf 7969903251635556663322) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 7969786166841337839658) (lf 1409359877)) (node (lf 3288670245) (lf 1035953265466703900) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852101) (lf 8855401025763917086774) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603338648727093284) (lf 7305766411889671651336) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433745) (lf 98965106622475) (lf 909834883848290372) (lf 1433745)) (node (lf 3288719399) (lf 8043735271623384268840) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 1053958868151468104) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 7453250294686092181516) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14563844233) (lf 1035945568885194763) (lf 14563844233) (lf 14563844233)) (node (lf 3691307031) (lf 7896161321232462676012) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 8412679184486756958292) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640414) (lf 91266847391766) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013887651) (lf 954863182198259740) (lf 12013887651) (lf 12013887651)) (node (lf 175926021586976) (lf 8265105214304626065460) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825364418591) (lf 8634103170363527299168) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211559) (lf 7453250305681208459296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 972870984980430890) (lf 13221666949)) (node (lf 792726454291169416) (lf 7527046293573482151976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291179273090748661770) (lf 9150611981338590085174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 7674755336560062316552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 918828891043889196) (lf 999907976310145094) (lf 5435957257)) (node (lf 1450033) (lf 9150566937645734903848) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1026943867054456904) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974480) (lf 8191327223218675843084) (lf 1974480) (lf 1974480))) (node (node (lf 120409073901723) (lf 1117019160485757030) (lf 120409073901723) (lf 120409073901723)) (node (lf 434217) (lf 9150638997438796218412) (lf 434217) (lf 434217)) (node (lf 66526963769429) (lf 9371954912317672259668) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 972886377069330454) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 1116994970222805020) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412128323) (lf 8634085131775761973300) (lf 46734412128323) (lf 46734412128323)) (node (lf 122610245099679) (lf 9371981942711529554020) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 972865487824945184) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11342520453) (lf 3260783) (lf 8191327243009885143088) (lf 11342520453)) (node (lf 102815948431523) (lf 9150395800859894513704) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173398212802) (lf 8043735281518988918842) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500754985) (lf 7010429357724455305228) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 1116991671687872523) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 9150666016837537234984) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 1144042956669141064) (lf 14295916691) (lf 14295916691)) (node (lf 135255098540210) (lf 747678908983590932) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228128799) (lf 1008898681950502940) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 8633913994989921583156) (lf 105015911276715) (lf 105015911276715)) (node (lf 6107521051) (lf 8486484176279750525014) (lf 6107521051) (lf 6107521051)) (node (lf 3293453) (lf 7969714100451206758426) (lf 3293453) (lf 3293453))) (node (node (lf 56628540153895) (lf 1035940071326973980) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276495052932) (lf 8264979114614571089974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332287299617) (lf 5903588682303826657288) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211583) (lf 855774096536354852) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 8191246172719034187814) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1026940568519524380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442438) (lf 8043735279319965663286) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363))) (node (node (lf 139275) (lf 3473785) (lf 936853183077679166) (lf 139275)) (node (lf 97318390292645) (lf 981877083783888936) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 963882476215304264) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098538) (lf 7453205258689818394636) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12147925125) (lf 139647037456456) (lf 12147925125) (lf 12147925125)) (node (lf 3557187621) (lf 9371765739143089799212) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 9371927886321861476428) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 909815090625380374) (lf 16577781943) (lf 16577781943))) (node (node (lf 123156108132496) (lf 963869282075574300) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551833775) (lf 9150503893848021368884) (lf 140200551833775) (lf 140200551833775)) (node (lf 696349) (lf 8855446081551400173658) (lf 696349) (lf 696349)) (node (lf 3277083) (lf 7969930273233320935450) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 855777394668585002) (lf 2483134469)) (node (lf 7046766629) (lf 1144039658134208540) (lf 7046766629) (lf 7046766629)) (node (lf 48933166948361) (lf 8412697182392592056374) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909249589412) (lf 8191210127429340741640) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695879) (lf 123154362794012) (lf 972885278631592004) (lf 1695879)) (node (lf 4228243499) (lf 8634031081983163662376) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 981902372551442504) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 7969786150348663422988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14496825492) (lf 1035947767908483083) (lf 14496825492) (lf 14496825492)) (node (lf 104465887019174) (lf 8486457131592242069548) (lf 104465887019174) (lf 104465887019174)) (node (lf 1108007568621101266) (lf 9150548947436481200212) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310257855) (lf 909823886718533654) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29140078370853) (lf 1026920777309929500) (lf 29140078370853) (lf 29140078370853)) (node (lf 13356277955) (lf 8855401024664405458996) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424395685918) (lf 8634112177562782056544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 7305766425083811184672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3506535) (lf 7674701315354766327856) (lf 188423)) (node (lf 1400875) (lf 9371720700947792756776) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 9371981917422762115126) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008761233574) (lf 936823496263729160) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9731940489) (lf 819754091852234763) (lf 111058057232458) (lf 9731940489)) (node (lf 7583703085) (lf 8634085125178692206632) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670284) (lf 1117015860944044104) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16174940336) (lf 972858889278242836) (lf 16174940336) (lf 16174940336))) (node (node (lf 119859250970779) (lf 1117021358502264843) (lf 119859250970779) (lf 119859250970779)) (node (lf 1405189058061565992) (lf 819754093060210740) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 136903762043093) (lf 9371972926716181774420) (lf 136903762043093) (lf 136903762043093)) (node (lf 3482023) (lf 936859778536783894) (lf 3482023) (lf 3482023))) (node (node (lf 125905424130181) (lf 117653516124188) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042054213) (lf 8855464075059188760628) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579551) (lf 9150666049822886068324) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326257) (lf 747687705076613156) (lf 3326257) (lf 3326257)))) (node (node (node (lf 221195) (lf 3375473) (lf 7305793463174249873470) (lf 221195)) (node (lf 129204361715875) (lf 7822239234749645635624) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 9150539925943575281722) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 7674512144379207122956) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 963870384875814966) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 810742495758942252) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 7896161338824648720460) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 7453340371076686266388) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596059) (lf 1080956277062172700) (lf 6375596059) (lf 6375596059)) (node (lf 1532085) (lf 963869282075738164) (lf 1532085) (lf 1532085)) (node (lf 122610245066907) (lf 8412724221582542372950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120682653817520134) (lf 1144026463994478620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56629748359235) (lf 9150422830154240180278) (lf 56629748359235) (lf 56629748359235)) (node (lf 123710025113761) (lf 7453115184498247565320) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 8191264186018032074788) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7453250308979743342630) (lf 155653)) (node (lf 127004935774371) (lf 1035944469373550620) (lf 127004935774371) (lf 127004935774371)) (node (lf 56630687948871) (lf 1008906378532159542) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 855758700152012808) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 7674737351848366751806) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 8633895973994342301736) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 8412724206189379584058) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 738667307118805004) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 1144014369970962486) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 5704933397) (lf 8634031101774372962380) (lf 5704933397) (lf 5704933397)) (node (lf 7986798679) (lf 7674755343157132083220) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112095) (lf 954857684640038940) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 1053941275965325364) (lf 4228341815) (lf 4228341815)) (node (lf 122060489179290) (lf 8855464093750886432854) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227925) (lf 792718203792261146) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3342673) (lf 909818391173873702) (lf 1597575)) (node (lf 57727112241189) (lf 1144034160575987740) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 8855392018564662329398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 7453232278088559411208) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 3416479) (lf 999903577860980798) (lf 385035)) (node (lf 11879686309) (lf 7822338313941447966760) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 1080976068271767624) (lf 7449731143) (lf 7449731143)) (node (lf 15772434602) (lf 7453223273088327909388) (lf 15772434602) (lf 15772434602))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170901) (lf 1035922479140896812) (lf 12148170901) (lf 12148170901)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264484952) (lf 855774093314916374) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11208532131) (lf 1053941275965161500) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 8412670159695316156468) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690034767) (lf 9150621008329054142554) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7010501426313609642016) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 891806191687614506) (lf 10000343173)) (node (lf 7046766601) (lf 1080992560946429980) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745161) (lf 8412724203990356328502) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616103) (lf 7674728314962298044424) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 810740300963545128) (lf 7969930297422576746566) (lf 1187857)) (node (lf 11879702699) (lf 8265105207707556298792) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1080981565829988424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 855760901994168332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738724379) (lf 1035951066443415563) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161190) (lf 9150548925446248644652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 9150566961834990714964) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243140798) (lf 972881979022753814) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88255274414891845003001860) (lf 1144014369366392860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 8486484157588052852788) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 9150639026026098540640) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 855771897513099296) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3359083) (lf 882802290967740464) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 7896017203845363302440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 9372026953419035902006) (lf 129206509461699) (lf 129206509461699)) (node (lf 66527500755045) (lf 666609712141336588) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 963869285364187188) (lf 999917871914795096) (lf 11879456905)) (node (lf 97318524526761) (lf 9150611973642008690728) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 1117018059967332424) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 693635713455046676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 15944730714125) (lf 810740295393411100) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 8264961099116549947444) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930389) (lf 8855491114249139077204) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 999917870841004054) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113757855906) (lf 131948912115740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 9150620987438333214772) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918370892693662) (lf 9372063008604333998182) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522869) (lf 792723701350400036) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 7305766428382346068006) (lf 286731)) (node (lf 100617059360931) (lf 1144030862041055260) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 1116992771199664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 5903651732698609958920) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 3473779) (lf 891817187206545470) (lf 112711552868493)) (node (lf 26941055131661) (lf 7822257249148155150376) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260748) (lf 9150620990736868098106) (lf 114362968260748) (lf 114362968260748)) (node (lf 108807456308923179341512744) (lf 972854491231731724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801122309) (lf 116557292929096) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 9150395803058917769260) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 8043744298613848326220) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 81371243282452) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966841503) (lf 1080958476085461020) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 7822338320538517733428) (lf 69823216705591) (lf 69823216705591)) (node (lf 745557) (lf 9150639020528540401750) (lf 745557) (lf 745557)) (node (lf 3227927) (lf 7453367395972985421850) (lf 3227927) (lf 3227927)))) (node (node (node (lf 873787397950718084) (lf 3424599) (lf 999890384124100646) (lf 873787397950718084)) (node (lf 2751782921) (lf 1080987063388209180) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745223) (lf 8265105215404137693238) (lf 57730333745223) (lf 57730333745223)) (node (lf 1603338648727339044) (lf 765686710423339016) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 8855355982071061905448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 1008922871206674504) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 7969741114352389636108) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 1144030862645379156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 9372062994310682837068) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040024) (lf 891803990382395414) (lf 2040024) (lf 2040024))) (node (node (lf 11476983971) (lf 837769590141796380) (lf 11476983971) (lf 11476983971)) (node (lf 516129) (lf 9150539922645040398388) (lf 516129) (lf 516129)) (node (lf 69825498701855) (lf 9372026973210245202010) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 7453232291282698944544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 909820590197129258) (lf 11074117765)) (node (lf 97318121808009) (lf 1144050653250650140) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979623499) (lf 9371954895824997842998) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 7674737322161552801800) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 1080956277062172679) (lf 972886378143219782) (lf 5435957261)) (node (lf 12819226795) (lf 9371909852132142661672) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 1080983764853276744) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662138960) (lf 7969903243938975268876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450601) (lf 9150611975841031946284) (lf 450601) (lf 450601)) (node (lf 66526963769431) (lf 8634085149367948017748) (lf 66526963769431) (lf 66526963769431)) (node (lf 3219847) (lf 909834881834975254) (lf 3219847) (lf 3219847))) (node (node (lf 125905424130211) (lf 1026922976333217820) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 9371927873127721943092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862815) (lf 9372063005305799114848) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440941) (lf 7969903254934091546656) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605864921497911300) (lf 3539307) (lf 909823888732012592) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 8486313014205142695976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576194228418) (lf 9150503897146556252218) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129454243913) (lf 6124985642184786214924) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027202705) (lf 1035926877187244043) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 9371981909726180720680) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 1144040757645852744) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 7453223277486374420500) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 918826688060915740) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 8855256909476329340980) (lf 12550824107) (lf 12550824107)) (node (lf 1117015867454570708) (lf 9372026969911710318676) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195149) (lf 7231844337501482516506) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855876) (lf 963882476215304220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964839618) (lf 9150666023434607001652) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332690018337) (lf 9372063014101892137072) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 7674701308757696561188) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 7453367402570055188518) (lf 548899)) (node (lf 8486285992611741450374) (lf 1080981565829988380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 9150503894947532996662) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789635) (lf 7453205256490795139080) (lf 15369789635) (lf 15369789635))) (node (node (lf 918828891648401540) (lf 3408249) (lf 909831585716060222) (lf 918828891648401540)) (node (lf 1351106279510458380) (lf 918826688061177896) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 9150666026733141884986) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 7969687071156861091852) (lf 1925227) (lf 1925227))) (node (node (lf 12147925139) (lf 126450682888203) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 7896026213243641315372) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 8486484170782192386124) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114783959) (lf 972862187813158934) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756950164884652048) (lf 98960878764060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 8412634130898297126964) (lf 140200551866551) (lf 140200551866551)) (node (lf 794701) (lf 8412724223781565628506) (lf 794701) (lf 794701)) (node (lf 3162395) (lf 8191264180520473935898) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 792726999885283370) (lf 2483101701)) (node (lf 26940786647049) (lf 1053967664244621340) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 9150548930943806783542) (lf 57729796874309) (lf 57729796874309)) (node (lf 125909316706469) (lf 7453340364479616499720) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 126452897726475) (lf 7969930296323065118788) (lf 1695889)) (node (lf 4228259887) (lf 8265096200508301541416) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1080980466318344264) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 7969759128750899150860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14563942537) (lf 1117010364392734806) (lf 14563942537) (lf 14563942537)) (node (lf 34638307581975) (lf 8043735273822407524396) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 8486466160781729382484) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640382) (lf 792726996127137814) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15235113123) (lf 963870381587218460) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 8412679166894570913844) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 8855464099248444571744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 8191147090228696973344) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 93465871188010) (lf 13221798021)) (node (lf 92919873962120) (lf 8264916056523206393896) (lf 92919873962120) (lf 92919873962120)) (node (lf 99740291233317385855918090) (lf 9371972910223507357750) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805189808295) (lf 909801898499457032) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 1035922479140667403) (lf 108859033976902) (lf 3288604689)) (node (lf 3288703017) (lf 9371927866530652176424) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 1035951066443415624) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974448) (lf 972854492306014220) (lf 1974448) (lf 1974448))) (node (node (lf 120409073868947) (lf 1117019159478976523) (lf 120409073868947) (lf 120409073868947)) (node (lf 991285) (lf 9150666019036560490540) (lf 991285) (lf 991285)) (node (lf 66526426865737) (lf 8486529211176512684116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 999907975236206614) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 1144016568389681180) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042021443) (lf 9150593965840568942644) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 8855491123045232099428) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 87968313049120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11342585993) (lf 3285391) (lf 972874283515314224) (lf 11342585993)) (node (lf 129204227498147) (lf 9371756729744811786280) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 8265096210403906191418) (lf 1679437) (lf 1679437)) (node (lf 57731273269289) (lf 7231790286609372577804) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 1144013270459334708) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 9372026945722454507560) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698602707) (lf 1117024657037197384) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 6375612447) (lf 1026913080728420380) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 9150422829054728552500) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 8855419057754612645974) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 6493992588950267789338) (lf 3162383) (lf 3162383))) (node (node (lf 56628540203047) (lf 1053954470104891420) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 8412553067204515938358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 6051162634893771505672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244351) (lf 891802893555384356) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 891803992664358950) (lf 1335429)) (node (lf 1384489) (lf 1035947767908483100) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 8265096208204882935862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 7453223270889304653832) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3506553) (lf 936853183480332350) (lf 253969)) (node (lf 11879686315) (lf 1026913080728682536) (lf 11879686315) (lf 11879686315)) (node (lf 5302214727) (lf 981896874993221704) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545428901930) (lf 7969714092754625363980) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14295408773) (lf 1035940071326973963) (lf 14295408773) (lf 14295408773)) (node (lf 3557187605) (lf 7822257251347178405932) (lf 3557187605) (lf 3557187605)) (node (lf 52232775721043) (lf 8412724216084984234060) (lf 52232775721043) (lf 52232775721043)) (node (lf 16577650871) (lf 972865486348091414) (lf 16577650871) (lf 16577650871))) (node (node (lf 1335331) (lf 981883680853491740) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 9371864822732938641460) (lf 140200551833759) (lf 140200551833759)) (node (lf 630813) (lf 9150593986731289870426) (lf 630813) (lf 630813)) (node (lf 3293467) (lf 8191327230915257237530) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3293535) (lf 855777395071238186) (lf 4630618117)) (node (lf 57727112224777) (lf 1053968763756265500) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8634058111277509328950) (lf 57729259970569) (lf 57729259970569)) (node (lf 125909249589412) (lf 855758702970912776) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433759) (lf 126450682527755) (lf 999906876395864132) (lf 1433759)) (node (lf 7449468971) (lf 8855392010868080934952) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1008923970718318664) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567638062) (lf 792710507210866700) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14496727176) (lf 1117012563415990362) (lf 14496727176) (lf 14496727176)) (node (lf 1107989974220161190) (lf 8855392013067104190508) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108004270019068102) (lf 9371909876321398472788) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114775774) (lf 972874282441244694) (lf 17114775774) (lf 17114775774))) (node (node (lf 55528357437477) (lf 1035927976698888220) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 9150548929844295155764) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 8855473106447699329120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 7453340377673756033056) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3178857) (lf 7969849220534656024624) (lf 319495)) (node (lf 32438747504683) (lf 6715425583125804515368) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 8855491097756464660534) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108012517094375590) (lf 8191327221019652587528) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715085) (lf 837768495797583924) (lf 972891875701358672) (lf 10805715085)) (node (lf 62125695672337) (lf 8855446054063609479208) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322190992) (lf 1144037459110920264) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 81370839957524) (lf 974899) (lf 974899))) (node (node (lf 119859250946194) (lf 1117024657037197323) (lf 119859250946194) (lf 119859250946194)) (node (lf 1531963) (lf 7527091336166825705524) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 8634112170965712289876) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 972888576092618774) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 119852807815196) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 9150611980239078457396) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918371161194702) (lf 9372026978707803340900) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375413) (lf 7453250307880231714852) (lf 3375413) (lf 3375413)))) (node (node (node (lf 352267) (lf 3408241) (lf 7674728344649111994430) (lf 352267)) (node (lf 129205167022243) (lf 7896026211044618059816) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 9371900854828492554298) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738633) (lf 7969660049559096819724) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 1008906381149601846) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 8043735291414593568844) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 855765300040679444) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 1116985074618007580) (lf 4228112407) (lf 4228112407)) (node (lf 1532077) (lf 981883680853655604) (lf 1532077) (lf 1532077)) (node (lf 122610245001371) (lf 8486511197877514797142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7969741122048971030554) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120685952419553286) (lf 963886874261880860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 9371783759039157452854) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 5682263782215928414216) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375425) (lf 909817291662245924) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7453277330577507614758) (lf 286725)) (node (lf 100617059377319) (lf 1053958868151468060) (lf 100617059377319) (lf 100617059377319)) (node (lf 98530627489893313900199942) (lf 1026920777310076982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709555343520) (lf 909801896485765128) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 7969885257028256448574) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 8855256902879259574312) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912724033677) (lf 9150593969139103825978) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 765688905285681164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004465171) (lf 1035930175722176523) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550840499) (lf 8412526040109193527340) (lf 12550840499) (lf 12550840499)) (node (lf 5973385285) (lf 8855392030659290234956) (lf 5973385285) (lf 5973385285)) (node (lf 7986798647) (lf 909808495971876884) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595743) (lf 981879282806915100) (lf 14966595743) (lf 14966595743)) (node (lf 8523341883) (lf 1080962874132201524) (lf 8523341883) (lf 8523341883)) (node (lf 120410617757850) (lf 9150611998930776129622) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293461) (lf 7453340374375221149722) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3391829) (lf 909818391576526886) (lf 1335443)) (node (lf 3288670247) (lf 1026943867054456860) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 55531981545509) (lf 747672311913824264) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385055) (lf 3359103) (lf 999903578263633982) (lf 385055)) (node (lf 97318390243469) (lf 8265060171711282511912) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1117004865827602504) (lf 7449862223) (lf 7449862223)) (node (lf 15772237994) (lf 7969732107153134878732) (lf 15772237994) (lf 15772237994))) (node (node (lf 10256777031044682629126) (lf 1035944469373550603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 1116987273641525292) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 9150621000632472748108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712122584) (lf 909817289648668694) (lf 16712122584) (lf 16712122584))) (node (node (lf 11476967587) (lf 1080962874132037660) (lf 11476967587) (lf 11476967587)) (node (lf 1144019320927797406) (lf 8486457135990288580660) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701915) (lf 9371981937213971415130) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7453223284083444187168) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 891806192090267690) (lf 11074084997)) (node (lf 97318121824421) (lf 1117021358502264860) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 8634085132875273601078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273252903) (lf 7969876220142187741192) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 819747500218302504) (lf 936857581124190278) (lf 1140957193)) (node (lf 11879702695) (lf 8412679160297501147176) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 1117010363385823304) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913457) (lf 855760902396821516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 1117015861950873696) (lf 50031738740763) (lf 50031738740763)) (node (lf 450613) (lf 9150566939844758159404) (lf 450613) (lf 450613)) (node (lf 48934106603593) (lf 9371927890719907987540) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 999903577189629974) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044227608580) (lf 954865381221548060) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15235342531) (lf 8634058110177997701172) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862871) (lf 9371999954911015813216) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326251) (lf 882793495277371424) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3391851) (lf 7969885249331675054128) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8043591156435308150824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 9372062982216054931510) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273498697) (lf 5682263784414951669772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940553) (lf 981883683873701940) (lf 118754638626904) (lf 14026940553)) (node (lf 132503030849709) (lf 9371972902526925963304) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1053968763756265544) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7231844334202947633172) (lf 2023651) (lf 2023651))) (node (node (lf 1946378253) (lf 819747494782369820) (lf 1946378253) (lf 1946378253)) (node (lf 1414162721943142426) (lf 8412535051706494795828) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272277) (lf 9150639019429028773972) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 118754235842582) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 136347495497756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 8855491096656953032756) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371950412022486253726) (lf 9150666053121420951658) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309881) (lf 7231979450987862016036) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 7453340380972290916390) (lf 548875)) (node (lf 127005875298467) (lf 981902372551442460) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 7822338321638029361206) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181492323) (lf 7453178234893030866952) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 3539315) (lf 7674755366246876266558) (lf 112711552835717)) (node (lf 24741897609229) (lf 8264979106917989695528) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 9371981919621785370682) (lf 112713499443340) (lf 112713499443340)) (node (lf 108807751456828358694338600) (lf 7231817308207136849932) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10182836931262867980292) (lf 123154362794056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388643) (lf 6863008545114027376684) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 8265105227498765598796) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 720660604922314774) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 1116987273641295900) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 7896125296833490157620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 745549) (lf 9150666042126304673878) (lf 745549) (lf 745549)) (node (lf 3277079) (lf 7453376403172240179226) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3490135) (lf 91266847932454) (lf 1089541)) (node (lf 7046766631) (lf 1117015860944044060) (lf 7046766631) (lf 7046766631)) (node (lf 48933166964745) (lf 8486466144289054965814) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134550210374361710628) (lf 792708308187611144) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187975) (lf 3473791) (lf 891820485338775620) (lf 1187975)) (node (lf 1433647) (lf 9150503887250951602216) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1026937269984591944) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574827) (lf 747674510937079820) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805747849) (lf 981902375571374166) (lf 10805747849) (lf 10805747849)) (node (lf 4228309031) (lf 8486421102795223040044) (lf 4228309031) (lf 4228309031)) (node (lf 135804653084887) (lf 8043744303011894837332) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 909818389160312854) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 100060390408220) (lf 12013854883) (lf 12013854883)) (node (lf 4228259873) (lf 9371900851529957670964) (lf 4228259873) (lf 4228259873)) (node (lf 69825364451415) (lf 9372063002007264231514) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 7969741125347505913888) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 909820590599782442) (lf 13221601413)) (node (lf 792726454291169416) (lf 6641602578033813061672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829979639883) (lf 8486529194683838267446) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214755541699262988326) (lf 7969885227341442498568) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731785) (lf 1116985075625295912) (lf 972886378545872966) (lf 2214731785)) (node (lf 12819226791) (lf 8265123222106065813544) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1117012562409111624) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662138928) (lf 909804097522712588) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 102815008776339) (lf 1053968763756265483) (lf 102815008776339) (lf 102815008776339)) (node (lf 991287) (lf 9371972904725949218860) (lf 991287) (lf 991287)) (node (lf 66526426882121) (lf 8855446078252865290324) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 107759119400982) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 1035930175722176540) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 8412724202890844700724) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 8855473108646722584676) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457325) (lf 909815092638990368) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152082650513412) (lf 3162479) (lf 936845486496284720) (lf 9740205152082650513412)) (node (lf 96218878664867) (lf 8633886966795087544360) (lf 96218878664867) (lf 96218878664867)) (node (lf 1053962173398221003) (lf 9371864826031473524794) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129454243881) (lf 6272559594774731063308) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7674638256168252833928) (lf 1053941277911760948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 9150638995239772962856) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 1080992560946430024) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 738671709728833556) (lf 1859763) (lf 1859763))) (node (node (lf 2214846491) (lf 954855485616750620) (lf 2214846491) (lf 2214846491)) (node (lf 12550824091) (lf 9150404814656219037748) (lf 12550824091) (lf 12550824091)) (node (lf 1794139) (lf 9372062998708729348180) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1008918473160097820) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 9372062981116543303732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 8191210142822503530532) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 7453376409769309945894) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1117010363385823260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035941177349128326) (lf 9371864823832450269238) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603))) (node (node (lf 112161729937549) (lf 3424633) (lf 7969930293024530235454) (lf 112161729937549)) (node (lf 1351104630041640972) (lf 954855485617012776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 9372062984415078187066) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 7231844329804901122060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295408787) (lf 136348502523976) (lf 14295408787) (lf 14295408787)) (node (lf 6863008549520194945170) (lf 8264961094718503436332) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112082825364) (lf 8855419052257054507084) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783927) (lf 999883785980035094) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813471) (lf 918833285130780700) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866543) (lf 8486421107193269551156) (lf 140200551866543) (lf 140200551866543)) (node (lf 794653) (lf 8486511200076538052698) (lf 794653) (lf 794653)) (node (lf 3195163) (lf 909811794104107034) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 7231979454286396899370) (lf 4630585349)) (node (lf 57727649128485) (lf 1080989262411497500) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 9371909859828724056118) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369781444) (lf 7674701293364533772296) (lf 15369781444) (lf 15369781444))) (node (node (lf 1302663) (lf 98965106622492) (lf 936856481612562500) (lf 1302663)) (node (lf 7449485359) (lf 8412670153098246389800) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 1117009263874179144) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 765688909446594572) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10738630792) (lf 1117010363385823243) (lf 10738630792) (lf 10738630792)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 8634040113371674230868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563509310) (lf 909820588183601174) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8338730055520019054755) (lf 981884780365135900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 8486466143189543338036) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664186910) (lf 9150612004428334268512) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3260711) (lf 792721502327144480) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231979457584931782704) (lf 7231862348606289805445)) (node (lf 96768366002312) (lf 8412490009113151242280) (lf 96768366002312) (lf 96768366002312)) (node (lf 99740291233317385788735498) (lf 8855473083357955145782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255434215622) (lf 909801898902110216) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 8191327257303536304202) (lf 5436088337)) (node (lf 26941055115281) (lf 8412724196293774934056) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178579089) (lf 1053965465221333064) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174940336) (lf 76973196771340) (lf 16174940336) (lf 16174940336))) (node (node (lf 102265185853586) (lf 1144040758250029158) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120606761) (lf 9372062976718496792620) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769417) (lf 8855464092651374805076) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 108858631045142) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063557) (lf 112155286896668) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 9371954894725486215220) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 9150639028225121796196) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 6494001601647080685604) (lf 3244337) (lf 3244337)))) (node (node (node (lf 756683911430455428) (lf 3309935) (lf 999895881682239536) (lf 756683911430455428)) (node (lf 129205167038635) (lf 819747495990444072) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 8486457139288823463994) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 7305577262904345001996) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 100064618414134) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 9372062974519473537064) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 1144046255204073544) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 765693307493105684) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080595991) (lf 1035920280117379100) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 918833285130944564) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 9150566962934502342742) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 7453223280784909303834) (lf 3211535) (lf 3211535))) (node (node (lf 88858040197222780681601030) (lf 1080976068271767580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276964839556) (lf 8486340043499488362550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025179345) (lf 6272523563778688778248) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 7674755351953225105444) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 7674755353052736733222) (lf 1597573)) (node (lf 26940786663461) (lf 1053962166686400540) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 8412670160794827784246) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442819) (lf 738665112659066888) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 3539321) (lf 8191327250706466537534) (lf 385041)) (node (lf 11611234469) (lf 1035920280117641256) (lf 11611234469) (lf 11611234469)) (node (lf 6375989323) (lf 1008918473160097864) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 720652913575460876) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295670933) (lf 1117004865827602443) (lf 14295670933) (lf 14295670933)) (node (lf 3557072917) (lf 9150422824656682041388) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 8634085144969901506636) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372063017957162926262) (lf 87967909806102) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2617548835) (lf 1008905279020367900) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 7896161325630509187124) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12839366270349736509468) (lf 9371954915616207143002) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3391773) (lf 972862188887408666) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7453367404769078444074) (lf 2483200005)) (node (lf 3288670217) (lf 1080990361923141660) (lf 3288670217) (lf 3288670217)) (node (lf 57730333810761) (lf 8855419040162426601526) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369535652) (lf 855758703373565960) (lf 15369535652) (lf 15369535652))) (node (node (lf 1695903) (lf 136347495137287) (lf 999906876798517316) (lf 1695903)) (node (lf 4228243495) (lf 9150539916047970631720) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 1026938369496236104) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332299202606) (lf 7231979437793722482700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14496825480) (lf 1117012562409111563) (lf 14496825480) (lf 14496825480)) (node (lf 135252682399922) (lf 9150539918246993887276) (lf 135252682399922) (lf 135252682399922)) (node (lf 1108007568621101254) (lf 8265123246295321624660) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17114775742) (lf 96764002959382) (lf 17114775742) (lf 17114775742))) (node (node (lf 55528894308389) (lf 1053942375476805660) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 9371909858729212428340) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 9150621011627589025888) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 7969849211738563002400) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3228009) (lf 8191210149419573297200) (lf 581639)) (node (lf 58826892337187) (lf 810740296735686696) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410282221763) (lf 9150639002936354357302) (lf 120410282221763) (lf 120410282221763)) (node (lf 135255433986214) (lf 972852293282758664) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 11879456909) (lf 98965106786356) (lf 999913473465630800) (lf 11879456909)) (node (lf 7583703081) (lf 9150593959243499175976) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823360118928) (lf 1035953265466703944) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 7231817312605183361044) (lf 811091) (lf 811091))) (node (node (lf 981886983952621714) (lf 1144050653854679160) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576050203) (lf 7822239241346715402292) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 8855473099850629562452) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 999910174259494934) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565637) (lf 123151745351708) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 9371972909123995729972) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265145767599913156766) (lf 9372063007504822370404) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391797) (lf 7969759141945038684196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 614411) (lf 3441009) (lf 7969876249829001691198) (lf 614411)) (node (lf 837765199746654370) (lf 8043600163634562908200) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12248998395249496195084) (lf 9150548933142830039098) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66527500738601) (lf 8191020978444014092300) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013756563) (lf 1026920779659116598) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 8265096220299510841420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 7453367392674450538516) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375596055) (lf 810742494416699420) (lf 6375596055) (lf 6375596055)) (node (lf 1482925) (lf 1008905279020531764) (lf 1482925) (lf 1482925)) (node (lf 120410684874907) (lf 8855446079352376918102) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 7453250302382673575962) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120685952352403462) (lf 981901273039798300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 954863182198407222) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958062288) (lf 5903624711100845686792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473729) (lf 936838889829171236) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 792724800862027814) (lf 548869)) (node (lf 127005338443943) (lf 1080980466318344220) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1035927976699035702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 972852292208476168) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 8191246185913173721150) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9150404808059149271080) (lf 1417261) (lf 1417261)) (node (lf 114362968260804) (lf 9150611983537613340730) (lf 114362968260804) (lf 114362968260804)) (node (lf 66527500509225) (lf 792710503452557324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004465157) (lf 1116994971229945914) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170915) (lf 8486313016404165951532) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 9150539935839179931724) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 8191327227616722354196) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 1026915279751708700) (lf 12819095707) (lf 12819095707)) (node (lf 8523341879) (lf 1116991671688036404) (lf 8523341879) (lf 8523341879)) (node (lf 999919527894007962) (lf 9150621006130030886998) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 7969849208440028119066) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3490133) (lf 972868785957175334) (lf 1597587)) (node (lf 26940786663433) (lf 1035951066443415580) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874311) (lf 9371900852629469298742) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 6494019600652427411464) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 3383707) (lf 104460987465790) (lf 647199)) (node (lf 11879686285) (lf 8412634124301227360296) (lf 11879686285) (lf 11879686285)) (node (lf 14027448523) (lf 963886874261880904) (lf 14027448523) (lf 14027448523)) (node (lf 129207784521898) (lf 738667311682322444) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10256777044238822162438) (lf 1117009264881107028) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148056213) (lf 7822338316140471222316) (lf 12148056213) (lf 12148056213)) (node (lf 122610110882003) (lf 9150639015030982262860) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040054) (lf 972867685371379734) (lf 2040054) (lf 2040054))) (node (node (lf 12013838499) (lf 1116991671687872540) (lf 12013838499) (lf 12013838499)) (node (lf 9371806279240076607646) (lf 8634031088580233429044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690001999) (lf 9150639022727563657306) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178789) (lf 738678306798600224) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 7674755355251759988778) (lf 13221568645)) (node (lf 92919941079177) (lf 1144042956669141020) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527523827993837576) (lf 8855446061760190873654) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61029808136231) (lf 882780300735184904) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 819747494782369803) (lf 936857581526843462) (lf 2214731789)) (node (lf 12819243183) (lf 8486466136592473571368) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 1144031961552699464) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 7969885229540465754124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421737) (lf 8486511174787770613804) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882133) (lf 8412724220483030745172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 104460584468502) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552483) (lf 981886979388424220) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161633475) (lf 8855419039062914973748) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162911) (lf 9150666047623862812768) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375405) (lf 7969885240535582031904) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061023700435124228) (lf 3441003) (lf 891809490222497840) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 8264952085320225423400) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 954865381221662778) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731273498665) (lf 5903624713299868942348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 1008905281637974068) (lf 122053173510238) (lf 11879587985)) (node (lf 132503030849705) (lf 8855473075661373751336) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107603027) (lf 1080990361923141704) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7305631310497920057364) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 837761893560287260) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325099) (lf 8486322028001467220020) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 9371999948313946046548) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 7382827030) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 139646433034268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311429) (lf 9150639001836842729524) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 9372026982006338224234) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7305766427282834440228) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3424585) (lf 8191210143922015158310) (lf 286739)) (node (lf 127005875364007) (lf 1008923970718318620) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 8043699250522946633782) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504023779) (lf 7969687068957837836296) (lf 15504023779) (lf 15504023779))) (node (node (lf 94567664820356) (lf 3252619) (lf 7969903271426765963326) (lf 94567664820356)) (node (lf 26941055082509) (lf 9150422822457658785832) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968211596) (lf 8855491099955487916090) (lf 114362968211596) (lf 114362968211596)) (node (lf 108807751488355205487591464) (lf 7305604284502109274124) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10182981046450943836164) (lf 125353386082376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 9150548943038434689100) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 855768595756695574) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830097) (lf 1144008871808172060) (lf 2214830097) (lf 2214830097)) (node (lf 105015911309487) (lf 8043699249423435006004) (lf 105015911309487) (lf 105015911309487)) (node (lf 745501) (lf 9372026971011221946454) (lf 745501) (lf 745501)) (node (lf 3293463) (lf 7674755346455666966554) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3391835) (lf 7453277332776530870314) (lf 872488965)) (node (lf 57727112241161) (lf 1144037459110920220) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8634040096878999814198) (lf 57729259986953) (lf 57729259986953)) (node (lf 1603336999258325028) (lf 7231979435594699227144) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302673) (lf 3539327) (lf 7674755369545411149892) (lf 1302673)) (node (lf 3288719403) (lf 7896161319033439420456) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1035944469373550664) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 7305676342096147333132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14563942549) (lf 1008923973335646294) (lf 14563942549) (lf 14563942549)) (node (lf 4228309015) (lf 9150503889449974857772) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 8265105231896812109908) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826438225983) (lf 91266444738582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15235080355) (lf 918834384642424860) (lf 15235080355) (lf 15235080355)) (node (lf 401441) (lf 8043744285419708792884) (lf 401441) (lf 401441)) (node (lf 69825364418639) (lf 8486529217773582450784) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 747685506053357600) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 8191327239711350259754) (lf 11074183301)) (node (lf 96768366002340) (lf 6715389554328785485864) (lf 96768366002340) (lf 96768366002340)) (node (lf 99739700883462732043010058) (lf 8855464076158700388406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118569510) (lf 891787499989942280) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3288473609) (lf 1116985074618007563) (lf 999907975907491910) (lf 3288473609)) (node (lf 855780697969082534) (lf 8412697174696010661928) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 132506252353743) (lf 1144034160575987784) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792259289136) (lf 936825695286984716) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 120407194820755) (lf 1080990361923141643) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623145) (lf 9150620983040286703660) (lf 8120623145) (lf 8120623145)) (node (lf 53332287332425) (lf 9150593983432754987092) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 909835981346619414) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436579) (lf 1080966172666970140) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715075) (lf 8486511179185817124916) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202699612375) (lf 9150621013826612281444) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522861) (lf 972865487422292000) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152083120300038) (lf 3244399) (lf 936845486898937904) (lf 9740205152083120300038)) (node (lf 129204361732267) (lf 8855247895680004816936) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173263995074) (lf 7896161328929044070458) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 1116991672695062580) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 9371999924124690235432) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 1117021358502264904) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7453232284685629177876) (lf 1728691) (lf 1728691))) (node (node (lf 2214846487) (lf 981877083783626780) (lf 2214846487) (lf 2214846487)) (node (lf 12550758555) (lf 9371765743541136310324) (lf 12550758555) (lf 12550758555)) (node (lf 6376087627) (lf 8412697199984778100822) (lf 6376087627) (lf 6376087627)) (node (lf 3260685) (lf 7453205266386399789082) (lf 3260685) (lf 3260685))) (node (node (lf 56628003282983) (lf 1026932871938015260) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878448541828) (lf 7822257256844736544822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510223393) (lf 5682227753418909384712) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 855774096133701668) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7969885243834116915238) (lf 1106053)) (node (lf 8486322024707362447494) (lf 1008926169741606940) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575395639430) (lf 7896161326730020814902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772475619) (lf 6272631650169745866760) (lf 15772475619) (lf 15772475619))) (node (node (lf 112161729912964) (lf 3449251) (lf 8191291221909447508030) (lf 112161729912964)) (node (lf 1351106279510409228) (lf 963862685005971496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 954875276826345544) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098570) (lf 7305631306099873546252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283283) (lf 136347495497739) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 118761551593620) (lf 9150566957436944203852) (lf 118761551593620) (lf 118761551593620)) (node (lf 16577781975) (lf 855771894291628054) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813457) (lf 954862082686615580) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866527) (lf 8633995059783214399540) (lf 140200551866527) (lf 140200551866527)) (node (lf 696397) (lf 8634085152666482901082) (lf 696397) (lf 696397)) (node (lf 3244315) (lf 909811794506760218) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3211615) (lf 7453340383171314171946) (lf 1409392645)) (node (lf 2751766537) (lf 1117018059967332380) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745221) (lf 8265123229802647207990) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369781412) (lf 7969849198544423469064) (lf 15369781412) (lf 15369781412))) (node (node (lf 1433735) (lf 100064618266652) (lf 936856482015215684) (lf 1433735)) (node (lf 3154468903) (lf 8486457129393218813992) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 1144030862041055304) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291503) (lf 7010555458514021908492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118757994430600) (lf 1144031961552699403) (lf 118757994430600) (lf 118757994430600)) (node (lf 135802505322663) (lf 8412670155297269645356) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878962176198) (lf 8855401042256591503444) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1720444884026638398) (lf 972870983906312214) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1351717) (lf 1008906378532012060) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 8634040095779488186420) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664121374) (lf 9371972933313251541088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 7231979448788838760480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3457383) (lf 7305766433879904206896) (lf 73735)) (node (lf 96768365985928) (lf 9150359772062875484200) (lf 96768365985928) (lf 96768365985928)) (node (lf 113813212455107) (lf 9150620988537844842550) (lf 113813212455107) (lf 113813212455107)) (node (lf 135255434215590) (lf 7969930263337716285448) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 5436219409) (lf 819754097288069172) (lf 972888577569128522) (lf 5436219409)) (node (lf 62125695672361) (lf 8486511172588747358248) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 1080987063388209224) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174940336) (lf 909808493555531796) (lf 16174940336) (lf 16174940336))) (node (node (lf 119857371898002) (lf 1144040757645852683) (lf 119857371898002) (lf 119857371898002)) (node (lf 991273) (lf 6863008549512073887796) (lf 991273) (lf 991273)) (node (lf 123709622509781) (lf 9150611997831264501844) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 108859033698326) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 116553870278684) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 8486529193584326639668) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699579599) (lf 9371999957110039068772) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 7453232293481722200100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106507) (lf 3342703) (lf 96764406071344) (lf 106507)) (node (lf 102816082649251) (lf 7527091329569755938856) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 8855392020763685584954) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227529) (lf 7453151215494289850380) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 6715425585324827770924) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 1144050653250650184) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 792714905257377812) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 1053934678895296540) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 954862082686779444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 9371927891819419615318) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7969732114849716273178) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 1117004865827602460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8633913996089433210934) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 6493884492663606050824) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 7969903257133114802212) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 7969903258232626429990) (lf 1204359)) (node (lf 2751782949) (lf 1080983764853276700) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964805) (lf 8486457137089800208438) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 6494001586253917896712) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3187075) (lf 972881980096708670) (lf 647185)) (node (lf 95119232770189) (lf 1080956277062434856) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1026932871938015304) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 6493992581253686394892) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283269) (lf 963886877550231636) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 9371783753541599313964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 9150593979034708475980) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 765702099425329174) (lf 2039929) (lf 2039929))) (node (node (lf 2885984291) (lf 1026919677798285340) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298414) (lf 8043735278220454035508) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1826911) (lf 9150612001129799385178) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 84669778165786) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 882798992432857130) (lf 4630683653)) (node (lf 7046832169) (lf 1117019159478976540) (lf 7046832169) (lf 7046832169)) (node (lf 48933703852041) (lf 9150566945342316298294) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 136348502523932) (lf 107759522349124) (lf 1695919)) (node (lf 7449468967) (lf 9371900844932887904296) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 1035945568885194824) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361574202983892762670) (lf 7453340366678639755276) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 118757994430600) (lf 1144034161180262490) (lf 118757994430600) (lf 118757994430600)) (node (lf 135252212596902) (lf 9371900847131911159852) (lf 135252212596902) (lf 135252212596902)) (node (lf 1108007568553951430) (lf 8412697198885266473044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204243140798) (lf 891817184522125334) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 55528894341157) (lf 1080963973643681820) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 8265123228703135580212) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862875) (lf 9371981940512506298464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 8191210140623480274976) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3309929) (lf 855780693203468336) (lf 1122439)) (node (lf 58827831877675) (lf 7527082322370501181480) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 9371999931821271629878) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108012517094375590) (lf 999873891047030792) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940557) (lf 918833289090400308) (lf 114356592115792) (lf 14026940557)) (node (lf 62125695639569) (lf 8486529186987256873000) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670224) (lf 1053967664244621384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 7305604288900155785236) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 1144050653250650123) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 7896026217641687826484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272279) (lf 9150621005030519259220) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 111057654333462) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 125351037042716) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 8634112153373526245428) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918371161194654) (lf 9150639029324633423974) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3424565) (lf 765702103586127908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3457393) (lf 882809987549134910) (lf 1155085)) (node (lf 1053937981860438178) (lf 8412535045109425029160) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082885) (lf 8265123232001670463546) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731139051561) (lf 666609717644263436) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161240211) (lf 1035927976698888203) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 7896017206044386557996) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8412670172889455689804) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 882786897804951572) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858207) (lf 819749693805658140) (lf 6375858207) (lf 6375858207)) (node (lf 12483723436) (lf 1026919677798449204) (lf 12483723436) (lf 12483723436)) (node (lf 122060489244874) (lf 9150593984532266614870) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 7453277323980437848090) (lf 3178773) (lf 3178773))) (node (node (lf 96218610196643) (lf 1008922871206674460) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687899719) (lf 963870381587365942) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958062240) (lf 7453151213295266594824) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522881) (lf 8191327236412815376420) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49160c4923880eb017c03a524381ee00aa891c04522452c065808353168949060d181e48ef31de4055520f80b6483a91fc0eb247b12a4060523981d626ae25580c0931326240434777870e26aa3b9c0570156015c3b98777113e223c3ae878b00ce48e4091523b8d8e131291cc21b0656084291bc8030eb948d61db9216a35b46b40555189856e4622402c805102b228440a523385860302918c05701561dcc44f875d00d600148c542ed85da03028d7c0ab235e0492403c0ab0ee61ddc44f888f0eba201c0348007080948be03082c5018148a60bb8079245148b625585e4a4570ccc3db522981ea0ccc8eb522784d6003c0a352258d5633c290ac0cf09364852910c49300ae0edc910522380ae48862148406a43b4874055521f903a131290ec7770ec201aa8f7c0570066067c8f7826a8efb1df4055521b8e5e0e3290cc0570249485e34a8454a42b0904217874f80ae1d3a909c7730155462e8c581f6910f228c44386e2a373015c110803300cd466e05780bb0e5e1af436082f68f6f015c8dc883d0f6e07d40078005233546e602b87650f1e46e28d6d1ad03f51fd643987f4a4230a1c178520f81ea05d403d835d0666051c9038797a3621e5a3e1c83d0f8520363fc880c93132624055520d834a0782905c7750155482605782f0a40f03d4091426386ba098a8bfc06122fd48160c39203858e0e8a900c07b04c547fe0c38342a3fb0b1417851fb91521fa645187e8a3f346c43d151f790e61f028fac7c3107a1dc28f9c0dd054a0bc28f8c0dd054a47323a9c753104547be3e18015107a1d428f6c2c5042145fe162917e905f228c41751eba3621efa44ac89711291dee3bd80aa904b228c41251e9840a0cea3f3c20906751d6e3ad87e6a3cf134436b51e58dfe16a439a51e3830e0e9a8f0c30107160d828efc0db2305229645388a522dd477606c87aea3b702bc8c1519d84ca02ac8ce87bc8f77227c3dd51d98342191c0fe47b3911e1eca3b0c88f0ec1475e02c80ab235e04aa8eac8a70fcd46de3de91b705c11dae450876aa30f461c17051d3a1fe21128e8c62b232b1b8c8ca8844a39f037c8e6c04b011d470e03d805b0342470c13287b1239722843de51ada35a1eca8d4c05b238526263b9889f0ed11ebe020808e8eaf26244d081bf14611d4e05587570ef91d1e3d787b70e8e1d4c3ae880b235147263bb80aa8e9f02ac3b987770e8e1d3c3ae8807235346a403551c7911e201a8e2c7b7107a202a8e1c1a103ed47061db8523081546fe02c91bd805e03148c251bb80b2033c11e80ab0ee61ddc3a3874f0eba1e2c8dcc0670006048a8dbc8a10fa546d625380c0a36746bc05551aba35602aa8d8c88f0f1546be3c591ad911e1dda8d5c779227e048a3ebc7530fad46a600384068f0f227c3c3474b80b21d2a8d3c059006603348c2c067015646143ae51a590e61e628cbd1970f5d468e0ba8122a343227c3d7519f91421e52401c89f1005467645087748f3f1e7c0c9474b81ea02ac3b987750eee1d1c3a5874f0f3e1e543c5819302921684092478d8f1a21cc3da519b8246019c8ccc787232f227c3ae478191421e028cac8a71109464e0cf831d007a07028c8c7530f6d463e166833ea31b22a4432c8a310c9462e3db80ab0ea61dea0f5c2cb0501078e0f1801b03d546260d081f4a30f02ac3e89185913e1dca8c1c049011d460603082cd22ff068c108517d80c20b340d1821290ff22b436687598eb221fa8bdc6f50e6644068808722a2f3007401481e0a2ef011c88a51758966121a1d0c4b10bf90e7e1d080bb073d15662ac8728a2e706b40d786f0a2e31bdc3378722a2df1bd439a47dd91461f728b6c0e9033145ae38183ff0a4945a60c583a3017e178a8b3c70f0e512c161a98b048ff744e4015475b8eb61fea8b2c04b03c9458e3808734a18f1abc1ff90c6a19b15241ff90cc91132224371516189aa1b5a8afc7090e7945763858726a2b7039c1784829914e20a28acd1570de11f7e44b87dea2af00940138620a2ab0b2c13e5153859209fa8a8c3e3090d453e230848689c31cc436588a5114e21e226cc4d9016613828a6c019004e0fb28a5c1a5053a09f28a4c5310201447e1e0911ea28f12b41e08470a28b0b843d7889f0fa1450e03184150e2e104a8a0c809227f21cc3c6513d830a44bc38985e0a27702e40155139834e06a437845378e2e14dc03184ad082944de03184ad082544d62578470a26703ec27e51318dca1bac29c512f830a1772192c027077a0efc09083250de144b605680b5033144ae3848728a25317e425584dea24f02ec0cc51258e161ca2891c05f01c6092c03a512181ce0bd288fc4ad08d114f629e86e70a6d44760eb863ca23714e429b87172231443e1dd910ea23312a42efc063077210522edc5df017a176a88bc4a909bd445602f80e500e9444e0c285f909561782888c05f09521052887c47f221b129c234510b8952104a884c1df039e00aa883c1ab04f9441644988479146211a881c6ef0dce082419f5101912243fe45388a4a1fb15a439450fb81fe055a87cc6eb0dce195287bd0f71a9a151c6be50f78a96154469b50f589de13c401550f385b21b3a878c30107060d7a877c1ab059208625ffd0ef17fe155461550ef8a96153460150ed869a0d5c54250eb85b20a42874c4bb097e347a222c3ff0889) (ReplayFast.packedGroup 6 0x46b47ba52a38962104a950d0d7094a435294fd1b1253b0cc488b5229851a48a294dc2ff06bd00fe7bc803f20054a6625484daa52f0ee42958412a52b00a41f75293a27207928fcc5eb0a3e064c8fc8124a28b0ac432186c5228a07da948c5230255487e420879e8f2f210490f4403875e100a2d1c5a70b4604943cb8148a51f0cac1ce4403807e0894201528d8772106a93fc287012548560d0928c880749fc20180cf007e06841579279051600bc90a527fa4fe49a401f528da3421eec945c1f524ca09aa944c5190c7e106a3ccc1470f3209aa943c345021949fe201927f007d4a1689c81e8a507465c89452818ec201aa93fd1ad242e49f69368f24a4f7036c0475277a3821efa70dc751073d100e01f84030192386c93c4e49876a101a720c6bb1ca91d46389873a880700fc70d92690342016c157807b24ee37e4145887304ca18fc3df87c3236238140ba80f5024a1dec28c84030922392420d83b307721d4401d8e40a4ef04b493c828b24ed49e69368e88a4ef068415782650f861dc49368ed71d1249d601b8163010549ce01b80829c3700fc70d9269025a49c69368e049c3700fc70d9268a36f0abc8db8264a4d349b478c4e1ba4d237fc3ba91ad1c3549a61a09268a4df3b5c936c33124d744a43c69116a4d300fc0d082af04ca1efc3d981f523ba0cc476b877505523c9206cc0d900e9499e07a816d0eda1da48d887930246051c932c32b06b60e72924c3b907dd05962209022807f00fc0b252298072067c04191f504c905961d78faa807f00fc754828b01920594914812d1dde058c079803701061db43c191b11e5a445c1a3810c82cb3aa414581651d523bbc01b80c902c6020c3b691b10f0603cc086923f9e5a0d1488b41659d520324145812d1c4600bc033875f0ed6059244fc175113e12648125235a332019a914c23d1c45489e1df83bd0de1488e195818300be3cb402c8175222e44fc3bc849101820e6481284a50932408480e85f924a948660339199222d00fe01f8e23047a00fc7119217235a3f5a90bc0cf055e00cc144819f242b09943df92138ec2019a8f7c71323db171439d403f807e08fc8114775855e0a24055c03d23b100fe0968eef0082036c15791dd01220a1c79680ab01ae40742429013007e1dd48ecc19f063a09940e087ab0f7d47160b191a6a38703a426d416582ca020a8e0c7b3225146fe7ed91ad8096489a8d3c0f30f81468e8e5826506830a1c8ee433986721ba41a0519ba38a101a3b9c0610ee5462e252919a8e9705e43a5498980ee26228c4c05b231544de02d91ac864b014419248a780f647ba451c07d24291d1e02e8746914305bc8d3489f80ee46fa29bc5370a711f0615c87c084c701ec131489780fa485a447c07d2469223615e9228911701748ec4889893a4702442c16f24912206031923e90ef05bc90c4875892a488a439c2b7238501ae02b806a80cf015c033406d80ae01b2034c05700d101be02b806e828f01e40a341f580b607d2043c077010d022603b808884d301ec134426580f609920a4c0790291052e03c814a880f0174203408380ee020a228c07d08a1101602e840488170174205440980ba10220fcc05b03f107f602d81fc83ef016c0fb41fb80b607ea095c0590255049602c8124824f0164093412980b204a2091c0590245113e03e844e88a701f4229408580ee0212135c07b04d5115603e845490db225c4444855912e2152415c8971055203e44b880e9093225c424481b9146206a3e4c8a30f911e76451879c8e9b223c3a6485d911e21723d5c88f0f551e0e44787829083227c9094745913e1d12409c89f10d9200644f88128fff20043ff47ef90021fba3f1c8010fc51f3e40087ce905b210441648279082209a408c841102121a6440886890af220442b484b9102212a3aac8a70ea9218e453886290a3229c42847f98ff221da430c7f910c120fe3fc883e90471fe4411483d907a21d242fc83d10bd1f9641e87e48f5b20f43d6483990e620e23d2c8730f491d2645087488f5322843d446e3911a1b8a41ac88b0dc51d5644286e28b3b20d42ce40158eaa00523a8c75100291d363a680148e931d2400a47458e8a0052894c05b2311445e07a80592345442e03091ec8ab31c342ac50ef80c6442a3e9c0e5222d1ef6074912884230184108421980c2086210ac0610429084e0308212842f018410b441580c6105220bc063082d106603184188827018c20947af878244da3c5c06121dd02ae07a8175200a010406c82af00f61ebc04880ab04ca067c3bac2a91fad02ae099901f00be01643df87bd111e22843c587750fa6049405582e10a32147c29084910d82408480a912908260ee4243526381be023a930cdff02c637e292bc61d00551f3644087cca44f036c154808e9dd33ba40b0815f1ced3ba674c81631dd11f0603d817706ba495c0a3479580f61e943d0887311421f043ca9226a4bf0a1c8ef525d825a3bba92dc07b01b21efc13282870f5d481e0bb805b0666481a8e6c01f004e1052133c07b04d6099c0cf8287239a3f5a92cc5fb09bd106e031841aa4a3089c92852578f3209aa92ac5e10bc647de27985848f3347dc3cc525381d213723fbc83d0fed494606787b6a49f05d4926c3310f6d492e196832f1e5920663fc88188f27227c3c9524981e2048a923c02707e5)) (q (ReplayFast.packedGroup 6 0x46c43f84eef83421f0490780f31dad388e0b282b70342227c15b81a10f0a0adc0d091dd050e09943df91b10fe24774143804100ea068415b82650f7e1ecc10d88a7865a44a244fce3306ba09ac3df91b1240e38123f8d29d1e811e1675f835d04d61efc8d892071d1117ae0bb816d1f7509a68ee808f1c2601240af8dfe82cb400c95a816484cf02142c9819282cb00fc7bc900304d2388c1338ea90bd61fc47d5816d0f0a0314017805700f2227c075901d02ca01a43ae875f0ec621043b587a5010a12d40c9489fa00600fc7bc82691c46099c75485eb0f0a03143f88fab02da00bc02b8079113e1d743af876310821dac3d28491010a064c23985e7096a136c80e489f82da1e1416380c5005e015c03c806704364094178828701061da442084a52042062c9338f2c8fe3400c95a803f200609a41338ea90bd63de471180e7030606643c282c7018a00bc9148fd70fe21d7c3b58083050e0bc410d9023113e40742fd901f0e56110c39089e4913f227c79647f181ce019c10d87f08f0b0314017805700f205840b18fab1dde039c0c18199025e407c796817501ea1e143ae87610f0e049428f90210bf2409480e8499057647223c2c0670486408a2f5c2691c46099c75480c5005e400c7bc803f201a0ae41ae8177114e1d143c287950ed21d7410d8083010a01a4143847302ca40742f580eb1f56064c2f3901385e202fc26d45eb807e039c7bc900304ce3aa41348e23005e403445382b9018a48a47eb878504361d143b480850eba01a4041828720263bbc2f582f0a0271d143bf80f3238a0434087819b062e0f540f080532025229e7bc900304d2388c1338ea9018a00bc01f816102c63eac77780e7114e019c034821b046e3f5c2f587f185460bc22f5c0e7201a05dc1ae82b900ae02ec81285eb033204bc80f924b087e0e3480e872f0bf240822f5d00d02ee0d7415c80790fe21fd48cf91cb0bd61de2453c1611f5640340bb835d0572031402b80790eba1e4c3dd88410bd709ac007814b0ada12448128499094a407481085f9222644f439e426784d2388c133803f23e208dc7eb4267807e09a47118f792006099c7d580cd0bd61e1480682c7114e00cc95d48a7819a05b4033875d0ec61e1c3c987a503263cb407a8877222e051c0a485a106560d6c81087ab83160e723c2c7450eba019c00180050f811d161ae82b90f261eec3a2800f04d517ae06e815f1dde01241e9c2a7011d099e01f80dd04d2388c8018f7904ce40341638183235a3f5c2f5809d01a2407444090150066067c02b81990bf6407c216806d0eba0f4c3dd8eef24be09923a2c35d02ee051a2f5c1830066067c3c28f2c87a71d7c3d487810eba01e4079831d0e8a07040e18111050e0f4c2f5478580ce48643ae832b0f760e741ad92b504d5099e71191f11fae00cc06e82b906ba099c3df876100da4ae413387bf0f5600cc0cf80f3063a476445381c3050e0f3c2f5c08f009a404a134c03f04d24afc11c902284d33de480192231f5609a4754803f257e031c0b0819f00720a34041876d23621eac91f81c084d300fc7bc900324463eac1d5900d02da017c3d08fd7033e17ac04e809f01aa4074835902104d21e140988f2d203e03d428f812523461e223c2c7a11fae067c02080e31ef23bbc079803d063a49fc8ec8785050e1eb404981c3090a404c313902284d3057c8ee8eef050e04c47968269203d41ae163818b247117ae3d08fd7256a17aa3d0c2c7257917ae2f582c702da038c02f819f0f423bbc0988f2d203e03d492e91f9092241aa3d0c16d01e649fc3bf87810f261e840a48589032517ae163816d01c6017c03c815f23ba47c477782871fae04c40cf8f2d203e03d495a928e84d303d40b6851f0bd604943c48791239620fc13481430b654a3e02c82650f7e472c8d8920b024a124428f906ba0d6030292ec16d00f2016407a874b0ef21e64810913f06b6062c9479116a44700fc8018f7924ba488c754812d1dde4b0404e92bf254f00dc95352c182c64ad491492bfa2463f5a911c2c701c604b47779223013a0d047eb92bd849647ca911d223256b0aec81252239ef23cb40ba805900be060c060849100f2488c3bd839d0f860d6c133525da0063de401f900d256a3aa492e8fd7049604b477783392496058c4b2525d833e471492e52b5a01a400c01f812d1dde4ad495dd1f11fad4ae677792b7854e477a95ac2b9068300f41a091d8a0d7062c8104f3980a60fb201fc03f200a3ce4116906aa05f064c042876b0f413dfe02280749e7300fc81790051efe49b479c52a7851a476293fc03d063a0432201d22707e100fe201803f075e3ec23bac48524fd00fe01f8403044a3df415892a7019e1dd471452a7807e100c1128f7d05624a9c714924f1e694ace1dc8412a5630ac432186c50d714abe30886a6a07b01e402d802d0092012c02680671de63f6c81e875f01e6067418e87810f521d2408883d303854ab62fc8198a5570cc488b92a98f1a07ea953c03f080608947be82b10eeb1dd495381751e694a9e0968ef301e64a9c0fd904d0c86412a953c7b5227e048c79a477586623cd2201c03f03420ac43ba828b04ca1efc3d98403044a4a96894921786623c423bac3af0ee947063df833123811dd62018e911ede00fc11287751c1a485c9524775825a3b841128775254b) (q (ReplayFast.packedGroup 6 0x4b444f418f84ce040c0b28093013a2a0c80e8269031e3a62134c03f02ca024c13381a1013a030c0818a8304d20a1c13287bf23621fc40d082650f7e1ecc0818a83203a1e1480a4a83a042227a2d3cebf018e3eea133c165034200fc049809d04ce2a0c71185a71e8249b411690909c4706847778f2d24b52a0e71991a71bfd169e0d0920f0b4d099e1338a831dd247c4711815f1fd1388e10f8eea9507099c81187858342227c3c281a123e2477414382650f7e46c43f892071eb9227e0d0889e868347ac13542678682408c13391f124f10d060d08e051505099e811834104cd38161ae832d114f49dc1354341a4fa229c1a0927895073be40af8fba914f38cc70283d3866649aa133d0211bfd024e0b2803f01263df4133822b07a63ac401780670eba1e1c72843d384563df406e903d07a51eee8f88fda896b06748dc919703e9099e0498165007e38a413384b5058e38a40718f7d0f763ac445382f11506388a728d29d1e69388e1be897712c60d4c353897b0dca1c9a541c16302c23bcc0968fb0914f3cd41258fdb033a0cc494e878f232207d415f904c8f7738a43d2c2a723b9099e01f80931c52059413384b5843e0a92133c0931c52024c81b8165007e0cb47be82671fb6092c19c86a515050a968918fda84cf0af40ce81f50f6a44fc9038f34815703cc93f409382ca00fc0558267096a024c748822b005e019c3d2875c812708ac25a80dd0f4a1d748dc806700de3dd40168035054a024c7c584851f1e11047ca47a5a3424a923cfd1ad1fe912d611584b5056e1e7c3ae91a1235249b47af86431ec11e7e033802f24f112d63cf822b056e1e943ae81a10f760994143826b06b646843c391290656229c71184b52225388e16391db0739229e9278f188f4b08ac8dc91f124f91e7e16382b703061e943ae921504421e7a3d2c2c723721e7c8d6927c8f3f086c11791f31ff5099e0558267007e05943cf8f8504563a4401780670eba4684453479f9f0a08ac06e82b703420cb489487b12322472c3b2826500ce0a1c016808e8e971c4c2e2873e8e8b49b47a042678156059411582668b4f3a248e28ed684cf02ac0b28267007d12d6079803102be019c3ae875f23421e04943912884cf0adc0d084b51e820d7413587bf0ec246e40338f25005e099a25ac2b7249d099e8f88e888157059401f82670156383478884b5043e448c7ba44b581c60adc0d085a702d6029c25a82c70f621ee48e587f904d609941ad828707460bd439686c10d763e5a2d3c0e300be0b1c15b807b00b61d2c3cf8f6f066244a43da9191227e1e943bd81290326169c7c9818b0e891e7e071805f058e060c3a2474b81c60b1c15b81a10e963a4471181831ede059c77080430f3d388e0718ea28f3f0cc48948e230f623dd48e5824b1ef11d2e15b81a123ba0a1c8e08264896b0cc489440ab858e02ac05780e301ce03ac7098e510b4605b425a84991ca902ae05585eb9c0a49b42d1c22d1ca502ae0559025056e17ac7d59229227a3f5c0c585a3045a3d7a2d1d12301ea0adc03d8fa51ff24a743a585a30f0e1e7a7ebd025056e3eac914913d0436017c2f582c7056e068403d805b018212447eb51a38c2218d289ed12324f93eae03f81611dd23c640218faaa04b0b1c15b81a1204a086c09682f1050e09943df87c323621dc493a9113a53a3b5a812c183058e0adc90a87690f2a48a42008f25049604b41788ed7050e49ca3cac163025a49ba055c0ab0f293a8e02f8ea29faf1dec3e18f79a4220992751c2c70e891e563ca9279043e448c75147958bd61e547bc8fd70f423d727ebd02500be0b1c15b807b1fae062c889874b01ea168c0c9929f0f45444e10f87a11ff140963d08fe9843e3e927ebc2b700f6016c0608491253e47227bcc2b7034209a48f8828704ca1efc8d8929d1ebb087c79247958bd6017c16382b7034201ec02d926d0e8a1e548e4877b0f661f0c41e912904d60994195835b050e0e7c17a872d0d821aec7b0479583163d742528f608e8b030424884b48bd705b40ba8f18896b0adc0d0807b00b647243bd87b30f864a2a200c183058e0adc0d0817501ea1e641ad839d065649ac25a91168157060c16382b7025a10047448ed723e247747928287043e02aa200c2b70342016c0ba840124f24a7425ac21b0f120bc48e5828704c9100602f807b23ba030414384912339099e0b282b7034201ec02d803f04ce038c06e80e701d638347198e131bf217ac728835d02c21e543cc826b0e8a064c00191cb0ed2482c25a808484cf059401f82671f0a383420083ab1edd388e15b81a1051a09943df87b31ef244a23e0c22d1f2910063e08e911e220ccc0bd84010e9304b47704401856e068403d805b006e03c409187890f1e44fc3a491910ef20ecc0fe8491080218fc20a8f8c8f830adc0d091f123ba3dd4143821f04ca0cb493b426782ca0adc0d0803f1c463f5c2f5901d1fd238cc709835d0f821d143ca80030ed2099a7f4c2b72452400c8918fe8a03b0adc0d081611f760d7413587bf2362481c78c4fd7a0463f5c15b9229203a3fa4022900ca03b06848e2920f2039408e15b81a102c6227c810d021025a3be2810c2b703420d7413587bf2362481c80ec12d1dad40569259128a01b3eac7a05003a41e0eac78c4fd79c66483c7024faba4da3de610d80749e5b) (ReplayFast.packedGroup 6 0x3e2627685149f0b0e141b14f7d8c223de623086a09eeb13b41f185149edf075c1944f618e3614fa7afc3031e493d762cf87309eb3165c49243bd8dd618dc31a8053077a0fb27a7c1cb00553d2e27585129e6b0c0c194416982d23c164928ebf8b3222ea3e4c4610b0905a675f893909da22ec2ca859b1286246c0b4894907c60a4e2b2851082d305a475f893909da20c44ab86f5052614442a0879d9e0a1c8a149c8bb0b36246c2ca894302d23afc49c84ed1062255c37a850f07ba244c33d87230a9a24c42dd85370b4d05a645d859b12363afc49c84ed020601e403e807700f6224c448879d0f921fa443290ff02d238144698295052606dc79a8461129a383434e89490c0e3d061f1863a9e6b3afc49c883112ae1bd42bf859f075a1cd2796c4d10c093c9638d833c9e33167c2c0469b8d5a1a6a78ac6110d413c46230857e9e0b19ec4894f018056185431a4ee98e36156c29c4ed78c2a00aa711c2cb074524161e6862891671854309802a906713b42bf48319c66250c41889390b7e3b5c41987ef00f201ec78085810e820e041b18904906322cc4a78ed710661fbc41887cd00ee01ec7748e0580f201ec1bd837d1c4522ce71989431c0a17242e58ed710621f34459807700f6163448d84d10dae0b44176829311a50bb617282ec9e031b9c39d4efd832e030277cc5650bf93bce268859b12353bbe0c686009daf38cc4a18ed71c093bae758891a9dd3234c770c2d905253a462c18e910afd3b5e03c807d0b3e16fc2e28939126213a42ba4ecd92723afe2c788ba9d63166c45d4e059c0a1cea751c7cf05293a661e684869d231b9c39f818706d20f4a744c6e7030e1cfa72ac11d11d524161b489049ca312ec4894e4184ea1a8a719c595117538a630886369c4724144758e1385fe0d92706c07d00f637e244ac89510cd381638489530e2a0d3447f4dff8956135c0604df98c161a72541c2cb06ea478a453c05b1016471c8c891c9001607da44fc0db0181222600c81e0910b215c41a47f1809a02423e0c35d07191eee23684710776123a3d3c7bb02ea1e9a3ddc7bb1e1e05f47c447bb82f605dc0bf8f148f5b03a495647a782f205dc7a247a5876e10bc3d0c407246e01aa3bfc1810efd1e7e0c280e913551e6602c8523111245040954769806e01640638795110a1e1c3b4479582ce020a3c9c035019e090421d806a8f0b185c3504783806a108c2038781a46e01a22e6c5cd09e615fa3bfc57921f51dd636186410d711d36389873c8e930cbc091474581fa0c140aa45eb82f60ccc09145a789e616ec2bf45a381ee10060c0815487f310f4390868e87a705540ac80ff0afd0f46144819f236d0a9615b81a106ba0ccc453418f8a3216e20b2c02f02c20212087c61f24ad043631086f081270b1c17a40898e2a1cea01fc5c50bf900f61e283c30de100c601f816501260274044803d1c52033406880c51f62411c75892b71efa46fc7798031033a088408682c703062204820904b085e1914036919703ed0436110819d206e3cd4055c333240e1e340fa403d8112024c01f803d1f62031c3d28eb0807b04b40b28093011200f4758810f1efa026c04e803f1de6058c08682c703060a94079819d01561dfc3c991a1028e49940fa410f845a412a086c0891efa00f47588ef302c600dc049809d02ca00fc79a903701e60ccc90387890f1e1e048c8810d03ea0c5c0cd819d1fb6092c02282a303c100f6096803f02ca02241e88f7d1de6063c3d08fdb007a0c740ce91dd1e6a0a1c087929c87a3087c3dd418fa06e3bcc8f891dd1e6a3f6c1439207033a00f418e810f83821eb43c740898126026c04e8165007e022406680d1018a043c7b78f8f1d22063c95b8ee0831f08ac018818f058e060c44092151f1a1d74036842f1f29063e7c28f11066603c4894878d0245043e0498089018a0594087822b24f104461159128821f024c04480cd02ca00fc087822b256e49a2087c0930112059401f810f0456033493482c701a2068404e80c3030648543ae877f0f4e063c018806d022201940c180c3033217ec09d411181e61e7c18e91d90222070c14383d9011e0134857418f83060b1c78191ad11023bac780803300da3c1421186471dfa21cc0268774821f02240b2822b012602240688099013a0594087818f01e600c43a281a100b60d7413587bf0ec246c43d9874d00da481c8d483b307f218fc7a78269895210520c7cef907a63b5a087c1a11c0a4232044c0930136059401f80891c1a1e9474880c71ede1f043a4921722521ed489f8f1101e2048a044c09302ca00fc0c7808904d2043c2d1808904d249c4087c10f025a0f42087c12d021d099e275851081130b1c0d0809b013a09a40448dff24c237e407980c70f32384c1ad8183073a0e8c195872d04ce1ecc2d191288113022408783d187a2031c1168ecc87a308b47e6410fa4f2031c9344089858e068404c809d0186016c2d3821b05e20a1c13287bf0f861e0c8d88771222603cc2f580cb02c600dc200810f0e9a02247ac83d122ee3d2a2f5d29d1d11169e04e80c324f21e542008ed7254e448c79242698f4a17aa133c09f013a030c3df886f04ca0a1c17a86c11c81063e0498165031e09a413390030b4d099e134818f04ce059404987851c660eac70947858092030c801900c84d3099c0b28093013a)))) (q (q (ReplayFast.packedGroup 6 0x4af621c843b21954aee211842f085a42e28d4c1a12311412e15b91a8896b088425a49898e36412a3b6ce4f083e391a1fec2b1033a0a3c4c4808707fa1db43d981f6a573087493852a78e2a4a9a95bc809238e44fc8e4800902494ab62108e42a51f1cb428c85e2a503183c31b516f8dd61b9429d4f6d902a1ec274bc6090c51197615e922a8cb3197437286589d1f399c370c16f1cc51b6e36d8f6d02c63a5a36dc16702be3a3a292c6e10db61492868c6f50e61409619982bd1c09382e38892ac9bfb0e148b74dfb876e113a6f8c175204937be6f78dfd1bda05846fd4def9bde37c40b18e0a9bdf059c0af8deea05706fc31847a1802600143d0502989ca45aa80cc70f251d1e0e1da87829e8b02e405a80630bc63d142f04f5380c613ac29d491992321caa7a2c4f30a7525560fe878d0255247e48f902920321904815491f923e433c32190d0923f191432390e69233159c4929281250e457449280b5017215842f18567016e01847a983a51e8a255448c83ff123d24661c3891892ab0e1c4aa4f5380c601847a9833120314ad63ff88aea55b018c030865ca54f0184952c393253f0c2c1a1528f80c24a2e181833ea50f1c24393528191f6164447b527f80c6018493ec60f0cb549e60f3837d03c9242e48585911219248e4a085911245247e4978591123d49de00d8210a4eb1d8c4048429080a001c0345273a33204a2938c2b123111d1e3a381f6a4df1bac37781b4a4d30a141bd827ea4cf06747cac2bf03ed1f0e940881e82930eec23440f381e6058c0a4479b8e2a1cf23b7c57902b9051e8b9821081070d741458083028e000c0078f9481071e6c8d287c30ede098c0028082a4cb15cc0a5521b82fe0b0490d4f95855e3e52930c17501ea04aa92fc4f5235f0f2437847c58af6447a2e6c2b703f90b7e02883ee85b705ec09542d788b2173216ac05d0c8e099603e8695034209948c481f710e61ee416d87f90d71099616a82650f8a472c3fc920b05be1ae216ac2d705aa46bc35c525ba3de496a8dfc557237d35066a0858b0b1e281a6a0cd410b32287a92dc6f90de6496c6b9925d8b7e1cea92dc6f90b1e284a92bc3531771493e03080c0a4971c4439d52478dee1c8a91fc71b0de148a61ec92238c1618a290bc71b242b13cc2bf847d0a7d48460c18f8ca41f1a5c8c68730a40f1bd439151f988c21232489c6370c6a014c48951f58e3614d28f9c6ad0f97182c3e58696a3d71aac3068696a3c7006492351d98aca1b728e8c84910f93d262b387289e633d241968f30a38b1c4439e500f89761b2a7a2cf450662403a8e0c55d103546fe27585c50e2614e28dbd0ff0e651f8642587e0a367155c7a551af907a1dea8d3cec3051a3fba8cbc60b0c554506275913d8ab6144a017c02f00cd444e43487ec8f4b126c3d250fb8abe17142ff50af8e1a15843945091859206ac109508d858a068c1228212a09b2ad455183d71529412e27585110a7214ec25885dea08f06c40d986f0900b01ec157877a88ab126c1db840b100a1152820c5f70bc540f624f83b70c8e102a81bc6470811409607a8f04a04723fc2385021857a05fc8e4501d8bd216e280ac18706ea0552806c6fd0e65400e073818301813fee0738ff9830a03027fac2c305323fa60d2827c9fb73f6c716822b200d3f6e11f8225047a38927ebc67b0cea339a7e6c6690cde198c67048a5914a22427ddc4f50a660f143784fb18c1618ba23bc47708ea39ca7d5c6cd0eb222623c0c7810809005640c80149f4b018c29e4f9781d2036c73c4f579eaa3d5c3218f2a87a31a541e84f958516020c8fa92009f270b1c1ce4f8f8d2a1aea7c6c2cb01813e2e35191469eb303c407a8e649e0b01648d74ef380a600aa775c6191d9f1c643784ecd894619042034ebf817e02cc758c2131cab006c03a4e518a5638ce258841888fb12b423e4e0582de46cc0944957830e0dd4165839c85f30dd48aa42f385f202c4179495389ba18024a7c5690e552536304862a92931abc39949438c9624e64288844926318248e849258e1e1c9a47fc4f30b0122ee07b815487eb1ab43994169917605a44a985990b2a250c492856307e923ae276851088fb0f0420a43f587ea11f437385111e09234e373872887eb05a44a983f511a60df447583450e521c3c47f47cb8c521e76424886687eb1e747758f05079a040c1f189491caa01dc03d81bf052a1f2c3ef8849063e1b7c31743eb87d600741fa491b809a120c489c3bb07d91c9639288318dca18da3cec79d1e0920be1ec862890371c34394479d8a261b9c23ec1690e52254a0b4c1691d7e249423e85410a2613ac489854d12611b76276851288fb3ac44a4847d112620c44ab86f50f3915d623085a688fb3ac44a4886508fa38344a6447d9d9a11f471989430fd222ec2cd85991de6246c492914f08c20f942458e05011e037436b447d9d6225244a78675105e211c0b4807708fa250c2c889251f1614541e685930c52246c3038913097e1a84241847f1d9d11f64a781690aea246c7ac882f103601f403b8f8b0a2a0f34728847c8aeb3ac44a4894f0cea20bc42381691062255c03c807d1d7e24947c585150a260f342ab86291262181c36e85751ef224e27c5c83112ae01e403e84e309da13ac49c89310aeb16b42ba4eb182d23ac448d88bb0b1e166449c8f751249) (q (ReplayFast.packedGroup 6 0x4f4c67f81bf06a6341c9fc846b005200741e383c903d215742c08cf906d20db4378870f181a3c8e1c38f231fda148c7f349ed8b2e16644ca940113da16642cb89f913e64f4c22489ef0c160d4c4fb93f908d60f1c1e4855d0b0227ac1b684e50dfe1bc4387870b135e4ceca0354098096025aa03c9f927fa27c28d7c3c7235d50160a08580a807151c2a88d78a8034e549ffd3f908d54ff630686b10d2d4fee07582f0a53f1c6494f53f9894e1b429fbc3ed0c754fd64f68cfd13d2164c4ff4cfd8b2a166c67e49ed8b2e16442cc89eca7a328242cd8d0696bb2d749e88baa96bb0d4c5ae53f38fc20c7a996d32d27e30d4c9e653ef868a31229f6c663248d4f3e1a993cea7d74f1c4d353e986a6258a9f3cdc306a62f429f2c3c90c414f8e25985fca7c30d1460953df86a22ab29eec35714bd4f6e25386d6a7b313ec0a98580a7af129c2354cc18a8e154c66053d586163baa9c4d38917d14f4e1e084ad08d54f461a28c24a79f0d4456e53cd868a27029e5c345187d4f26538834b16d9283e2a38a0ea78f0d444bd53c588fe129c28884ef09da11c29e1c7130de14f0625384dea77f02cc23853bd8d0e19bc56f538f894e17f244ad1eb112a4e3a9ddc6750cf62e129dcc471094e123a9dbc11502014d261a99348a487144428983bb248535be2d48d6ea76b19d433b8ceea7670eec9d753b190ce212491153af8ace14429d6c5a30bfd0ff606483fca6c30d3460252bda6c24af29d5c18707454ea61a88af094c30d5c5304c4f869a313a9d3c4f500554e9638083870e652d761a68b5ca7470d345b053a1879211c29cdc39327354e7e17686d6a73b1c5c29a455d8aba1c3429a539b8e2a1d0a9ccc21f0c954e5e388865ea72b0f241dd8634a7271c6419d4cdb8aa2154c66d53918aa2154c66a538f8cd2491a9c6c6810e454e2e357866922f54e261c38b68a70f03a426f4b63869a2d8a9c2c6750d99497e92f8470a707074c31e538190ca4dfe43d86caa6fb1bf43578730a6f34de46b1537b87220cf29bcc6af1ab54dde35686b119cd4dd615e924c9b771ab43588dbaa6e71ab43588d5c994f152c2aa8ca6a19b28fc4f290cd14294dc6015831326df13dc378536d8e121cea9aec60b26ba48a29b5c3531a9d35ee2d68d7aa6d3014c1f8479781ae1e5a9b3c35106a62bb24b1c35712c54d9626887baa6c70e14399536186a64d7e1a28900a6bb1e7434e535b8d5635829acc29b0dad4d5e1ff8648a6ab219c34e5353870a321a9a8d2070e461be45de4ce599ca33b29a7c4130cbd4d36356917aa69715146775349868a31429a3c69b0d5a4d1643488ad0e652d961a68b64a6870f9c9a0c1dd0c754cfe1a98dd8a67b0d4c6ee533b85fa21b4433533986ae29ba99bc6af20194cd62b485fc9c0b016470253338c8a4402998c895248d4cbe4f2867513c54cb64d3932b869a2642994c1ab05920a12993c0b1015e0a140128154a64b03dc09053238a9e15442a18cc4a6430d345b44b6b96d60d345f550c7897e431a98fc1810331433635890cca5870d4c52252bd91de2dbe1a688d696b30d345b742d596b20d345c342b3855e0b52041c2b30105250e3308942a05f031c81752bb8dfa4b0a93ac0d124e94936115924ca043016c810501d892e40724c4c55b13111e660be87988f830ae43e0477589461dd2055c2bd015545161149144a4a30ac4928522589664892956c42f2559499695d92bca08305e49325037894640da7ebc6631fad400e16390028f2b06148204037806e1e523a4c17b0e91098e15c8262912f127c44b488f8936223a445c2bb111525f60c4897ca63b19844a6531b870e458a98cc0df01211eb60c287ac8edf06243b752d985964b6206cc04101b1441e1649106a62f11b423584ed0776145298ac6470e8d3a8e70681bf1d45384e03c807b1c254a5e2589296a62706fc14a4ea39d4621aa403c807000200343c0531183460852987c6ed0cb54c3619888f4a6174664034517f8dde0cfa3d0c24522fd1d1e3d087468b9b06842e653098b9e23fa983c04f02414c161a989a8a6071c0c37c86ff1bc54c0607580e70c054be633b92f8a5ff19dc33586811b9d489621492cc99d733949128cea99cb1abc3568ce4a5fb1c6430786548cdb19b43348683153919b6550866d19d14bee97c8ce30d062a6a97cc6850d022b8a97bc3db07b22a4a97ac6610cee19d46744fcd99c63f3466e52f38c624744366476f81fe1dba978c78d02514bbe215864503f21ed43dc913f101a04a40538408a5db06940f252eb89da1602974c18911754b9e378922725cb186c01551018dea440439852e3877243ba8a9c1ab22a5261e066806681130e8c044839c92fb12bc2bd85e092c3187422f86a0837325840dc897d037a261a0dcc1b90376267a4b0c96112e606fc4b152e1834608624a1c609129a1abc4a152df809a023a96ec01d08253e563238f94a05f00dc81752b9833a4ae296dc5f50ada1772250c4a11e094b661b3914aa5af0cac4ab52d591c60ffc47452d389fa1bc2968c17d259f148c09252cda59a10d421d90c4a59b42a422090aca5971c6c1a1502f82ce40ba964c635258f1bac28a52ad884e4ab23a9c5b3107e1e42263c753098d4b1612f90f0a5871abc32452c1819e089c15888411e0a1d740018066a57f10ac21b8e3ea57b4af485584432159) (ReplayFast.packedGroup 6 0x4b0c1b68567278a1b4268ecd1d0b3628a2961c25127ce4ebc2ca92c2a7f30b9c12653b384160e3c19c53af8b2a268a128d3af06da4ecc1284d6f8b4a35ba9d9d3f908e20f1c9d953af86da094427693b327fe0db412893af28b711fc36854598e1e3d229d7c4ed275d50f616286d284a30db41288d1f28795156374873aa8a718346e746df8dbe0c7aa28c7190c361bc2a1ed43d04a25122a27c04901ba023aa26c5ad0b4a35faa24d4471b36163c51654478b1216545104a6386ae298aa1ec36d06a6094468f9424a8770d345ff5425a84a26742c78bbea84b16242ca899aa847310c2c48c38a80344143914d1f86f6347a866c43d086e10ac8544f4f8b5a35e268fd4250c025124a1147df8fbe212418f94470c5d219e43388550c910b7e27682de84a30944a00836d1e9e09441bd8d1e9e03165445f4d1f89da0f8c28a845d27b2347c2ca88bf1e01347e1f184ed0a2a347c22e93d9128a3c027a7c25106da50ec1a98f4e9e03046c7804f4f89da0f8c288854119fa1454224837b1a3e3d3c2ca8993134245c4449886527fa51327a7cbcf219a224c43293fd1e9e2f52a1dc36d09da16041a9944ea63718540e58636a19b2f3c8b88b7c9a3f134430091df091d33f6307863484a30db4276858127b20dec1288d1f28a233f445f943d1df228b498d851107ca490c1888345138250343d78f4f149650ec866531b889213b477c8a2d13ca11744c681bf0c164f64a29869710ce21a442488ad0c56199451f924b2636292aa29cf4f14961ac451f8351068a25eca2989c0a63722fc2ad8a150b524c6c4e0830b0e321bc430d802b07ca046c28a543d8046510267ec36d06f6094427685811a3e51442ca8cfd1df22d240df8595128a336422e860b09da16049ec844928b2219c34b94551e9e1444a1e83e524860c441a292e70e323122a2cc9450c1621241a2862b1f62312433283cd061636f428a87190de2186ca2bc11b005551562ca8f4f1b961ac46de8351068a2b7462494538ab608243d78658a8a328dc2cd85951a463be46da544b868a2c5a68fcd1f1df2511268fc9a719fb008c68f425186f60d4c1284b038e2e1bc2128c36d09da16040a893d9289e1174581899f132619eca2589a928a233f42aa8250a8a313b42c08993133e512c4d4867b08ba05449ec854104a1512e9cd932a84a3267c30588b50892481c998834d112626844c8884706161c6431586290de206dc0dc83cd0c36082428a802b0cb2010c0248251091e0b9c4404b0386da13b42c0944f0b2a512c5818cfd86da13b49e2851107ca17f42768511079a182c2c093d90892239c5be92430cf60c4491188451096218c44c86971e9e2f5467e920725ce153438b8bb0960711642b284ed0b0205445818b7d0cf651445ea939b16c551462a0860b240e224c423862b0c5206dc0dd83cd14ce1454098825704a60bbc917544f80462e4216fc5110dba0eec16f544d869a26a49cd8990a8972f3477cc4d11df1008ea24846b0052008c00e8565248551262538ef8a88f0f340818514a88b2f4ca21c595134d510668f89f70b2628b268fc59b0b2a347aa1fd3fd147d50f66e593fd1b79346e68d85930b2a27ba68dcd1b0b362892a1dc71925cd3486a1d8d210b3628baa1dc5930b2a27e25c8d43b1722166c4ce543b8b2616544ca54399726166c4cf542d89da014c9b2c04f0a290db61bd942d06da4d944fe54378b1e2e7a8c6c6b127fa46348064d3d86161c3c37849fd93fa16242c789fe93fb34f42ca89fca86b163468354339a8616246a7543186160dda998d3fd0cc64cc2a17c4e51ae9285e2cc8a16943b162450e542d8b320db41bd9365142f162c2c88a16a84b129ca12542388e2508c3dd542b8d621bf4398529f84124a7aa14c35115a1509e2c58591177d29961ab8a6494e70d5c5395365a7f24d94a12c4d108d94d969fc846d0c024fe423893652847007493d542190be202a1b6cf4f06d90e5e0a883970b02507e373873ea83b16444db541186a6270299ac85111213d3e3a0873b0dce0da42c0436d86da4cd44cb8f4f068a1c9c38789b09e9f4cd41b6899706a628221b6c36d1fda3d3a9b5c60d0d624d5a7a7d33506da50449ec936b08ba50541a88345124a23dc53c8f4f1dad506e2ca8d4e9daf18f431b83e71dad50461b68fed266a0dec224941126d650542ca8d4b1a8e2cd40df860b195650743158665283550762ca884510c64ff4a0dd15d1a914dae99a94150b2a4daaa0ac595174150462ca8d50a66b0db47f693350b3250542c89410a82b4cd42cc859106a628b299ac36d0b32116445a940f09a21804a0d9335134e0654a0a932aa837039c36c54198616505e38c833ea82b03041c78339282748bc36b4f4f83b23d3a8fac4f323e950461a28925136d503e2c8899ca81b1c6c29c540b89a21802a03c4d10bf94cee37783769fdb13443684fe785de0b9c0604f238cf648a267ecbd50d622f3a1b6c36d273633f479189b1068a265a791c36d19fa3c8c9cd859b068a303267fc59b19fd3c8e67e8b8b8b362e2a67ec36d0b3215749cd8597068a26ba4f6c59713dd15762cb899486db50041bd89ed19fa260c4cb8a01037e27a42c989ff14164f4c1a98a0927f211ac014801d078e0f240f4855d0b0227ec1b4836d0de21c3c79189b099fb50041bd89ed19fa166c6848b8b164e))) (q (ReplayFast.packedGroup 6 0x5582759c34b162d3a9675290311d720a347f04ea59d4a0a241478eb29d4b3a941458fdc961b0e1c1c28b0caad3545491f55678956178aab2c0ad016e0bc2ab1c6e70cad558632c94f70f5d557e1618280a47f13cc91f5475a9ee51d2aaac0bf2aa9557616186a2aab70b0c13e5493815e524a904c0bb24115566a919557858e0bc2809c0eb2025555605982f0a92f069414141a78dda069ca4b4889804a2222aa9c3bb00554fde00d802927ed554609280091081553e1e38468aa7f159428b55358dd618ea991d3230aaa54d2a48d53f2a3e5242a6bc0af29ad5536574835117c553c698194f09e8b3d147d2554ba96a3c94aa4c2cd0425353e6a78584aa8f20a4814554589621052a90d52116a9550e2918df0aa8332541c18c64aa7f0c0c91f553d88ba121a544c357069a2a22a9dc4211c9954e613486d4a85f52142c244e789ce50bc6a15537a7b611b293fc6e924fe0c4aa9acbfd1806154460555338e325454378553186a22a82a97c35314b954b64318698aa572eeca94c3511591549e2c88a6186a62982a92c38518f1548e05880af074554866f4825f1929149e293852d2271547e38d936eaa3b0d4c526551b8aca1812a8cc307061200aaa8ac30d2a29545e03080b729f55456187802aaa2712ac26d4e099c12148c7274f3d9e7a148c833551189561b52132c2bf04c91cde39887370dfa0e1464552c180b64b02531c35314c54f3e2d48d7486c70e1439a91fb06c5299e9e78a6694e729cc1a9835115e9542638d84f7061e1bc2a3cc4e90b5a45aa66dd50919b651e2a87d40d0a7a13d420a550d8dde0ceaa85cf610ad551dea3b8c24aa1333dc6b6854f1b954e9664090f1187d3f6e9d28fdb0e6551bea378722a0bb12ec2224fbf870a0d7a7d9cfb307520ebc7df4fb3a0ba0eac7d944b5856212d2403c05d100d541e55e8351175554161c38fdb870a2fe270fcfdb048608fc1168e1eaa0703e407d86f08e031bd4380550183060e8a539ca7317d953fe3368a9f19ce19c46794a6797a60d5c53354fd870a4cdaa7dc0b507460ce29e4c6f71b112a1e52d8a872791296e1a98a5a95f30d4c57c4d35977215345c247bb87b233ca22bc48b0f76115c89a4cc1998232c42a68d34a9f353e42a98547197153e6696854d195153de38b865698c71bd437d8c62a9eb080493754ef84b253baa79c6e70a21234e4698512a9e31bf46c354ef88921a729b3d36717cd06f60df81bd14ad53b61dc8416a99353245f554eb8c161a5aa74c6651bc1539e33d867d0cea2a7aa72c34d06a62da2a71c3930f3553861a98ba8987b0d3461e4fab8d5a3eac90354d3869a308a1edc3db29a5537e2e2924aa9bb12cc33b86cea6af1aac9ab54db96a606fc5f5537f908e4dfaa6cd35f11dd5286a5082968e031bfc3808c32a9af02cc2f25435a9ae162ca1a54d79a86165c68b54d5a32a4c72a69c3d9194953461ca873c89cf139c2748d38a99f134c26580c0a2cb06948b254cd8a9634c25b2c35316c9532e22e802aa7e706fc9f98fb0a99319dc5c354c78e2e1bc4972c61925c936062a38d80a98b514401554c3976215345be54c187ba1452a5fc05307de00a40f24b318a96154459854bd839207540154a7d869a29f2a5dc34d14f12d661a98b58a9730d4c5d654b797da0d1463254b58e360cfaa59c4f51dd552c61a98bcc97470d4c5d154a3a94643aa9f7d3ef17a54e8e1a993a2a95f492c369906b0da14f869f08b98a95b4f2c5e453b1a76252928c3c0d70d8e0ad48c354ab8e4644148cb51b7a36e21e2a54c779107216caa43c60b09ca1d5442287db1f62141c18f4dbb9b76521c6e4486d85fa1c1c43652b5a56a0ec26b9c5a50b5235caa53c5670a254d169a294a58c161a62a51d19729431f3c427549f8ba611642c1549d805213f2a4dc6651299526601e841a8bc314e429d84b10bc1525e31a805303c1525605985e28ffb1d643fe5493817a136aa48c4f52211311e1a68c46a91f0d5c53b53c389ea4f0aa46c4f50de13a662248e98997f1bf465f548b85b21b32a44c85110f1521e3558dbea90b12bc23546398c1e18e2a41c01b00520fb2767c60f1d9d520664b8593195551f6a3e866f0ce22a52a3fc1d90c79296e1a6835714b551f66578687156d51ee30a81cb0c7514d68a38534a8f335442aa8cb6a8ef31242a78c0aa8e316442c58d9aa647306c2a98c029aff0d4c543c345150d353e25785e29a5f017c09e4ca79a5e4c8c65394709a5f34bca3b8d7e9a5f34bc6a7854d195551de2a38553197551d62098658a8e713542454d7f99b215146bf54719a72152465a546f8dea1bec37b8c58a8db152c5bc546b8c1a1aac34c4bbda8d62f2c2d08bbca8d716a42d28baea8d351a4340868314b951a653786871709519e3408b80a8cb2f943408b8286270c44189802aa8c712fc8794a8786a22a1a9dcd3b9091951861dd846aa8bf1c64a2ec20927ff183c32b47e78e321f9a9f3c4e30a214ebe35786690d954b0e1a993ee9df316b439843c9879218d26e9d02b23a243ca68fc71125cd33b6015831125cd337e1ff92ba88df16542c989f286db0eec237425184a219d43408cde84a3374c33d8cec80470db40118d1f04a12c261bd8b08943b165450e402386da094427685811df2008a128d2c3275e09445c88d1d0b2a0d1449289bc97a3268c2ca8bd0a75f) (q (ReplayFast.packedGroup 6 0xcb498ac2bd03f5401e22e83ca9fab1b9ca864f6b89464c5274ac4a908313a36746823f047208b47ea4e8d9d1a087c11890069d1b3f8c1128fd882cf17f407485fe82bf059c0b1815f1d29059e74681671ed53b7e73a8ee702c23b7a341d60d0d065844570866915bd5846331867515cd1a0e338867d0d063732b06d60d15422b8c33b8af0ac1b5834679960f8cfe3762b06c6850cd957e601995f8ac1709040375609806601a243bc22710ed581e07a8124ac071844b01560584f21a8ab01d55d24715806823827cabff061c1ba83d2abfb12bc0a443bf877e0fbaafdd04722a93c3e0b88f0eabf308cc03355f7815e02f426e5461894e5182afac4490afd57ce0aa95eb803257aaaf8c30106c157be0c48154abdb18ccaee55eb804e0fba152ce711cc6399473582a51cd957a64da858d135d56f619895bcabcf06ac1648210abcb038c16282f6a71f12b41e0841a96b7190c93387b910c21a2a596c8a7080e2cae006801323112c9e1dd9484961f129435f4afb8b7e1602528c5bd271e15fa468c34d06a62d6a1a4ca51164e2cbc4688afb164219ec3378b2b165a183c1a4958f161d29465938b2f11a22bec1aa8a50abc7124c26255dd80a607a2594c20d03c12c9e3958b290ace2c9a594c72b0b2215a459448d1abba2344597883116561c9c3858b2d0cca2c82418c1d710612346468834d161d578610380c0abbb23445878a512bba0d3c59755dda2ba29445968673164123464688925165d234646895dcabbf075c94055dd94a219c4596871914a21c9c59786871641576e30c95d98822196aab8c3032ae2552a468c30311a2575c595867b1641575e0eb931b223a18dc19483bf00a2044c01555d5895e11a2ae9c6ef0dd214e28e8c6cb23a218a2ae8c6af263a573e8e89384910b221432455cd8c2e195aae5c48f09be116c24655c990ae22b2418c8310e4d571e2008580ab8b4cdc8e9931ca7034e0434b4535a26a14d2ae1c0532aa556fe62b834517c556360c080e9236948ee06b923aa43b015c90e551383c20de48aa4111866204424d5c0e500be062c4d554fb8782451c7c586170835536616480c0880b126c1db8404a6bf0a0413e81b30d414a460be9290a25b03942fa95129e0318443514e419c8244b47804e4186a63902896d28712553cc62b3912a9c8322e42ca88b49a7b033c035492b9256251403083531a7a0d3419f88d69a7b02dc030834d11ae0c2ca7d4b6f8c2e3902495c945117224ac4718933123201841a288f9067e1bbc5b7492b928a24ac03094d92b1a0c2c19f492b9a7a22e448c85670b5224aa69ec0b5015a017c697c19902792dbe05b806106a624bca7d8d3d1e61251689689450a8234ba4a2cb6f128a2464780cf01117125165b788b92b7e4d7c384870f0e1a25141a288e2a6bf23bc499871b26bd56fe5b788b90a3256fc4778f310e2a4d7aadfc8b90b521c2438788f3068a240a5b7c3532b8622e45b7871b0e2a56fc47155c380c20d4c1a688d70e321c5419c88e911e60e04452866f11b9570617f83609257164449553338c8e4ccaadfc5a911e556f6197900aab67108c85a52518fd20d82798c95d0b5224ca4a2c8f90b52240a4a0c71300c613cc2e7853e925f0184490c6ed0dca0cfa486c0b7016a0184181837906720cfc38a83a291f70f34ad948e7826a04742b548b99172017c8968134917323ec4a2835311ce047445c8599124123ee48c859f121a250447d892f0ac23e924a0c94100c6018402f8e011e5610bc79748fb9282246405b80b500c60184291892511f60cbc8059287074925064a0892511f525061989251124a23ec0309287016e02d4031832d074a19647988f470c822502928c92511f64a1c05b80b500c60cb41d28f3e92871bf44a147c182ee1f0250bc33124a127f650b89fc806f031c01b55bb8e1e43f21fec05d07f9462e160918aa5df1484977502580b640928d5c05923554ade02c92b6ab730a74a4b8f1503d1466e323919b1f2949d621a803500d121de3da876300ce00140fb4781a4ea10a489f88770022000c3c04df180f237c2adbc0450ff556d632c86570c32104aad9c8470c6156c602883ecab5f1c2487e55ad80e60302ad5c1b70c6156a62b28512ab4f16fc3a055a585a21b4aad1c2d90761568622c857ea72316fc3004cb1998216ec9c88cb10aaa352a452c8a5240d567e35191070cbd54ee9328e452a763972acec47d04d2121aacdd3ab0679566629d95450a71438687090c9085e396aa8fd5152a3d565ea0686ef1e49565637386e90201564e1f18634ab230f9ca3f558f8e32082432b558daa2e4af2ac5c61307c218d2ac4c25f2535020e0648082a5874b0c5b155878c7a18dc30983ecab0b0fa4a3f55838672091431b95818dda1b9419e557f8c2a072cabec201036953c637a94f0aaf718444898f14aaf3062c1d15481aa0204d2a3bd4810b22165c64e544d8e32196a991d32328ed4f3e30a81cd0c6d366ea2693cf1b354fde30a93f6aaef0c2ca5a548d8e3652329e4d3032791297e1ab83530b26297aa97c3572a5d4f7e9ef8b98aaeb50a45e4557383c255c60d194b4aadf0c0c775556d84be3e12ab5d55d0dad0a4612f8290aac316ec47f55378b3e1cd2236c46d2aaa54da9edd55527b54dbe1ff8d90a0630f842778514a0271b4480986d29fc31c5c9b74fdda20e) (ReplayFast.packedGroup 6 0x147421584088faf034c0b9911e85671b1425382b703160acc74787f9101a128c2fc81330fae10ac73d4821843a0a2443942b3855e0684322822903ee1ee43fc880d031601ec362877509460acc4108e791cee034c2558e670bf21f5c21091c308fe39ca3dec2d11356447c0698e670da61ef24d5c6c50c8608a41589695135639b482587b90ff21ae434986951cee4ac62bd9146935712c40c5805f1f1a038474747938136190c114904b0f721fe48a286930d2a39dc3c991468fab1294947911e85c31b1432182290562016c0cd800b002600140d08e6d059609fc142828706ea0b8473287d5238e1d84766806b1cea37b44d58e7d094a05e441049ab80c60b2c258818b13563e3473c80e10932461c0b68e66a28b4ac424884a30932129424f8e751cf239f473b8063228a068473682cb0f3e5a3a8a2c3c11cfa1b143218229056207b40fb87b910c21a3c8a28ded21de4444b19853129ee39ec289861719624e828a2d1a10eba582a88fc6c50c8608a4158882100f601e40058e6d1cca45140fb837505960a1c3dc82810ff21a4c35c48218562462495c81a11cd24b64736479382d6029c41084b30f263e5c733816d02e6447a3c9c3c1095a018c362864304520ac47c68e6d0342412c8a287b50f724684144913f0ff21d7473486b90d264f4c23f8e730f2637b487791430a3213cc73195b7066203bc0934821814e39e43ba8e752d26208288fce7d0af63992410c3c1095a1b1488f847108e61a4c26292b1107a2082b49d6932d2b39940ba8e62ad2715ecb48ce7d251f05f4731523b80fa124c918522b942e398a3dec0d70f7a39e23ecd22b1cc51f5e3239037251e1af23e8ce7f0eeb08fc32084270d8e035c24a8775080e471c3e847758d8e035c21384950eea1f4640f96908eeb0ed47398013000e1b1c15a80d70fa20b841438641084e12543b087b310ba01ac0fb868b1bda39ac31180470fae39a41448e6d22a61a4c3ba8813103a5a423ebc24724811f463208427056a1b1c06b84950faa1f443ec91c71026208c76684090eea1af491d84c907660edc2d4869308e639dca428e7c8f0739bc15a86c7092a086c06b84291cfe5a4cb4a87d705c20a1c1d483af1ce2399c0c18782ad2b202c3b28ecd000e01aa3c1cf6b1cd60b340d1864110be20f434586bd0c461cb43c183a31ce60de4aee569380ca095ab48d23b0b261322b47c3af1ccd5a362178e7ead17448cb44c21f1cd15a1e35e901d107221c2af1c6c30d8a39e473782c71101550632383b50946102aa88c0c12a221cea99ec2ef0db2039412b4d119a22391421490b29a2310742118e56991b163c6884bdda67a2f72545cabf070a2a2a62ccc8d07063162629cc53070632225f9c387070a2fca5fac387070a2fd258fc52f0a521bc2586cb0d16320e0c58f52e18a6214cc8b94217a5c2085a790d5052a813a1e1a68c529d073a0c14682891d0d3a0e741828b1e414b8697082569e075454792447588ea3c0c23c8e7888eb11ec23a8e768f8703443e195e2ad0b14840945683803a1052b40c5c90e7559fe3c491cb04c559f61a98a68acf70124090567980a20482af1c4752bc559de1a98a6aaceb011c03a4fd9894a22827c7c3bb07e1389615d8f8e9c2b38947ec82431c29389611b82391c4959ce0ca8602ace306542ff41a7834e078a5f8c385070e2fc2b37c5910b2a25b2b36c0fd02a959ae613838318f559a6aae86d2997f1bfc65f56678852107472355658866430a2b0c5690ac2176a8afc91307d5076e0ed9564923344ac8af936d0da2167c2fa8918accb16642cd8d00aa5b13ac58152cd8b2e2d7276fc6e90dda195270cc29104be54b43e34df7841209526fac42f25991b6e36d8ede9be737d470c8df3051237da70cc28b051a3862987c6e9261d389e73486271ce5385e27585570a75064e0b081929beb37d470b828f1c4d598e38886170ca9532e2768515023658b408a94caacc30824175824ea58f0f8c9638f4098e719ec37c965c938b31cc4e48591138931ce2ca859918e5597e01384f92bdf1614af7857eacbb5004911565b8cf63c8ab2cca090b2228b2638c5950b2228024e3c9c70b1e162c4e249c7938e16646384c7facb231fc2ca89c6acb3163c2c489c8acaf288c2ca8d9cacab123c24583cd089247cab29c3dd08ba12329a0c4590b7a15fa6cbc3e92681073630a81cd1e81287650e8a290b1e365a3a8c5cf0ea1594632f87af0d41593e22d86a097732ee425f8b78ac9b441498e564b868a302aa94c3532a5159262bd912eac8f120406f84a709b946568ca8628ac8b1d740335643a46e01b23f8c4850fe1590610c824cac7f06542e385fe8baf175c39d563d89ae58e2b1dc2e7040a095254bc553152d58e60cb860486cb0bfc12f8364ac6f0fd48e99196a2bf1b448af86d2ac6b062c2ee54a384be528ab19c52b0f5d0f1e1e3857708e158c61c9929eac5f13b4289962d8b0a58ae974857ea52b006c94a562983b64a02b13c1d30c6d58961f18510aa3f547c01545d98e26176439f56238e22195a9abc66b26ad588602b80cf055e1de29dbc4ed0616054c9db561f89d6587638d853aa2bf4db4835915e9dd313ac7744f239e46154ca00561ba366155cb0cc0510a21585e1c5830106bd585630b86a2ac2703dc07d8580ac23198435786fd09c158362688486aa1b))))) (q (q (q (ReplayFast.packedGroup 6 0x147c346868f095239e436196868d1f129417080d71ce21cbc1608e7f01c2017c91794d91cde1b1435e88711072407473c91771efe389c31e8a528d1b04cc17080d701765a9410982110ca61d0cacb8aca85c3207c10d8e6b1cfe017c74086430d2204cc0238e7b1cc60cc417096bf087a10ac3da8e791cea44fc88c92e309520ee438b94750a321bac376812701de4b9a170ce7f0d2204cc73d87211cd6398c198881f008e3a04321821b05c239a40ce92670f722184977868f0d1a39d436086c30c460ee473c83f121de46cc3e942e1826639ec73f8e6b1d02190c15f881f0436092c73786c505c11a4673f8e6b1d02190c15f881f043639cc42e81331cf610dc348824b1cde0b86390868f10b64684409950d03ee255473882e10d26451242ece731cfe39ac321881f04361b14737824b1cd2389c93387b910c24e8421b87210d19207e7358e81103e39bc73f8643057e04cc73d8e63045a1c8419881fb0f72218442e91772d8a39e242ec6431ce610dc34691231c4d207e73f8643057e08a436281331cf6398c390833103f61ee443083f90d1e39e421b91771ce51a467348e2716b5147600e807481af03843488075059a060c070805f043609247378e7f01ae030473a805f1d025a5c32086c51cf21e7c09984a71cfa39ec73b87210856147420294210d1d1a4602280471ce61a4410d82491cde39fc06b8e75076a3a0436291c68d2339fc166801b0426011c73980451cd2035c71382390c7239d42108a9a81af017c0708183059a03042548e791d021b0c2588e7d0922579473786d5047e035c9d08721087a17a4264881f10ba1a441fc86230c7e5a8c71383b9008e0fc420b91b319ad579602f80e103060b3406084a904921b44af252a9a55204a2b62c6c307f15b0e23e8e76ac1310ec95cc415077239ca938c6431d0125560698e67044a035c73c809d0186017c82581fb1cda0cb4738921109523a041598e74801f05ec02c8333001647248eb87b3001e07f2005c0090016255266dc07b03424ae49388e690436089c7bf8dec99630ab416282c71cd639c40d083330f7b07f43c692608f2f1b1c3cb454f9d02128c252849f1cea39f473b852b1cf6585429591471e9616ec2e7912519b61acc6588cef1b86153c6b24265893e09923c9ce6302fa39f4053863f0a32068473d96091ce20b1c7378e810e2e14ec73f87bd0f26110c6f65609855a05ec19992f103f94b860718ded0066039c73380eb1cf2030c058816f2d8639acb048493092a4b8473b8e75042608649c7821b065614649398066ac13030c0718ded01ce399cb618e6b02de00cc03d80b30162582473a96c50426086410d832b00ce22843ae82b90f0e39c40948335066e1464a4c560981ce399c0718ded02de01ec02b80eb1cf2030c21496090eba2104b63c2bb1d015b1601480b308294b862498495092e39dc73a8e7d25c24e3ab61c16f056e4932993c4991cf11dbe03196c306ea1dbc258818b1f1a0dd480a932712ae006401386172a655b0eaa2802720295b0628c96c12d7e190c73f56c18f6a44fc1988128ad7f0afc19881fa8027004400981250f1a07dab5ec809101644fc8c88125001e07dab44c21b01ca3dfcb445551903e20748d89550ad77191473f56b980be038c06056b7848639fab5ace7f246f10bc1218407246e01bab59c07b05724722b58cf9709323a02b57c3ab1ccd5ab6b4f8e74ad570f048774ef3a44e3bcab53d6a71cf95aa639685b8ad4f148c73156a5834639a40d78e5494a739b47348e6f05560a24b5341af803600a40d781ad2d4a06ac0db80b301c203940718e6f0556294ab53c23514a9294e0d58e6d051239ec73c8e670be200a420992e10c0639fc11a8a52ad4b2c7c20980b300e95a8e0d1824704255a8615a8e80ad3f128c740569d81a201aab4bd3a10d135a5c73983b50d1201147348e810d8608e48e35697808e53dc24a8e810c825a74b4b8408ad3b1dd473786c30c821a240088809101644fc42f83f9045a08e47358e691cc61e84290969b8656049a344d4f71d02190476686c31016217c1fc8721043608b411c86891cd639a43119699834649e2b4bc5211cc55a5606b86c909915a4e3ba8e80a9ef10a42128ded274304cc73d5277a4ee01d28e3c6411ce6389c2108ecd28421a2a8d4c24300d921be213886e878f12bc1e3486f8f5e39d21c4c3891bda0ebc737886f1cca01e489b919b8662398a437c0e3058e0fdc736805f03da061c0608957065644dc3eac07d02d239dc256865887ef01ec8d4438980b60fdc1c4807b00f20cac73689571cc90fde42091890eba00144c3438983f644dc8d080012c890acea3082bf0c8e128c0f683f71cfe19640b482b3085639ec0998e671cc6034c0b78331226d0ace73f86c528c2191c25182b301a6399c0998e7b0e421a3c42d880323424e82159ce7f0d8a0afc251864728c2471c43786b90d261af4072805f05a22cb40b583891ce21f541708e7d233612ac1db8f8d056639daa30c2291cfd471e32384a3238e1ecc9d0c40700263e5288fc0d7057e089c2148f6a856739bc73682b7056637b40678f6b084639cc4d5c47f28c10ace2538e6f1cda0adc0d0864703ee1ee43fc84a303da017c0728e7f0d8a1af41598e71059e0eb439780c11cce061473e42b3901a191c25182b31cfa1f5c73381331cf6) (ReplayFast.packedGroup 6 0x39e406a81ef013239ac0b58e7f045e48c415e8e71030e398c732806f0eba1e1c94e41f3815639e406a80991cd605ac17081831bda398c9ba8e7081ab034406a8e5483df18fc0f78ded01ae399c1c48e75015639e404c8e6b017a105420c847d07720f0c28c8e77091201f423b8e63204a39c40c3818b1cca161c73e8573193507be31f83891cea0264735816b017a07bc20a847d077239dc739807d006a08ac90e41ef813239ac15e81f303de39c44aa885c8713398c0558e79092a0264735816b111a399c06a83890a4639f40c581891ce239947ac82bd066646221c4c0ab1cf2223473380d5092a2a3473881871cca37c404c8e6b056239bc5468e71015639e44468e67092a03543c08ded013239ac8918e69043e0e22546c0ab1cf22234733849501aa026473582bd2d76003a446c0ab1cf2125404c8e6b05c206040c281831bda399473e8e7101a2148c44640ab813239ac73f822d01551f6606b813881572a343ec8e6f015637b404c8e6b224639a40ce8e6306621aec0fa4a8d815637b406b8e67013239ac3da913f1cc64a74732818712cf0eac73847d981561a2607a8dec850b0b4412740ab9cfe0264735822f050a033473381810306398c7328e7106661a24055878f227e00148c8876312ce18fc98a42858fb20264735822f02d60a1473a8645085e2cb415e8e71151a25568cc806e850b0a1473b807d013239ac11787d902d62554740428587820264735822f1d6202f405d847d0f5e450c31f8fd91ce600d421d806b0eba46848258e6d2b9a451c81184f302a2411c1424fd98f5e11f423f949327a646cc30b915e8fb30264735822f0fb23a02758c0991cd605ac0c58e630cba39c23ecc09f01520264735816b094a39f40c587d91ce1034e05e80af09bd033e06980cf1cab399c06b8dec951b05ac0c3818b1cc63d649678e7c81eb035cb474099813203d24b3c06700da034421d842f1cf239cc88c8e748d130604344485d830e1a268a28e628133398c04c8e80835b106473a40f581ea1a240d68e748d13496406b8e672d4a216c91041ada4b20cac06b8e671d02398c0b584a3035a216c73780d3056a1a248c341ad815e395207ace631bda3f6473381831ce2061473e81811cca02ec0d68213042218fc1958e81222e1294160878f01ea20f4067885c835b399c0c18e710302399475881ad035639b41bb835d032a2a342ca8966a5bb00cc73446898a3249dc73a85231cfa062c3448e70a4ef02f405792dd00e9496605780bb24ed3ac69738eb124b14b9e10d80bb0422006c057807524b13ac6758820d1cfe216c95bc23f1cdd3ac610d80af01763ac292cce7f048637b28c5cfd91ccd407625184a5093e39d473e96331ced21768c58e6e8e43148c2044099843602640c1885d1ccd026673887210131389673387c1875a39ba04cce71043637b43e08001001202640338cd78eba1e1c3a447c19bda39c41608fd91cce06040c28e651cfa12943e080331cd2091407a80cf1cdd1f060c28e7d0e5e12940c08f591cca0b0410d805902d602f40579185019e03447378e791cfe0cbc3a4878f227e1fdc3b187c1243601b4736835b088606acaad8e7b05d6496242ec1871cca01e495b8ded1c4a335c42e901ca56f0924910c3af1cdd335e0c58e7d094a061c73280791eb205ac05e80bb1bda0334712954319ae39d28e3c32f1ce1462603c91aaa30f4adc702807b001a39b4205863f2121451688b8e64a03b068c7344fd9831a04d207ac0f500f205ac19791aa9c4b02f405780b505760b047368e71242204d266bc0791be21dcc28c803516b74acc739495580ae0afc3218871a312210400296448b570afc1178491096212a425686bd1cfa39e473b844101a248ec2d584c890c319042179643081121760c1818b1cce3f6473e48039cfe109c24a8e63065621746f680d1026a090c073806f0eba200c3c391171cca21840c08e69245e423431f9221081239dc29184af1cf921866f6823b1075217612480e31caa216e0718249058a084c03a8e7f008a011c31c80471ce601147138e69003a18fc73180d71cce1b8412482c5065608e409c8a9b0866108473c8e75110243bc3288e810a3214ac58f81291cfa0cd43c78e71107a462a41dc49500661104b4e87671046034474086c30992207e2c984c4902739cc1da91c68fa709243e88e6e87135aec06b8e6701aa05bc1c486bb857e3a02348c2c11d011a3e00481228d13035cb574215865e398a06bc2e10fa639fc10a8e750d1e04cc73d842b05c2035c73886891cc60cbc53a46898656085473a8e7f026639ec3448e7922ee39cc1da842b05c2035c7388e6302f65a143c8880d1d9a3a0210ac2150d1f086c73f80e104721a367bf8e68842b0b8406b8e7101c2085473e8185096248bc348451d875239c210ac8131cc61a3c31f82e101ae39c4740872f0b3e05ec07081331cf6147c34682151076407473c851d2221085617090911cda3a0425280d71ce21cbc73f883d042a12a42568e791cee1b0c7124215907a1fdc17090911cda01ec74084a501ae39c439782c102f6016473f80e12d4a48bc10a8e6f06561b1490d86bb1c4a097c73b91870782444473c481385c21f4e06b87211ce11a3e17080d71ce21a3c390c2490d230ea4737468f9d02129417080d71ce21cbc160859f1cc605ec73f81331cf6)) (q (ReplayFast.packedGroup 6 0xe3434982d3256244a473e87b50b5e44fc16d42a5a3621ecc09592890b990996731817b0702096407781411a7a052c2b68e050d8a39ac1328e77228e1a4ca3082a484cb03bc731817b1a7a052c052807b0ada38143628e6b0666068402c802704ca106c28c91d724c211341a042658c7e09947404e05896212b473e85731ced1b1603d80a51cc605ec02c825902823814402883d1d02395431f86511f1639fc73b86c50d2a1ae272ace6302f6029407780270836146419791d69c0b124474084a5093e39f473b94fb1f161bb48a44d3d9cc605ec12c807b00b2029401391a50ef2124420a8491004e153c209451d859a1472651c3ad1ccd0ace3e882b31cf12c8e2218e7a951b00d495c486fa9ee3dac6f6485da8c239bc115968b1bd908a604c8229045e39bcb5c8dec8e9f128c10d87d31bda10a43a786918c8239fa160c6510ca61bc2052c0a51d0102a673c80eb01ca39bc6f6842f2c1502960528e7510ba21bc054809d055a009415a8e6f058239dc1db8785042609246f68e7f0c8248da160c2c11ce2029442e886f055a009404c86910432598c1d2469190ba0aec736869f056a39bc1608e71014a21bc04e82ad004a0cac18783370de2398c07f8e650caa084c846821b049239a46f680332431029674082c11ce2007c0528e77095a0ad415e8e6f200604d2052c85d10de029404e82ad01de00942248a8d06561a447388b231cc63a0415d82b51cda39bc7fa8e690f0a084c42d821b1bda00cc91a812296470d6c546832b014a03bc7318b231bda048c3c4919f194612c47408e7d0576410473683751cc9328e15e8e80965b007c072923c96472a341878027164639e4b6384a91cda0dd408084f708252c8e0528a8d1cc60cac0778123227e1d8c1bc84491d02217400c802505763c5473682750d1e07a496e4a8d8892217443782ad004a1e1410c4a539cfa410473b485d90de3a0415d8e6d26520b0442e49558f32398a446c37b22a60dda437c6bb1cd521761b38e70903b1cec3ecc6e50d4116ae32182bf045e07dc3dc88230ff216aa3dec6951cd9051e731849901aa186c31f802900b21ef43ec8e6b058a06ac1018653028e39b473f807b05761b0c3bd8841107a207435c86930d2a39dc2568f8b08d613cc239886f09891f663de80d50336026415f87d900f601f47368e77058606942568e692d7237b411081f723421d748dc47d9857e016424c80d5033647243d9833103f91ef6010817d02de05ec73e8e671ce212c4801476f857e148c32387bc8be312642518e79110239d22f5c17b00b203542f8868f0eba1d843c38123001217aa347c0d503df07bc03445f182f6016406a80010006048c8d885eb9d020e2624c82c123910b861138d3c802339ac0ce8e751f2a1ed43dc9191227e203400896a71cd639d40ce8f950f6a44fc3d984a3057e016c06b8e6703f239e406a86e11cc64724198868e8023128c15f864700b6035c733840b001a00441708e7d03f239e406a86e10ef50b869688e6284471ee48d0880d0eba101c003806c83f3035c733805f044607e47374223895603941118e7b0bea569426f42238956028c73a8e7f0856088c7378e7f01ca39d474086c505c245dc7bf8e69046a204a170ce7f1cea3a043208e6f00be039404c80c105c2536412382071cda0aac734828916450b8673a8e811cde0acc735422380be035c73381f9a0d6259a051ce7f01460f0473b83b91ce6007425880d71cce017c04c81f91cf2122423a80d5092610cc1118e510dc218fc17080e3245e5ae491980751cd60ab4736821b07ed0b8673c8e6f0d921b5465142239cf210cc06b8e671cf617c43028c9c83f3028c1dc83c10fb2123489640a38962035c733805f0132551420985190a5639ec73180a31cd63a0473f82bd03f239e407295e1044507e624c81f8857b026415682b50579088e73f805f013203948bb8f7f29b248bc31c8e2714a507e60b7805901aa17c4361843d2aa21322051ce7f03f2028c73c84b101ae399c04c818504460ab415882bdad7239ba111d5450c7e12c420985191cc605bc0f98e7101aa0fdc6f88e6d0ede39920fcc0d71cce12c42098e6302de1464aa2863f015239fc0c28331255107ce19992f12629061611182291cd2448c73740a38962104c0518e80815746442e640a381ae399c731816f2d125b0204cc1851bda035c73380991cfa062c4b340999cc602ac73c8497030a37b406b8e6701aa0e2473a80991cd602f40f981871ce20af419980a30c7e106423e85191cee01f470241f3813239ac0c28ded03e60ac473791231cd2067473280ab1cf2035c73385ed092e0e2473a816b017a0cc494e821f0f1e1e448c8883f03f218fc20c847d0a3239dc2b985b283e7399403c8f59015639e424b80d5013239ac0b58331235506160c280ab1cf207be2208e7e830b02ac73c81ef092e39f40c58e71030a5aba0f7c0ab1cf203540f781f31cce0b846f685eb1ce2398c0c38e65013239ac198929d0f1e0ebc8c88e6f224639a40ce821f03f117ae0f996ae8147026473580ab1cf20354051816b057a0e2473a8333001e44dc28c821b24ed028e0558e7901aa0e2473a80991cd602f403e8079014639dc73283c1030e398c738800f0b0f146420942e1815639e406a80991cd60b8403c8001001239940c38e631ce24c2c2f542e18156) (q (ReplayFast.packedGroup 6 0x49473a8429001639f40938e65004e026403e80011cee01a4257857b08d21d9c2ee84731046179c261400780b246ac3be87730656203400382190c7e21d2054c00b1cfa00340938e65024a39d47318059014a007c04c8e790f3e12ac73380c102de03946f680ff0a32148473d85f50bba15ec73b807d10821d740548e7e81ff002c73e81271cca049473a8e63014a03bc782880700fa108c73b8e730af6443a006c01f0132030c06a80c1095639e2005c1251cea398c0128523001639ac10a82cd001a0cac108821b1d0203fc0678e6f0f4209247348e7f1bda00cc43040ff824e39942cf8215001a0cac012800b1cd60b3410c80ff1cda01ec731817d024a39d429181ef814a03bc78240ffa4962a0a006c00b1cd608541668e6302fa049473a8523024e399407f80fd014a03bc01292910f2220340f791d700f601f40068e6d1cee102c1ba863f2652086434f83370de107be09281ef1ce908560058e6b024a39d4738821504ca033c73782c503df3a0434881ee84cb39c40928e7501de398c10a92910f2220348d8800b1cd605f429181271cca03f402c80a5004a475cb59800d1cda102c164863f04323a0419e8f250e2a1cbc49b400ba336099473781251cea3a0432382a51cc605f429180a501de07bc00591d6854b049473a8e6301de0b0c1638e6d1ce20ccc152929084cb3a040678e6302fa049473a8523014a191ca30814b914e2cac20541279d02049c7358e6302ea049473a80a50c8e128c1d3814b1cde033c15982651bda0ccc2a78e7082970e9c05f81251cea049c73586471cc605d4077809905860b1c7368e71034232c41ae83330ede1464290888b04ca39f473d87b101aa467c73c92db02950e9e0928e75024e39ac3238e63074e0cc40f743a79cc6049c735833104c907be0928e751cc603bc00f8099018603540608e790956129c73e87991ced049e0928e751cc603bc00f80250132049c0f780c301aa033c73c8e6f058a48bc91c8219094e3a0473e832b1cee39fc320879883df0e9c73186b3059a07bc73846b39d0201e47318175014a01640a08127074e1de489f81251cea03bc01280990432084c195830f0e9e475c94881011cf214642908e7d09f639ec329c4ab092717d42ee43a7824a5ab2132c1251cea128c731807902ea07f607780a52355049e0a08125024d07be0ba807900b202940778779227e08540914127ab2a3b7c32a86eb020104960938125042a39c2092ce6300b204940fe84931cd609947328175014a01e4359877b107a482c8cf8e7f1d0207bc10386530ca218fc093832b01de009c00c801f004a0264af183a706b60c4c9b882c109f6052c35e86b91c0a1a4c8a3872d0bca294a359c1ef03fa124c7358207003e026406180d50182161e2548e78874f0e9c396873b0d7a12c43fc80c101861df2132c0fd01fe0b020f7c1271cc609940f7454f858e0b2c7378e6d019e089c1fb4265824e0cac012910b2bce08447378e6d059a033c738838304c9124e7318331024d04960938e63238e04946f6849103fa009c00f809909263e342a78e8121de4c9a249c0e5014639e424b8e7c824b049424881270656009404c8493016239fc120822f1cde48bc735449384360844735844d845e39fa092c125013e01bc7408e7f203a2c8a092c027092203bc0538e630eba1e1c2c38124871b398c00f8099071907f601381fd08290e3683580eb1ce248bc1998e6a86831b1c74042db806a03543e184c51cee11cc3e241fd824e0cac7318025017e08640f7c3311cd5049e09384b11cfa398c248817d095239e406a80ef014a12b473b807d2355049e73180a5004e006404c8413082a146431f81fd1cf2049c6f680d7165a0394733807502de086c10392a91cd5049e0f78e6f004e104c27b8519082a398c07781270a5639f40be812b227e033c31f8e63014a21dc73582c101fa3a0473284a51be1049e0f78e6f019e009c2098e7b024e44fc3b18e7f0886582a0f7c1fd1cf2009c20a8413003e02640f780eb2466153a0fec027082a18fc20980a501aa0e3473e852b1cf6028c6f68341024e10fc737878f227e0b6c8c887631cd601a400281fc8683009c209838d1cfa14ac73d8127227e10fc3b18340871b035401384150c7e104c27b85191cc60294077817d092e475c03c800b1cca39ac07e82c08683033cb058e7e85b702640f782c50681049e73180ef0a32049a0f7ce6301de009c0f782c5058e0b0c7358e711cda104c20a85190c7e0b6c152c78d0b9907be73180a501de007c04c80c111025ae406180e71cf237b4733816f024646ac89f80010ec607ba132c07b1cc60294077809902f6099473782a51cd60b1410a91ab068317c474042a59cc605ec03d8059014a0ccc152849109621de473e8e810fea486a152ce63066606840bd807b00b202940778027054a1efc3f991c904d60e343598e8084cb398c0bd807b00b202940778027068239dc1328e6b0666113415291c9075a124c24e8e671cf21eb473e444d892212c44028e7d0d8a3a02132c2651cca03fc07e8e6302f6016401282c1089a02fc24884b10432201473e8e8106561b163fb921a889b099473280fd01fe0b048e6434184ca399407f80fd004e12b41a08e6b058210521a0c4ad04ca3994731817b00f6016405280ef004e068419982a50f7e1fcc8e4826b2402) (ReplayFast.packedGroup 6 0x1b0c06a84910166004416882b50daa028c46584c72cea11da051c0b3002239fc11a868c80b739fc02d92b700b639fc04c80e3245e0614735405b8132016c73580f51cde038c917405b81ae399c0518e7d00b639c43e080a31cfa016c738872f01ae399c0b984a5057a017c04c80e3246639b482583f70f6a1ee406a88390ff239e435e8b0f0d821a5426f8e770bce063cb55405b894a39fc06b8e6701321f5c73782c72d71004606b8e67013203d4737805b01aa39e40088881058e259a008c21b01ea39bc1258e6904920044740405b81ea39bc1248e6b0d763a0473f809901ea39bc09296b909220924735805b049639a410d80d71cce190c93387b302561b848e4412b9cfe39ac32187d4824b03d473782491cd6086c73f80d71cce0ab416382c31d0239c4736864302e20fdc24c84a5024a39e2093c6411d0104960fc8e7c81ff125420e8e4881df39bc36480cf095a3a0473b80ef034606ac7348e6d046a0f42077c4ad1cee12c473e8e81019e001c109821b251e1a24055c44100ae01f415a84910f2e487423b802d077244ea04fc09f1cfa125c06a908d1cd200cc05484ad1d0239dc73f844104761b0c03587c30eba1d9c739878710460ee426485e91cf6105c28c85290a5e398c8b9817d04320cac094409f9ca2027c73d40a9813248bc8468e6901521e2c73692e11cc502a673f8e63018603ac73c8441211a39a411d806f0eba1e1c0738e6706564b8488b8e6d1cca0eac84881ab1ce20ba417c409f80ca150409d409d9ce600d421f822706821f0cb61409b8c2218ea034d22b1bd9004e0678e6f01aa39e404c8065014a220473a842f013e027473180130a4639f491c8061048639ac3228331044607ea009ce63019e39bc06a8e790132019405288811cea10bc04f809b013a01a473e92390956018473582290c8a004cb5e840680d3398c0678e6f01aa39e404c8065014a220473a842f013e02a4034872100c2191473540a9885e2024406913f0ece4b4400191a8814b37b40678e6f013e0b141618e811cd639b4321822f2096029473a842f044502966f68e63019e39bc1628e6b045e3a0432182c31cda412c8d0875d0f6a44fc1638e7101aa39e404d81f30e921464001806d08764b8c73940698132030c06a8e79019e39bc7408881018239d4253800b076e39da02cc2c500b239d4109863f01320ed421180351d0217c4203880d0ece5adc0364059858a0844731833504261c64195863f00c2001c04c803d05823a0473f885b0be2578c6f688810056090c73c802d01aa110434792190eca1d9c732885f10460fe434584c51cf6188c23980591ce611d4256857d08d1016628583ea801b0574732400b885e3b32003c1251cea5a7c740800b1cfa01a40068059024e39940928e751cc60294077801f013202a473792451cf2001c733816f0f0237b4b5c84af1cee01f478240078156086c034800b1cfa007c0938e65015239bc9228e7900b2001c73580a5024a39d432380d71ff6039ca7b8ded095e555417b9037044239dc360880b1cd220f414c87bd0d7102ae034800b1cfa007c0938e65015239bc9228e79024a39d40038e6b0c8e003402c8e63014a052c0b78e6701ae21ba054c1251cea001c7358647001639f4034800d00b2398c052801f28c2052c0b78e6701ae1e7c6f6911f1cf101a602c80071cd6049473a8e63014a01a40548e810c8e003c73882c7059639bc73694610fa2412c73c87b9101a40f4aa08e77221e39ca054c0bf00b2001c735800b1cfa049473a8e6301de026c06a80cf1cf239bc1c682c302563a04736878f0c8e02aa034ce8100d2049c732800b1cfa15ec73b856d00b2001c73581251cea398c0528647001e11547388695059639b2034c0bf00b2002c73e8e6301de026c06a80cf1cf239bc1c682c302563a047368789102a01a202cc0071cd6002c73e81251cea398c04c85190a4239ec02c80d5019e003473c8e6f017e17d41c682c30bba3a0473686470b9a3db40344059824a39d473185211cf6001c735800b1cfa049c73280a5003e01640b78e6701ae37b474080a90f3e39e4a7b822b1ed502a62fb80b1263d016673180071cd60cc428c8e8100b2398c05280ef2356049473a80071cd6191c0058e7d024e3994013801f013201ec03e81691cda39dc257857b08e20304a6b869f272d01660038e6b001639f40938e65024a39d40138099017e016403d807d1cda39dc2bd84711d02179434f8647272e05a202cc1fd1cc5001e00382c51cde0b347388059194501a60938e65024a39d42b6857b111e39da02cc007059239b403d80a5058a39bc0678e6300b20b34738817b0efa206474080bf001639f40938e65024a39d403485190a4239ec2fb80ff225e39dc2b6888e80d3001c1628e6f019e398c1668e7102f60b24736807b03dd001e74080070152002c73e800d024a39d473180ef004a01a46f68429042a18fc2048809101a44fc3b382652d360842132c1251cea10a410d806e842b01a46f681251cea009413240078152001c6f68e8100d3049473a80250fa6084473f885b0eea39ba003c1251cea398c2908e7b0a3202a40058e7d001a049c73280a501de0094034800702de399c2fb80ff1cee3a0405481251cea009410a82658432084c4018782842b049473a83b7001639f4006863f2d6903fe257964880d3)))) (q (q (ReplayFast.packedGroup 6 0x399496b87b6801b398c00580c3002237b40738e6702de4932004ce630016039c733816f01d639e406180b3002237b402b8841230a1d74001803500de3c1473984290a324acc73a40019cc6002c06180111bda39c40bd80011cd6113432e40019cc600446f6800b000239bc0738e67001a39c406187a11cd200cc03488a100ce002466b4069802237b43d080139cd208ec73f4001801a00446f680010466089c04c8e69034639aa000c00b018600446f68e631ce205ec000865d1cd500060068e631ce205ec0088ded00ae002c061800110821d740098e7300d200b40198e69013b068c00580b1015a00446f68007043218fc0159553077239dc73a88a31cfd01a67318e7102f600446f680570016030c0009184802700446f6803500d100060068e711cc601ec00080091cda004c73481a50132335c0344099801602c40088ded0436089c1088e6a80d3002c061801100ce37b2009ce71002237b40048e6302f6002c061832f002500360068e708027048c8cc95f8801b00340058e791f2e03ac712400f83463bca006c0111bda398c19585ea8017028c73a8069001612c4b48400b814639d40088ded001639ac0348e6302f639c404c80631f1a39b4006875d23420442006c09d001a39e40518e75002237b4009800b1cd6089c0078b5a813b002c7358099014639d4031809f1ce23e34736809d00d2398c0be8e7d0a6214ac3c980c0813b01a40068e79014639d40088ded0026002c7358e6302fa39f42958e7b0bbe027204fc3a90025003e01a84352d3900360518e75002237b4009800b1cd6089c067800d0c7e44647398035001e484c40b400f814639d4254800d0c7e10541d9800f1cee3a0404c80630152027c7c68e6d0d2a029c003889708a215b4239929901aa39f40bc81571cc903562fc8e8e815705bc733400d801e39dc74080a31cea12a404c80630152027c7c68e6d0d2a002c73581a1014e004c15880111bda089c003904b0f621ee48e588150ff209ac35c835b0d82137423984530ada051400640a9801e39dc03e80a90026002c73582b1019e003c73b807d002237b402b80a7014639d4113863f223239cc01a91848153029c009800b1cd60ac40088ded044e033c02b8870813f39c40bd8e62801f028c73a847d0c7e002c0518e750026027c73880a71cd60ac406787af0a32003c731409f814639d425480a700c600446f68013001639ac11380cf01323e34736847d0c7e027c8258cdb1ce6468401a875d05c210e473d96332d21028e05180a7814e01a2051c00b1cd65aec0088ded0026089c15880cf014639fa034c013001639ac0088068814b447c740400b80261474005409fac2a26aa005c0610132029473c91b51cee027c0058e74813f029473c8061013248f2005c0111bda5a3473f83b70026033c0088ded1d02027c00540a580c2004c16880991cfe030405280ef2d2639d2052c0111bda39fc22080130d92090425980cf05a2001c0528e75096212b474086d51cfa39dc54f8203251e02aa052d6930025027e40687672c15004e73780131cfd01b623f84dc80d711f4246405b80c60302009c0111bda004c31f805b1cd602a403581271ce901ae16280111bda027c2c3405ba4e2004e00980111bda018c73a842f1222004c0318061261e505c009806300c200446f68e75085e39ac9868e62802700446f682431d0200446f680990026016c735865901ae48cc0608e6d014a0b1c03d904b1ce21ecc8d0875d00de00446f6843b088639cc73d9297203a408473e405b80263a0404c922f00d639d476f80d51cf2129c2558e771cfa00446f683b7001620343b3842f00b601b206ac0111bda10bc00380d501c639a43d081a30e323bcc73980ff006a20343b3969c80d7124416280070132220425884ad081e39e473e8e7700d600b489d820d028d01ae03e80111bda0b1404c88811cf2110436180d500ae5a743e187650ece1d84739885f10461a2c26484c50c4617a423983eb1cf6142c1608e6302fa48741c482bb1ce239b419a83710739004e0088ded013201ac73580a9058a4234734801301c639d4440809f1cf103d68b9821281c700446f680330f4a39dc253883b1cf101ae74080111bda026415f80d72466030473680a5209646843ae806b1cea128c051406b802237b4b0480111bda2a3403540d7857e00446f68099017e124400980a31cea220425884ad1cf239f473b86c3088248ec2d5817902fe06847328e711cda0dd47fa819d1cd1028e2178746802700440098dec80b700446f68003006639a43d0832b12a9004674080111cfe016c31f86430c8239ac73a80d71cd25a8c05880a281af39fc02d86411cea190c735863f0022035c05881af0425035e73f801100b618fc3208e750c8639ac051c0751d7e5a0a02dc0a31cf239fc02d8e75002245dc7398421002245dc0728e7f1efe39a47138239153618e454e40a380b639d473f87751cde038c3618011224659d473482391025016e0088e7f00b602cc25484ad1cf239dc0518e6f01ae448cb3a8e73091211dc31c8e270866327a06bc05b1cfe028c73780d70022061475f8e6a81af035c73384b11cfa12a473c85ed002203d43008ad681eb12b473b84a91cf202cc0088e7f224659d4713848908ee18e455340a380b612b473b807d01ae399c2588e7d02e612a473c85ed1cfe) (q (ReplayFast.packedGroup 6 0x2e5c313857d176e157c2fe84cb0bd62f7ca8786fd0d5e4e241fb45eba24a2f9c1a68b69281a440c248457d8a9e15f49c48be90dfe189c322853117ca0fdc3578bdf0bd62f9c2b491248c4f14c44a7946517cd17ae990857d8c4e153c5f485310dfe56ec5f3868b112243fc34485ad178a17ac4d1865d0af91a265f483570e6a1a24536468b8a9e2fa437f853117ca2e0c2a6938c8d132fa45f28381070a2dc494f8bdf09862c221d3c565074d197647589ab106519162598627934617f42b2857c8be3061c0ac45eb8aca16aa2a7c54f26da2f9a2a7c54f0e750e9e27583a70a2117a620b90ca8b572e9c2cc89a28b0f013493d457d8b322e9a2a7c715264114c636884d1172e14be2cd89a28a57163c4d1451d8c1220ba264c67303e2406a071c0e32185131e276942d252513160b384dd0bf9130e16c86690d5e21fc9be41378c0a45dc09b44b187d6125e1f8804d0915125631587e1071912469b3835306ae29b2244cb6b068a0d4c630447788ee37843588de488ef1ab43578dde88eb2d64a5b44559bc637ac3558de888a701dc02b91bc88a30c2c07e8400889b1c5c29d440f8baa160c744857e881303042e985830afe0f4c37386eb27361d0c4ab86a8880f18249be95c925750fe6356937f24450fde8db86ca81af1abc06b43d180f6467203fc07f1d063a121dfc4ed0aae16ec2d383bb0a6d0ed61e689e513ee0f8c51b867724450ece4449306874f446c2fe428583da0a121c6c2ff063d0e2619e833f059a03d21bac2cd04310dc6181949086cb45e40ae95152ae50d762e7921686b7173c2798f1086832c4c4928b42866f06fc42387dd0dbe18aa19ac06f0dd61f2210ac38523c907f60fe8214857b10cc15e43338cca0ffc86742f98c121c0c37142e189da1184b16851485b71184b1640698c2201bc04d91f9034a012c14f8068856b1c44b4042a59d4208c475b428f854a0ad4553407f80fe3a0c78f828f1e650b2601e8412857f0b343d542bd88f6189c64f42bb804a00a4a418ed707e10ad682682a507aa2a6a159c05108050a9697b904c85330134201426ba3a6488a132c25f28d5090e07d93a68483047428986ef09de13c4a5e832884771a64889835e84730c0cab794c4846b58ac8fb404980924c62119c03d082d08be1a98bd4845b13ec27c910884571c5c104833f067255dc37786ed0a7214eca9184b1031610440609533058e01c40ae824c84534b0c9f7422797722ec2111c38321e21d6c1d842219b36372a0fec22d1c29001600292ff03fa19ec3378dcc83fb4bfc0fe8dd8843f302c1a28b86842b3854115821f1c3907f631192ff29d107ee050867b280107e60148961050507de23086a483df187c03741af804a00640f241ada94218aa0d0c2e70da50676185937a831f0f9428a418586060464194417f89d63d2cb0f85110236045420895151a3d05c61ab817123de1be437d8c290de61cf439d85cb125a17241cc80c115820d4c5d7819700e628340bf85991a5905fe2b2811d027d05c637c86f70df61bd4379893f1b3a35dc6208da502e22f2c2af835515a60824881940d0a7652d419c85c308225454038815d027a400c12641718dea1bdc6d286fb18821be46bb8157041e05a61818f250abe0de4b1f83a282bb013c022813a82af0c0ca5a414b86f2548a0a3c2d92b461ff4366412b8b32276a093c4af1ff1001e0038ebb1d4e0a2475a41258b42363a091cd710b523652088cd991ae636aa07fd10f2bfa17f2077c6e70dde0cf2071cd11086a393206bc6610c12474206acf15077e1a82067d6812c7a0302007c061001d02ae0a0835d0b0a11248c640a985fe06fc1b2825f2626058c18f40a789d65892052c25f2c2d028e423860b232e0c6444340a18cf618c204fc18b0bc502768fc83dd013300ac30f827b00df11843534069811e02c406f914f04fd0166b2c8599283500d6a389432805b121c931848c80271bb4372833a80231aac3068e18801b074c940400b9c8225147a24009892e05fc4204007800e40cc1468fe2800f0a3c1458fde800b3f347eb92f519e5000e22d87848003004409a80010016039cb508e6e8003002c00096b10022462a000c00b015a00446f680070002001473580030436002419a8337047a08dc7378e690346003c02c8e728013086c0088ded2302004a001ce63000602ac0058f97000601bc3b38823000200340048e6f018600446f68e7f0d92110440f9694800700040028e6b001a00247378e630016030c0088ded00ae46140168003006a00cc8d58e731cd20cac04e400d800e01ec03c8e6d202a3992002ce6310ba0014734819d001a1d748d0833103e900360028e69002237b4019885d0016030c0334005801a39bc42e80011cc6002c0088ded00d200140b78e671f2e01bc3ae87672342208c04c80a51ce902660058e6302de399c7cb817d1cfa05d4732885d016602b40088ded000e1dfc04c809f1ce60d0416d409f80a60ee4015819b227207dc299863f251902660058e6302de399c7cb817d1cfa00446f68435087e0264739406f8016398c0b78e671f2e05f473e80c3002237b493a806f1ce653dc21f8e7501334a5c73d4005801a39bc42e8e630016030c05980111bda015c42091c9230a4b043ae87b3000a146403781f707fe18fc0d640699cc6002c06180111bda01ec03c80a11cda) (ReplayFast.packedGroup 6 0x52d474582cd113d127e28c8fa50a7a12a490885b3055e0a1c0ba868b0f121e4489f87a9107e0eb424f8df10eba032472d8ed1025a010403a82a91e0e086c8c98532893f127c87145b3a09e3cdc228c17908a114ce7ff8f2708a315cc24e87530d15102e8248ff71eb6067cb3f868a880b157c07c96711f4a059c2f380210a320ea484e81791e8614f4898868b02c61e44847883f075b15cc24e85b2862b3d8c2b9868e85ef071c0e8802a82c746d48a3826f0d45020e0b1808280af01e42b9849d295237c402b8e0681f317e42e185c70326157c07c4235a29a59e207cc02106fa206c09c813d00be010c0728121004e03e4060822f06fa07ca117c71b231e3c0a0f9cb5d0b161a3a0c9c02106fa0dec2af8267074e17e48d992e90b8e04548df84eb0a3204f48bb821b03263c4c7b8816f045e14cc88c863f05ee3dec0f983311f0e0c54954422f8dc60e7c1d58f868327157c13391b3074e46fc2fc910f027a45dc2ac80e50d86170c2e3859f022a13ac28c81931d363a2c765868b0f22203411786e31d8e0e7c23a849b076e102c7609505075a4ccc75c922f1d5508be10d85190a66446431f82f71d5607cc95583151d81064e2af826722ee086c8d9805f221e0e9c2fc85c7022a46fc27585e70a3208bc29991190c7e0bdc0c9822b0469064e345878f236246443d181931f5a54349558fbd062b0ab41d142f7a2e60b041048314845f15642af83a70bf246fc2f385190dc60e7c11a868b0f2246c440687a303263f2c7de8fc7045e0edc202840b08ea54143378fce846b0e7c7a183ab1e3500be062802e845f127c7e840218042157c1bd80210b76169c27985390f0617f429e87170782444409d402185ee13fc1bd822f0e3642bc279837d0452450411a802106fa164c3d842f7845e1c6c857837d05ee16445ae42f786fa42bc117871b045108be11782f685af16549e689a6847f270434f8a3e845f0dec1be8353045e1f545c88ba10ec20b5c5b1422f86a608bc8fb837b06fa1f545c88595132e1d8416b8020845f0dec0a0823f0b3e4ba417b822f06f60df422885950b320d4c857837d17221ed45d0445188a226744e48dfd23f61dfa228c59106a6265c2ad86dc845f0bdc3a8837d260a165411742f7a15e51043da8058857b32142ca89d0854b388c155423f89e61fc41bd92150a7e14e4857837d047e1e94b3681870f6a0ce4104828f94ce59bc1a88357288508fe279857f06f642bc3a8837d27a6185c58f966d08a202ec057818729260ce410487bd0da2585453982f714ce0a74150855b047e59bc1f5828f1f661cbc2f682a51f6e3f0415e8fa2851f1f4c82c82311fd508fe1f587f5051e08fc3fb906f04623ff23fbc5ed1d3a3f4c15e8fa8847f439c11f90748feb42f47e285ed216d1fc62798539215e0df43f8855b259a1ec23f9c3832be11fc6279857f215e0df41148591004107ce0bd81f28fc34eeca644021a15e0df45ae8021150d1f5e1c2838313851f562cc940e8fa70e144e247d1acda45640aa47c5a7522faa3e1c35317251f06571835117b51efe1a993dc8f7b13cc2bf8f610782018c90b8ecf25020774a8a45378b4e16ec29b47b98b76501a3dbc345069a2dca3d2c2c1067d1e7e711932906710b5e27991410f3e1b8c11a869f08f9008616b837b0ec213cc1be855b0f3e144429b8021038e120c3d247b585ae0dec3b084f306fa1ed4543855b22821e7c0e38511046a008424185370f4b17443d282ab035609b4ad6824c8f6b0b5c1bd876106fa1e7c279869f082a1b8a3d9d5eb2bdd1ec646893e08f4b0b8c17480c08f3f156c8a087830eca25147a9453789e614da3ccc7e307191e5eab085bb080218023c9d33f17b11e365f98c528f0f2dfc1a98ce2895b14f429c83c1095a450a3c1d5610b764eb23c0c1411e311dfe1c295c08efb1d94289477ba5d210043014779871647923bac38b22c51dce37d86f518691dbe380870718c91d9e6cd8dac8ecb0454a2b419382da064a203c661080d1d8e21396668ec31174b2f475d80f658823adc6eb2ac51ace35991c4810705dc041474f893637ea0b8c5e702e11d2614f91648e8f185cb1147378c365812390c1a92bd91b8e2ad961e8dc30b1ca8046df8e2e576a364c06129b11b1e39694f08d531c7c35445d78e26175a362c4eb2c351b0e06f87f08d7b017cadb43fda1a21cda10ec21d07f91aee187833e8d730694adc46b39c1652ba354c6f527910e5e2ea83968d3f0c34a2846998cf64ef2348ccb9199e16a4664468fa74652b2027c04f0ff5064e06381928d1b0b147fd468b82ea581a026c04d0776120c1f7406d894e01b2344c57b22691916373917e81c7038c688842d084a107c72140e381c6191421c84311c951916854843f1c7d038e07190aa84671b9437682328c4f0da490245eb823a45022d5c5d30e7514be2978bd08afb08340da452f8a5e15f2298c4e922d514be2958be70e1a2edc28c8b830a562f9c297853117ca1c243858be917be38cc357866b07fe434a2bec52b21fa2f9a2a7c6070c5114ae2d5852b0afa2eda295c34d16d21c7c24885650a5614bc47685c30a9d15f61a68b690e3e12442958be90a5e167c2988be5170651942a688a522020e04357833904122f7a2a7c71b09d614ec11585df0a2114ae29785bf0a562f12297c6450a622f942a78be90a5e))) (q (ReplayFast.packedGroup 6 0x3021e0c1b7038e3ec41e687650a2908fe11f82c78782292211fc7ef0fc6510451688bf06f627441be89a700422854a2384ed0ec20b1c31f8445031e145420295c1068a4cb40a0823f2a2a16140809552888b22fc4d38345047e1d92163c761146e274451f8661088a0f340f989e5109a152425f82c6888b13b445f89a711d614540818345071a27040988765036e102e100825287430c3c0804065945a0df44d3837b117e01941d08a3728820f045248345075e2704205811b022a4b94a2484ed0ec254ca205c473117e279433b84bf0b121b3c510887b09da1d84423818f0a2a0ed4a9986171489101645f838107062704104951527250f061be89a7075b00fc9e343a186fa269c117c00d278d01961be89a7147e0d141a883ab138225eca248021142a27941ff8a2d0a9206341be89a7117e0dec4e884ed288208bc51b866505520f341d08a4508c21f24b168141026a570403287eb101e111a1d0c6650a92488c42685ef058f204422242a989da22fc28a82e1299658b4522830d040211248c6833f0e2a292a117c37b045d0a96139861f036908be1f181cd299507ce3608a3f079a0f8c51b80051d2d00c62c78bc68043058c0188021289200c4010855913f9070615082a90c76246c353419f8b1e33220bcc4eb2282156c3718765077214420b1c03100420df4065c353284902460708f7e80931ea40e0403180624704010837d00920d140cf4049869a00c201fc2eb0da500c61be80310042470401f404196c2163c4c8403f8d1e163c079403186f605e4a6f9517006215040f9803f008250342fc813880830dec02b86ef012100fe01f804102f2537c0f984d709a2133c38d837d0092015c06586ef09ee4c1c0b180c1041e0d0a065c1f306fa00fc02b80310a820dec065940c807f01040bc81f309a21c6c018854109d61b148d982671ea6385c01f924883e71b4402041798e3605e41178e1682f30104018854106fa0dec02b817903e6133ca8780cb8f5a032a0f9c057008200c42a085fd0c0a170c0cb941282f3015c020871b006215041bd8179054a07cc2e287ad04c60ce2152c0410e3600c42a0853d0a7617143d6837b01de098e1d182c70dad08be01885410326177c13341f38bfa14e427a8268832712a41d04041806215040208267074e1b8c1dc85c3082a010437180310a82099c1dc91b3022a1c6c7a986c509d61a7c0154041806201041be8021215e064c0f98a210b1628220f9c353132e154c4c9419383260d4c2c78b9f0aa62dea0c9c58f1a8604245e4417980ae0df41bd80310a82032a020c37b0062150402b837d0082032a0b1c37b24060a92065c193061e0242020c37b0062150402b81f30b8a170c0cb80cb027605e4048871b0dde14ec376813b06f6058c01081590182010400e83c10d4201d43cf821b040a3b8c77a8edb24da3bc20bcc19706f600c42a080570b8a058c2e190af018202440bc86ed00820ee42088635000907ce1bd805700621504ae98090833f2f242c789a682f31c6c0bc4193827204f4021812081233c94a5a82cd23de0e8a033d54522dd00fe940860f07c2540c027403186f6157c02b8031007e019c04881638e36018403180b70a760e8c37792ca8123015c2af80310bfa181401f85c3032e019c0b180cb0e3604ec77e809102f314ec07cc0ef059a1912048d0af06560dec0108159008200741e083b908220f14350848700ea1e7c048821b040a0b8c15581d30dae00148138f9d1eca49ac828404186f603e40ae80412a8a083c19c86e10549058e38d81970abe1b141338f530dc60ee406080f9aa2a08ba065c37b2a2e0df406586e10746388c16694b5061e59ec98382aa81970df4ac083392a121b24b3d93070d1a0aaa033c55f00420df41bd881b0d1e019c0658143265903cea08899081971edc5ab835317f103163eb877680cf157c1bd8057062a00840ac8f8700ce0a8c06240678abe0dec010805702b20c547c380671d260a9c062c3a91f01019e2af837b00ae0c5401081591f0e3ddc1be803110363e64543821b0d1e181428c80cb0072162c5ae91b3025a383c7898067065e05ec939403186f6008402b855f06fa064c018881b03e6157c06290fb027a04e490180431e4a0c3c09040c58f5a3e9429e95970952400a018c03106f6008402b81590abe179c28c8f81018a0cac78983a9075e3e1c7b881970f5a3e947cd853d2ba644c40be94b502c604a41668f910f220e8c24e883f2d5103162af805700620dec01081591f020ea41d78f871ee21eb470d40578abe58fa018c1790062157c07c96711f4a059c2f380210a320a1c29e91310952058c079829b054e0a8c20282ad05c60b94062805722ee123426240c58816423a02bc1410f4e16cc299819f04c61a2c7b18e8b1c0e031402b42638f121e448e5883f04c60eb484e44058abe14f42548fa5018105e6018855f01f259c47d285ff02ce179c010851906f614f4898816301e647bc37040f3a0e241a42288f3a8063157c07c96711f4a17fc0b381410bce008428c837b080a14f489880f30952058c86a8f5b242205e434590490f1e1e448c8883f1c360cac8f783a3059a407c01892a121ae173435885b8862b47bc1cf40f39f4a008428c837d2ba614f425492110b66127c7b181790ae612741d688371072467c3ae8e07025a206c76c831501e6) (q (ReplayFast.packedGroup 6 0x1b2a33fcf790dd63c42339c6090cc218a2054c845109e47543e787e30151199e41186671b9e19fc67446678ce6199c671482395422b8c3328ae8903f1d8c72c95b32189206e20290a690330f5c0fd4763a44a1d8c727481787c64b2240ac0e1026659d428b48138c2a068c31b45d987361762408cb311682151c59a479d8f3a53aa406c3672651202e6388d470b322892404c55f2ce5201e87786d0900b324c33b8c6884a309446ea93b51bc916ce5de85b3177d1fee3e782908ca31944a7392fb19c21a1c57046518ca233ccb078af08ca34be497d86791541084694083f083cf017c02281a3048e01d410880b101665a8c0f386510ff60ee4a8a87b50825200e21095648ff701143fd47fda172432c20e90da8ff718d493c47f98ff20d4ca9847f9970e1fde1ab8a5c83cf068c0228247042201d405881e72d451fd629187a68fe31bc43edc577095e553a3ebca4b144216b450a47d38e3614ec8b786ef0f691ef616982dd16a51dce37c87728f6f43d428a47b5a91a547a3d3c7a7069a0d2c56447a794f60d5c61947a586ae29e23d1c7190f211e7e0ac81008f230c0c19e44fb8de213e627d84f900551e0e3c18c5106ae29fa3c1c34d06962b8a3bec77d06960d5c4e0477d92ca0d344bd47778e7a17923aec5470aa22b0a3aac1830331079e0d192fd24820df40f3475395e20b6452b472f846e261a370cfd31f92191c7d740fb81f64c1a367d3072cf218ea364c0bd08d103b6039819701d91a2e26b86d68cbf02bc05885bf01121d022f9ccf30bdf0d4c5c242739b66360c2d48dda82f70d4c5e741779c12397a0bac61f04e61a8a0b6c16d02ea05bc0bd8f6882db17bc0b681771e2d17be7878f0c8bdb1e2c35145df9b7637022e6d10703d60cea2dcc6d10da603ac8fe4373830e0dccb3640c5818a1f5c4e945b397aa16b45d845739e9e36da2acc61d0c3e1d922a4c023106514f685f903f0d2a42c2033c067226105f60b9817d1e39084603a80b1042114ce1988f4689bf166c2cb89d6895313cc29c449f837e571224ed3d10b32165c4fb445596962d4c5aa95c5169d114607584de880b11dc22a43c189a20eb636c848b01ba07020d6c2d3037606b2117c6e90dda195a0e0c48b25be121a051c5bf249501961be89a7075a008450a806501461bcc37f8a4b038228242c5925d1441070603296588147019402c80651412028c055c58b1441028e52489e5004228540328a0909ca0df44d3837b13a20bfc0558a370cee0f648ca80a313ee181c3058f79148902ae05189f700ca0df44d388bf0156181c0e08a4507824f1a0e0d34306f61d840e0846100de122c139826f0056533c27d814f0f9102ae0108a1500ca28244f280a313ee13941be89a706f6274417f883510ae02ac7be8a44815729249ab822f147d028e03285971411019605580650526028c27682a1880a27da055c37d134e4f1c05189f70b1a019451091d9144213b40558065117e0dec4e8837d134e008450a810300a20d144e0845105421f6c1c681b7022a57bc1dd95532a2a120e139861f2af911461c083851496111e38a85bf0e7d0a868ea90ff09da57040a08afb25d6292c2cf86ff0e6902ae1be89a7279a028c4fb837b0156009c27783bb2bde1012055c0a313ee10141508a4500ca02ac222c71524b902ae4f2850b079a028c4fb837b13a20df44d38021142a292c37f80ab147e00341f78a37003250b4af796610892292433b91f285430a8452243c18c16183451b800d147d0a8605189f706fa269c1bd89d1117e008450a82a1055228fc38180ab078213b4202c58d14410f0638a82a10a261bc43b28615252902ae30682ff14960e14358918d04761ccc22588a914421fa427680ab0efd0aa6104941685431bbc186877c83e701cc12640a380ca22fc1be89a7004228541a28351138225ec2b280a30de61c0c37f8a3f1496082420282b505420f941ee951506760e6c1cc80c1299e58e2051c06506fa15944d3835112f60d144e082a9146e0dec4e882ff117e008450a83c11492028c5228405147e1824330844507ba07cc4f28417108a0ffc86588510eaa4aec28d84e91496433c2df8a20888b144428b84ef09e21d9417b827329e9101610487190c2e1aec22285110a2e1bbc27784050ec911161f283dd2a2a00ac202c2f704e606d2051c065055228dc1be89a706a225ec2b283c114920d144e088bf0042285434980a304121c6415083e507ba545419f42a191d6144428b86eb0dde13bc278876527720bdc15081b48147182c51f80a310a64d5c4f240a3947e198442380a303e64f9a1e0c2eb23cd0ed62308784858f0b2432f42a980ca0df44d3835112f615940e9823fac4a1bac7a04065917e510403281cd047e074c7a092c70c261d9211fc37d27d501961be89a7278e51240108a1506f62744516823f115e0854525886b1086213c51b806507020e0c3cd89c080cb51041bd876109da22fc1be89a700ca0d144e0871505520f941639515148a0cfc19e84611e2208140c384092c5a022c03981350f5a122a154c76109da14541548444858f510423983b5058d0196a20837b0ec213b423988bf0b0216143e4949f0b3e17542248a451bf209641e0806509060ed415582eb14910196a20837b0ec213b40328a2d117e23ac28a85410be612cc247876502620a9c045824d03fe) (ReplayFast.packedGroup 6 0x1d040c18088843f0b5410f49038aca2142480c565033123f62e5873e91f30d4c47a48f78732471247ad46d16f923ce16f883291df093cb5c8252858f1bac37782c68cfb19f43318a9c8f6f27942a389d8812b037404a41ad8c1202040d6400b80161eda3e9c00b0fa513ee00584fa89f3002c27c47b580161ed22acc00b0ab105e60058178809f002c027468d80161a3217bc00b05ed1d96005876486cb002c1b248ed80163f9a120c00b048105fe005817e845b002c11641278016049a15dc00b0575090e005824291d3002c97248e78016531a115c00b045508e60058238819f002c06748e5801646d2471c00b1de5238600595c291bf002ca8848dd801654ca459c00b1165236e005960291af002cac648cd8016575a465c00b2aa52326005956886e3002c1b848c580165462461c00b299d22fe00595149173002ca5e431380160c4a45bc00b19d922d60058ed69163002c91942ed80160bb244fc00b113d229e0058dfe9147002c83548a180164422060c00b018100ae005802a912f002c87a488b84ea222a447c6630d66278216ac35305a9222e0c6873a91134d8467148818b7e3c42207c58b0b2e326a204c6b319a5076e005846103ee076c43f840f04de0bb48b0840890ff11840fb8f7926be1b9443bc2cb0e79076e00580bf016602f40ed48758e821cec37386e50e2a16044ab86a290e31c4c90a486f8b7e49741d287410dce1c54351895715f52146943885090c3182438194d4866f141c19b43d387a6160a428c85110bf32d442ec59913c92146428885b90b616642c889dc90b732ac2ca89d690a304ac428834d088a2ff2428c12b0b3211141a689ac89bf214426f8c9690a316642cb89d4908732b42cc89de90830c0c164483f801613442e5939e907716644f044578dd21bb4183873d22aa1a8a06dc4d1280e181422b80db24f6070400e91349073185cacf48358f5e567a385c70b232d04ae0958ca90b1e275a417ce9929d504ae2c5812a90570d4c5bd47fb836e0ca23eec35317011c2e3fd884e8d6f002cb408dff273d1ad6165935f0a5657ea0c6c6a5031a1a8a29dc6d30a761b42313c00b0da21b4c40e86a120d61b9439e453b80161c543cd906b0e7514ce012949c8a571b9c3ed873a8a4b166c2c78c9a80d3149437380688a4b118430886a706de1f2228fc3dd07ca026225ac4ed255e0dbc2c2409d801602741f291f887b70ef42bf4069801618441ed8068892f118403795ff0b050f6e03783e704f60dac27d43ab996a0f6c67143a58dca497204cc00b07de1f240a9809886670d4c5bf4331821e1bc2197c3530a5d043e005810e865b002c27685bf0aca2bec92e88330bfa490c372865d04f61a8a17dc1972721076e2328408831b1874aea40d18b7e17fa05cc497229d02de1ee8510816b03ac91740ad8c1a4d5a031d4010c61018612f93b080bf1ac49a240358d56522a00fc4e50a11005e3778514801700d402f834d002e02e400f800b0aca156c056405f817200d400580b7016a240448a8379073a241c1c181db065a10bc2994035921a002a00fc00b121a002c02f813b023a007c05c8332803f0d3400bc8b70b3223da005c0b900c6018419792bd0c8a0bec00580171c82251429d401780be02e4477813d031a04ec458806106720e0419580631072238c2a680172a2e23cca0c88e925aa19bc8b88e4d1ea245ec452889d0d6e1ad42d887ff23760ec200bc8b500c2191495385a315f6163c472400b85f6018405c92bd0c8a017c1a9813b027a002c95380350b462bec45f858f1275002e02f82fb01720d4c09e818d0276040c1a888cd00c24af419c838106560cbc031801f002e545c005895d283255dc3638951126604841ff80d106621cd428f8f568663018402f88af0ffe0ec4168825481a30d4c4ae818d0702018c030805f1c9a405c1988735219222a445588af0bf21f7441587ff218614941d880d1096a0c7a198c0631ea2018480b805f1c9a25742cf85b10b5a285c49d90650c4e4baa17dc06101724af419c8381125e0cbc17d951728320c2c19f871b128a0cc41a985650667249c2cc88be8663150447988ef11d2238c337917b114a159435885ad11c214ac47285971ef2237a17dc0b9065e018c19888ef06ae0bec72086e31282509c47042fb817223bc95380610e2a0cfc17d85411072230c46d806106720e04497832b00c6017ca26825304aa23a496a8ff50cde45c48218f552036224c9359250866302e41a980350aca249c1988061254e191405a801f02aa2bea198c58b127500d605c835300c63904371894100690cbe48a835311b902e605c90191069076e0318061065d02e605b80b5250e0e940318061066602e40ed8533065a10bc197d5bd1e7d0cb6030805f1c420cc470141db80c6018402f882f065e0cb4700842f1e5502e605b80b5250e0e9405c806100be23f41d588c506a207f470f81db11ad0eae94388310e5642bc2b4892a866702e447a890f068a0d2c46e8831119102e605c872b0ace15a448540b98e561c9c385870d0172159c2b4892281734a1c05c80630cca20ec1d5882f120623e41ff8fc90f2a0ccc2b485a9117120ee031853321120ffc47c483980c2191403195771ec21714a8b4835ab7642bc720482f80c20cbc1968f2e8a6701842999010815b02d4056805f0332239c09e48238d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1784029860f0e3223f4029871907da15ac1dc927d03ce0c9409d4199816602f40cc45e182fe33f4940805307be1c64307822f0cae0834015871f07c615ac226c1e72a0604ea117c71902fe183c67e928100a608bcac584eb0ab63ba446488bf0bc2062c792422f845e1c7c0bf869919fa4a04029948307da0ef436f841127aa083c226950b2af23d7c0b1c16303c123f6ac588438cae08344e4469999fa4a0402983df117e183c38c9509001e0cfa2dcc715073623f20bfcac1108605fc34c85b9111a1c7c481866f0f0d2b062dc869902fe210c33d8663111a1f7254ec59713e128c61a98ba490872a74518866f108528c62dc8a9d146216646a94a9d8cf616e4331883b195d2a364769161018129ee8ab950882ff29ec54e8a8d0cde29ec0bf4a9d951a19bc6684a9993ce0702546ca7b0b7236bc2ca8a30950736bc2c88d5294ff0d4c5da4a7b8b72198c33d8cd30cf6198c2dc859513c129d6014801d03c915ce2b98d9294db4bac2578a2090571bb4b0086a28d3316e433ec6990cfa1a644158a9a94d34d7c3524a5d827204f4021911494a704d4b3a8514945b3e24af992ea944313b4b164a178b22165c55249e7815e52524efc4ed0de1272644b88dc938b53346a34967955e152c5594941871e0e4406047f791461b423f0c11f128116e63fb89c50fc2259c38c85b9139127764ec89db8a2614441ee876493b313bc44b876507ca145a4ebc61b13ad178e2f181890b09275e37586190eca144a14cc4870532122a4eaccbd0a8e32b24e4c6590cae186440349c58fee259c3f089c50b730df42dc49c582ae1fde4b3835706a61fdc33d8a68935b12c4b06499f8d8a267a4d1d6190a25259e1178966881f154c207499f87de099a4cec04f0a2908be104822f2969259e3f08967133a133c368499d84121c64ada498784121c6492586570cb21864951496786a6248c4b38b7d0cf62f324b3c595132619ec4cf495d889220ca49bc4ed126d25560398df69247082438c86bb1245249e0c580c08fc31c7c002871f0ca20d4c493871f04121c6435d87e112472434491495181ee056a4a2c5bb23e9249e38f89270009250608b802a924f249c38f865104121d6c49f891a924f249c38f865104121d6c340871f0f0e24fe38c82090d76243411c493b8b32162c50c4937a85a4a12499c353176524b61a9899e925713e411c49278e3e0012491c8e92b1d246e1a98bd8921b07540c2490386a62f5a47cc34d06ae29d2447c243160513d627a88e68a4b149449589da907f222441f888f043d23d6230960c911f2224605834b1542223442f4889869a246c1a6821f06ae29d4444888d8aca0902444c9ad0b322ff2434c55704cd12a62dd84a890a311242d346918d2216942d68cba8fdb1ab43e6c25f26891ede3f491e08d6b04748ec469d996e16644f344798f6e275a1a1c88d0685018e0318f3110a1102630587eb0fda21243e688690c5e4c4c23c869c82ff16544ef40638d6a018c0bf885111122e1c41f856508121c54b25488986f21ad635a8063107f33642ca89e48d6b2144031856511f6248c4f2440981d21022031c0630d6a20fc1a98b7d0b2a24b241fc37900c51ad6031817f10a215940748379043e1c54204d4d1019d03a62e5967080c7018c0748353132616545be40e990a2018c2b288fb01d1076e2e4883e81d30d4c4a0899280c7018c35a80e9069a21440bf811d0bd616542c7890d123632ec66481db1e6a1be436e8cd5036e1504a558663081103a6428811d111224ec1ab871506063cd454d81d50392002c47195eb067e03a40f3813480c7214408e89df062e05fc1a68357126e26b44b485410ab63cd44ec81b703aa072437c800b111e0f3403146b582fe21441be811d0aca4764ad485170dce1bbc27886b501b64a5441ac8e3065120ae3388cdc8d6b21bc7f6818d8e7a1cec35a818c8ceb185c3c287111069067e4228863294905fe481912b11ea17cc47a890310a2067c49385950b1e087c38a817f1056497433a8cd8905720ac6664675843e23e433a432da3b2046c196492791ea1e1a0cfc92d033d23d61bc819f920644ac4818851124e2144481834d06ae0d4c49b893f033e087c0bf8851120624fc1a988f51265067e08e86dd0b2a067a49bc969135a264c181811d126e0ca249fc8fb06ae0d4c49f834d12820474289858f121e13c42778a9911723cd24a0c58f16f524fe4b482411325249e4f2892711f6248a49dcce30f0e22241ab811d1e6a2a6c49bc1d50392225c289417f82fe262247dc4ed0dba2bec2df93ac8ceb19d41a988fa925b27941a98379132524ae2c689d4920721442b388510ab6240c2a0892b125a249c499c851125624b41a6835312361c5447d8651000a1f84104928a91f716542c78cbb16fa332437c811d09da1c8c79a8515112606dc47d492f823a3cd2496c9e513ba2764997834d06ae0d4c37c8723135a25a44c988930e2a047479a83030b12211c0db81d50392276c315860709f524ae4ef859519a1249e2ca8cd89247163c666491b935a16546014915820224460c7802a921f26b42c78c00921b24342cd8595193924364ee859313a921c62e7887092170b8c17480c08fa357dc30040e9825e3cd41818791067e46b40c181a3120203a4247848b0a160f940079279020208240ac84610fa1241e058912685ab) (ReplayFast.packedGroup 6 0x5fc3aa80fb0256113629d867085d30ba4039825686e30e6c19e412b81f6003c0bf871528b9003e0a6866d001e03ec155817f02560ad438a884125f9003e0a6866d02fe0aac18180fb0c1e04ac38a871f0c6a15ac9ff9281089a003a155ca9f029b14ec07d412b82fe04ac4c484eb0c1e05320b1c7d5282a265a095c2ab025605fc0b183530eaa2782155c1630c7203ea0b1c83b01f60aac0bf87150a1e23f40bf863306e20c340b1483b855605fc1a1c3430c6d0aae1a980fb02fe183c359950928d20aac940481389ee22d231cc5d90bae17ce47686d282c7014c0b1450f8c6a0d0e30a86ed2a9508461cc879a829b1a7c34e8634825705fc30795090256082436f88430c7208440238252825704ac07d871523d904ae07d86b3029a204a07dc5f3107604ac07d817f0a1e0d0c4f0450f83ae3cd488e8ad30a1e08fa4f0cb350cd2519a2f9c5f30d0219a441d812b02fe2d041f1945f19421a04334859b13c12d060bf812b107617cc33486810d3233f465085930c7a334c0ec81cb0aca225c288483b82fe04ac41d8b41168e19a4340875517012d1e0bf80fb025620ec5a08b470cde1d545c24b478eaa2f8241dc83b0be61a043348b41195d20ee2f98b410cd21a0441d45f396820c5c07d85f2968304aca2f817e966b2f843378b84928b169c9e989448ce317cc33486810fb917ce38f85f30cde19c2573c60f04121b7ca84928110874c6c0ec802a825703ec336812b108605fa554c59f2be904ae07d812b0cd92a8e09785fc825705fc3078719154618dc0e7830303be13ec554868102552aa61ab80fb12f2166455d4aa381f62a7e1a9946895272a8c2cd896c942f165c4b549678c2618543f0467186a62f82336c9670e3e19b454f867119cd259e34386810cde2b9a3aec75d12cd1a76ac5869c902751dc3438681142e2aea34ec60f07d227220a6c17f2502183c31a805307be053427b88dc829b05fc30786352502014c1ef88bf0e3200ac409833e81f705fc07d869d029a0b0e161958b279e248644b85b38eca56a20a6c14d0da10d0e161931b112e562c55442c380320fa449085b2829b05fc34e958b01f6134426b84cf15264c6cac28ad3112e22fc0158b35068618cc161966901820dfc0a6876502010b0e0bf80fb0d3a2a4c2688ad32b16561498d889700560b0cad44b2d8b1e166c68942c3899e09fc26b80f7165a50c41bf427f84fe0b0c3694343a636562cac2802b117e225c31b8e290dca0dfc4a095a901ee0d0a59ad58b2b0a22fc26784d70c6a1b9419e8b2d92820dfa554c60f11b92a4e07d84d102fe1a744218aa9165a166c549867119412cb64b4867113c126765ba859b13252486ac586350dd61b944ce4843ab161c6467e92810c1e014c421469d8da205fc07d869d28be3fb459689210da52cc626f866f2cc92486267817f15a6423412588ed124218d411a8b2a965b1b4c368817f0d3a0b9c177863d01f63fb4ac3804715a608d42678b239656030234ec0fb1fda2c8c0bf8cfd0c1e1a741dc92fc9657065409a4aa98d0e19bc4ba859b15512c8e26f86870cde59944ba4b138aa2151c6864b0fa1221a8a584d43d04250e461c883389607540419c4a0f9aa2152c69d444d889a0cfa4ffca0f13fd2b4e98d830303ae447431b83290c261f84ad848b58e365662117c139027601cc98f40fb845e05fc07d8755102f0d4c5c8480d877218d23aac30311991a7631a8f390c6d142e28586f0845f03ec117837d202508be117952f0d0e19bcb3b4691a92645b2242c6ed090916ce31e863707d222ca242c6e511f90ece01588b3064b0f7c31a42ab9142184c1b842478c7a0f7c45a40fb8e3e05fc19286990ad6205c1ef83e7117e0ecc98d802b055603ec09d813900e6091c98f8645020103ee155848522461b640bf881707ce0f7c1d982ab0d3222fc466932501f611fc2c289fc890b1c7c0bf869907660c942b5813d090a1b643aa9582890b0ecc0bf82ab0e3e0c9434c856b102e0f9c1ef813d045e53b4b1d88bf119a4c9407d8ca708fe1eb42f085850306560c242869d08fe161438f8ca70ad61a4483883a92139121687083530b650aae0bf881707ce0f7c1d9931b005622fc466871f064a1a642b5822f0c6e1b94ac086bb15a6092471486990db21c7c653856b090a20341558ea5160619bc57c4b03968e164459c4ad384ae04f43aac2ef0ea90ece0bf881707be0f9c11783250e3e1a642b588bf16062b0c1d9811311410ece561869907664f3c584813d14ba2b4a584c90704260ce41bd9500960718dc3758ad78dca0e22569d1230db12b0e09d8091027123f619f833d1026552240bc71f064a05fc34c856b0c7a18d437686e5102e4e0ca3f88b30d7608140f3813d067a04ec8ef81830bc2123a40bc22f02fe1b5631a86e50dda1bac1c44699ab160f8c40b86350c2a1d92192c17f064a156c053432582fe08bc19280670c6a0f7c1f38699263623f43e94699917e1a640bf40678c26019a192c17f045e1c7c19283df07ce22fc36a931b296a00ac1028f2509ee23f4a85818b1583178436848fda2321b4236ac17f064a0f7c1f388bf045e1a66aa5881329690c9638d822f02fe1c7c31e86350dd61bb43098325296a0cf410282452a72542c0c586d50bc3135426680c0864b05fc31a86ed0c7a06a4aa5822f845e1c7c0bf8cfd2502)) (q (ReplayFast.packedGroup 6 0xb8c12743738dde0dcc57d43f3a44e01441f946fb817a28b210ad5df1246085437d888d1fda2bda3b9c3ef0a2d1bee50f82150d6604742f589af287605fc3b987231126211c1a6888f0df61cfe37784f109de22e419446fb8a2a53045ad83cd2b560ca210ac923042a05fc39f86fb0f6e239c39188930fd20de4a6985991315239e51794d28f6f22341bc86fb02fe1edc39188930fd2262c2ca8c468f6f04742a086dd14251cfe10a817f0e3e0de42f588e70e7e47bc41f94d30b16154c61e8c4f0e46558479188930282316c6f387b7191d239e2f588e6945f151c59a49cf939e308a502cd550b3228d2473cc470b22534a30cc6192785085649182148a172c346638547196d0b1e27988e6842b0b1c38f883f0a160852428cd4b0b2a281210ac379145e05fc58a8851042a22341a68b46842b05fc3b98723112243fc1a68bf7188a08546174b158a9a154c5b1943a961b15342a98d3a945f1dcc5178e87161a22341a68c272cb6317a586c17f0e4622643ac834d1896518c58c4a2f8a9a154ca1d888d1a751fb66e285911acd142e38f883f058e05fc5b083791486142c3f6834d168e21469a68fab05b22c323f6c37902fe3a1c517834d10a2317a285ca4306f2154c51786f5069a142c5f78b1118420e143f64a2f94860d34613485197f62c642c5825f188221449ae493facae16242c78a2e858f1c4458a8b7116ea0ad410482c7127d2dee2a6855324ba27ec2c78d2c96eb2c54181871104120cec1c981eb0d762dd44fe93f50ec22434104893f117249bc0154b75962a047479a81c9121a225c49f4b71962a2dae181820929692c561bc8b14943316242ca8a18962b1c4458a888d069a49744d8c9b10b32162c4da49b19832163c4d84b63869a223460b4b1596c60d3450f80632876047458a8f89079a223c5ac8c73185616544d94b15823a05fca1188fd16b22c5463f82d90e1606dc5b4c32916cf1bbca608b5a946728cc6d849b99372163c61c4b638e2247b45b0c5eb143d2c564bf859516292d6e18387e1031e23125accc450b2a26f25abc38526992d1e4de8599184111be2378d1c95a7080c5694a119af216545084a338b2a28ca5a0c9cb0b2a320a59dc71109f5290e08e91b28c07171430149cf9ac635ac59d80a518ed262e4df8a4313164b144e74b35869a30c24f7c9ef0b363232569c27103692b3e2c78cfa954f26c42a389b2944f2a9c2c88599144d2a9e6a4859514052a76567966515391576553855d132d2a9e2cc8b8a93e72a9c502859713e52a9e2cc859b1a051f563ea8ad2945725cc2cd8aa69427284c515858f1b31284e2a585951425281e59a8a070b2a353259ac5910b3228aa37dc6f90df630c2569cd050b36281a331c66315a515ce6b78572941f283c2a88d80966305442c24ad397ea316210bc21704a927b62ea8832938b27b45694687a80627122d2c6f70d0d048e09185a51af52bde1a6866e95a733fc5004acfacca280a520ca410b323582559d1770c792a4eb358597182a0e0c63649af869a23f64d7859511f92a065408a0b0b2e27e2540c5990b36342250fc34d0c7318e460d8595136125ae2ca859312d527b62cc89ec942f166c99549af935e164c4db483b82ba07a233dc35315ed19be3378c0d0b3626c2337c5990b2e26ba334ca930b32285a287c83b2cde2aca0bfc50f0cde05fc1a686688cdf1a04287866f02fe003c1a68c548a1f003c33d850e8d0f1be437d8c2c8cf719ec50f8acf2b161a1c0eb9585263623143f083288d0f19bc343817f001e2a0233dc66f02fe19ec5988a9d140519ee337867b0d0e287c0bf8fed15062b4cac8931b07660c244664ad3907651f2567c66f0cf605fc007834d18990e9e2dd83a695030d345404a1f959e287a334c00f180e19a46044acf8cde05fc0078a9f86a60d345b3417f82fe287e007850e93eb13c44504841908227d42c68a1e9083166c2c78d1486e716fc1b9417f801e1a1c340817f108219ec62795df153d1cfe92d8c6286e70dcc39f4a9f8d0205fc38f800f0911210600788409087171c1d3417f82fe003c421800d2c52296a542cdf5255a38fc2198e4a94ef156c27580b713c31d948a04995932a16344cd46718b36163c607417f908627840bf958b19fa0fa493f860f2a5a003c940867119f92786421817f0c1e564c9408687001e0dfc0eb834d12ca166c53b48fd8b363042421c17f1086278447e49ef943216344f749e18cf61a1c35a888d1fda2a9c2c68ace91fb003c33d88b5869a223e4dc85951885210e007867b16c921061a68a848fab16642cb89f482ff05fc94087d5001e1c7c5ae81d711f21a1ca5d483b8b3216444b847d582fe4a043ea81d70e3e003c2cc877c8fab1c7c0078599069a03ca3d0c59104511d561a98b5e8ce31b4c3d086d125c6196231cc5992839053e27c814f0b0914ee2a685531a6105fe0bf834d001e0aaa287c71f107d142e602855318391136474888e855730742cc89b882ff003c0a6c71f0cf620fa095c8e90cad03ee0d18212801f05fc095800f01f60aacac581d90396225c38a8843117e0532155c12b02fe4a043aa844d01f505363b286f1067a0404319850a8257003c0bf812b029a0aac18181cf03be225c767866c8a173e241cd839302b1033e10887150b72159406744858c66142a095c17f2502121431b400f801e) (q (ReplayFast.packedGroup 6 0x2d1eb0a86171fba1e1206ac8cb01a92cb60138a84962b02ec05782f4962338dc211908495b702ec5524acf85ea59024bfc97f1aad2b3637689f911892aae3b0802a954f1abc6dc4aa584fa1a8a542c4672bdd2a0e6b48a798b32292250dc9c50faa2a74ae28a808d2f53aca29869693f3117c353499f9a9e16022d0c80b29562142091c1231b4a16846c44767824636fa36dd0e70443366c11087670b42364227acdc70b2235a2221c55710d20ee44cf4441946e163c6cf443d95a2163c4bd4437943611042218437087a390a21ad53b24ca4afc3b64083a0e63e74828909f1e12020c769416182c227e421184352105058683d8e2f085241e20afc61709e9000636d8def0846057c0008a7902c23b7227acfe109ea00aa53ccee508463b9a521c6172a590a2670e8e2d051238aa50dc441143610e42188e589437391c21f90b4941b121c23e881e8973283425c84bf1555283656d84bb154911062208a0d086610d472e4a0d9cae10ec86d44bd99e6329425e8cd8940302cc0e049f99c62107471a49a9948a163c6d34945935225124f8d2ed13d7043c3514441a17242cc2208e4493d301441f849bb9982362c9a58d648d2b29142cc8d648a7b1a5429e84231375270e01e913b05911e763ce9196935333ac4d4481f950a207a4dfc66b0cee2a0a34ace531c561a54730476da4ca1db24decac907fe2ba24ddd0d321821a5482149b9936619dc6c28d9f0b5a37724d9cd8d1b5216b46f546ab8d5a0fda092c6ad0d563622088c125022126a69bb8cf4932b097c59e40ab8b3202aa4bfc599146d04466be8dc90b5a0442092cd73024a04424b6cd5b2b8a359a4a2cce519e1243e2a985470b16332c66184a98e36157c254440f8a8e154c2a08597081e251464c45258a4a243c4ca897f135225b49b5858f13f126a6685858f13d507360e692c6932f13440ed8600932b16342cd8a23141a4dac50d497f965a27c24b6cd1919364dac68941cd87c640c49dc804b0016073404780b301be11c48a84965959e27a249dca0b0b1e35123a5c9950b361d2a487c6f902e2163c2c689ea91f723ec4cd858b132d23ee2cc9436911326a42cc8bac888f25bc2c5896c87270e4c223482f908e21944179222900324ec69f858f14010bee2dc82b511ee230c17d80c08ff713b458a83bb0b091ee6552859b12e1113e2ce8801089d1e964b8858f15991d561858761117d0efe775832d91d22372155c0631711017e196834d00be26f41558b470b1e1ad461d432d869a017c5ac42ab80be539211fc3a90d99087e2dd85a709e62dfa02fc23f043e017c1a6871f119a1df42cc87a4847f087c1a6871f0ea9087e02f87fb069a087c4fa86b50ce1087e3fd805f0aca0d3438f823f01e6166c3d8417f8aca0cb447d405f8ff60d3410f83bf05561fec10f88890abe47bc1a683bf02fe19bc4d887b90b4e1124487837d00be16644df897f05b247cc2828faa80bf0d343fd821f077e22241ab91ef06fa243c37a837900bd243e6138599138522261a687fb043e0efc155834d0ff6087c1df817f17060d5c444890f06f2017c2cc8aa713862594062917b042a1ac44dd405f869a1fec10f83bf1622309c53c8bef042a097c1c2805f183d243e1be821e911326c4337837306fa243c4d98329036e2224a5549b3a4ba1b9c57d83790b45243e2df80d12722502c2a084b300c61c8cb2d889918462c443ac90f2877f159435a8a43023a145c1e689b9121e28d4614858f1365087e5b287fb069a1c7c10f83bf0eab2d742cc80f2877f1c7c43480f30b1e0efc9d1421f8ff60d3438f87550df2087c38f856516c603ca5c2d1df011e134c30247fb869a1c7c4d787fb0c7227d45c549b7936e163c61b488fa58e3d0408a811b11651fee1a6871f17221fec5c293228ff70d3431c8b91135e0d340bf85eb023a2e0c536888f295619f43fd4b9385a61c2a5c8c34d171f1c7c5c5c2290b2a03ca5c2c5eb17fd2e0e37c871f0f4e08542d24017802e0ca2514c3a90521214642885910b3228a24fac11d13e92e0696383e3039a0774005421f843e2d72133c55b04cd087eb2d821e96ff4f4c9ce42ed85da1b5a59dc60f16752de618483070c760f7c1f3802a944b364c2c78a2493ab27542a9854d173927565bc854716ed08fe5b0823f2c4a2dc41f1917909da275428b4b7d98ce153463744798e3e27ec2a68478963334dc2a68cb293ab2c649dc453b8a762752018c03113492dd647686d696e307344ec962496c30f8cb12947b13b12056ac58920826f159428b8b61102a04da5b1c21f146a0f34475858f27452d862b2813a96b7182c8ca48cd919a075c59ac6ed0c6d27d61f1896714da27d428a4b19a3be477409e48a1864a22841234b1589da50bc9754b0d87c2231254fcb3f006a3582162c4bf1045086616282188ce319c4af449679e82259c963467d8dde2d6a033c60f00cd199e33e86668edf1be43b743738dd20dca404c4d1091d171e2e388088e5f00cc39743258c260c92536c4ef298108760d29512807300e410e42bb80360aea51ac54d18e528be54f95be93ff0c0caa540ad8e0602b23a5c58f171d15464ff85510a9627ea18ac3150e95222638f8889069a154c2a68c16945b42ec86784231cbd284e8448e3b084641fa4c5c7170dda576446248e7944211ac05e88bb14d908561be82148f6f) (ReplayFast.packedGroup 6 0xb1c92f4207814a047419486ef2b51005e08e801682bf1cfc28a40e7840e079c591403986f2457407380c500720c840e481d502be1e1419382210f0a118421cc76701550c1621c841f1c61088641f83870f5e0e7c1f58433094e1374929816d81ca04d201cc0a50c2e0df401c83290d4205b4182845b00e204d40ca819708a105b61bc837d0c2e00e419486e90d42039c06280a522ba1a4c1cf821b07d619bc1eb822102da5942110c221107d0f5e30b91070d45088630b86e90d4208843d7865a8443015c3a29561044105b618483070c7e40244c5801d02da09f405880bf09ba1e5c234416d9fca40d41eb8821012a415201cc0e7018a0de4052915d107e185c1cf837d070e177c23981f913d2044c08c802b0e6e080c394824d23ba04b409891f9091e12344a888c3141205b402b87af0ef2107c7f28ebd201200e482a47799f720ebc82b45df818a457457b849c87af2f2c4399034844327141eb83d912c9039e0eb8e28818b2234052c379073e0df407381b7064e07240eb81d5018a0884052915d0ef20e1c40588af13fa177c3b083f1210122be1c38639140e216c5138705137e0f644b64779912e529a052c22100be01641be80e703ae08841bc81c900be031419081d5064e06dc536800b112e0f3453b8915028202943f587ef109222bc1288b41142231446ee87791b69029602f8acf0b2a2d246428dcb189202946e14acf948a27444c6956d1495094612886308cc7017ca244427990e097c5a54221818a039c19081d503ae0df41bc8221084e198c2018a9987e21b940fc46638cc6216a3c6d1f924c6453a331c38716b20e7c21992630ae747e44fe442786f20df407381c9018a08840ea81d7064e06dc5368897001622e428983cd084e159c44b8513073e00142ad814f0bb6428c5c4893e829f1184788814f2ace2a62213c5410ace198a110c32103aa07248ae815f0c2e1a8423089fd0bb61ebc1bc81d7107e0c840ea81c9064e06dc1cf800b112e0f3423f85130de21504379878d084e088449f81fb0ae5109e84b9087084e428a3c6c78d03f63c82062d3f506f2039c0eb8acf064e07240ea8b79018a225c289805f073e159c40d4b7980be4574a204acf81ce075c0ea81c9064e1bec54fc00b27e91bee1f795eb11962f12073c6fb01ce0ca43768b79153e039c19486fb16ce2b3c374837900be0e7c1c3872710352c9e247848d01a603944724acf80be457402c4a9f8df6039c1948b670dda2ec435044518182557412b40e786f20e7c0738b27023a2eb402f84511062329c2b584051e424282228c379023a1bec22889e90ec227f2228c6fb06fa11448ee8073091e4f04246445186f2039c593811d06fa0e1c1cf8451159e216a228c37901ce04745d6837d070e046437d839f24c612342538451153e4e1c09e4a9f825e177c54f4bad823a1bec1bc837d022604640878bad23ba01ccae581f900564c6c4f44bad8df6039c1bc837d164e047408c8113175a043c126955d154a1ca4890813d005227a4418856a964f42bc08e8bd5023a0de41be80e716b238a45934bb188c227f25d6c78b13d52c9e07386fb06f20e7c1be883f000a0e1c0898119021e2c9c5d6825714261a84075806c823f3c8440d40e78df60de41be915d023e04745ea92810c2e039c593d1dd00e6572c0fc89e881cf15ac5938bb1027a039c12b4b27962a095a08fd15d06461bec1be811f164e2f5602f8058964f1c5c94082b30232057c39b82030e5209348ee8073091e123406988e48e53513c17a80eb091d1bee37d8bd106521ba4394856727e92b3e0b08419082e02fc0598029159d1bee5ea8b6286db0db459386fb262d2f565e8832906120c1c37686e90dde0de41be86a117aa4fd428a88cb008e086441cc7af107103160628d210b2a2fc25eacbd106521bbc89e93f4823f0c8ca96811f022e23a25e8c11d27e92d6623e8b59078a1a825e6c03d227652625e5d0351fca0a3475e4bb79b5a162c6b64b898222048cae28572954f429c845842f1c7924e66b28d5f0d6235b2214d08b213610a471e47ed8c12192449c862a8bbf2a4c2c885df1b762a9c3f649959aca265463c4a93976e4dcc9bc46439aa635643578d548c83190c320900a88672e2454990790866420a5c4d0891712426204dc1d701352f1e30e81f983f227e25e2c61d0d41198e331878d1e4218c4882946e977f136c8e18bbd80e604fa5dcc0e508692ede6b5935b1acd26c6039819702791d9e1a689b08247048c3b34bb39f9e0ebc83947fd8ffa43345d990b5084a42b2401cfd3075e41da3fec7fd100642cc21390aa976710c420f90c4976315ac6974bad9c7642642149088974338e48438429212d2a7e7e183af20c128267de83af20b5206e002881a939f15ac65385db044242721eacba107aa355a4b6c96d232e211442391d510f6273cb1b8a9e92db25b46b14387818a16641c340ab8156350c2c78a08974f157c29b42519f6209421c3d66b070a0e1c5f7421984ae08641294ba589f257ba1eac3d507b2348a5d0c3d707b2341a25ed0e909792e5e2cf940506c12e4681c905f05163b0a331c78d0cc63c825c4c41d20fd2a4e213842120f5085e05d8b15042d19be54983870cdd2e0e84a8e37085242125bfc2df14412d8e02f9440959b163c68b4305860a23140fc8acc96b3105423e80bf14d1)))) (q (q (ReplayFast.packedGroup 6 0x1694a1d83cd0cfa22d419481b703f50aee27680170e22185c4ef8309107257ba158c6d30da2556c014910c855b22ec2d195f727210a064c1858b130909762df83a51102125ca0f414184b2050419a422185be58ba10cc47d106655147dd8e32838b043c4ef41c39abe05ce2cc8a3e82c307040588a688247167c33f404d8b16288a024cd0f0b2e34e2023c43f085a437c88c90d280670db43d94017919a005c019894f008e0df409191dd00e201cc0c98451002e00cc4a7837d008e048c8ee807100e6064c024804d0e3a0584369807106fa0de4173817306521bbc415419389a2123c7c781c082e70c8c0898131025a17fc08787f10d41048e00b8033129e01240268379008e0e1c41f839f00d605cc7f683ea80d73a54368404d80920de41be8017008e00cc4a78387107e0e7c02b855f009a0fac035807308a22d6421984cf0da60b9c45888e50d4901ae1f5883f02e610dc369819309ae0b9c02d404d8abe1344a0385c316e901261bc8017008e00cc4a7837d168e3fb42284033808e216c00b804d0e4e1ba4019832902c20de400b804d0e4e1ba4019832906fa0124a4b81d522ba20c402390af070e1cac1cf821b0da60b9c177824523e2070c03594ed07e20eec3b0848b0ac21784553816b038a086432081228433421c2178e38838b422481c8e3b1d86404425182b708a501ae035817283870fac0b992990da1012600b804d0e4e1ba4019832906f21b94b34914b0d4500ce1bc837d009a457402390af070e005c395839f062e086c1938119025e04c499e821904a6023c014819b05761e2c40380330092216a026c04717aa0de41be8017008e070c08f8387107e07141cf8b4716b208840e481d5064205bc2199263091a117c0158161009a15ac27b81350202241c46b422186521bb4183830903f21a84015845b00e22b6c47685ed0499070e466804717aa011c1bc81c306fa477408c8323038a05bc2b941c3864e08840e1931b0431070e110837906fa011c1c3811902260c8c1cf883f17aa2d640b7804d038615aa110c37906fa011c19383870232044c19181c5073e2d1c129805f04062aac22689ce838b011c9fa41c3821e2c7c0b9c0491425011e446804681ab159c3954047823a011c00b80d516ce058419440d5802e0474023815f14da0df439f8b67065222e4a2d81350b0e0404a39931e808f047408f914106fa0de40b992952bd61cfc44685130ace2d8c5a3871d106a1bb406a86a10386011c09a41c383321e5420092eb029105ce08e815e82c3448c369411f83ae0582078c329060e0862024c0491c5e10bc83c40498876108471840339c763f047f790390e5e00cc8d380490ebd0316404849c814b238408786a08073557417a4017802e253c0524017907e0de401c801703ae031408f872b06f200e400b81d7014a03142b4811e818b031400b832103aa075c1938039014a0de41be8b5902de03c40b9872a809b01341828b1082e70de400b837d00722d640eb81d5064203140b780a5064e15a4078c39f070e00140788efa82df100c54c83ea81e34224219907f1426498c20f81e704963b0c84f901120be01dc06481330bea0ac47e08f47214603c4291816f0941047e02f839f023d03160528017064e07240ea88972b51005e052894f002d013683c8e2f085a41f200bc039014a0de41cf8017009a017c790881b018a058659a832881cf0fa458640c5880a3fc41be8379062e086c028888d01ce031409891192142422c21590a681cf206c31184051c7a00cc073909302c21b0c88c8ec52116126c2168695214217d42fd90a51f8605cc39784530ebe0ab43d482810386071412e903a82c310a41dc841514020fb2073c47d135610a2026ce290099031609685de809b031401c837d06f20fac0268329178e27a2062c039009a010e08e8328802f00e41bc839f002e010c02f84051e42420440d863b0dda184c19480c52116567424e40c58846107c71e81312141010e00b803906fa0de404d8005009a0ca45ac8042809b0df41bc86ed060e2a94aae85ed049d010e1cf838720fe4224509841f0262427a01cd15d107e00e402f915d06f2010c0eb81d5018a1144026816107e101361be915d0072010c062845103aa00b40218379014a457401c81d7018a081c1cf805f1e4201342538321064e0b1c11087af09a6039c32c42c78e2e46bc5d3420780be02aa026c43327a6451c3d7848f0b7646b43004043814a45741bc803900be3c841cf9281040e010c02682c707d60de44f481618ec202aa026c3eb13560eec02689e907e20ca400c80470dde1ba409a840102c21ebc09d85f7174216044d989b913521104b2a8bb682c3157c3cb85348087457410383790072017c0218161058f0ca437783092bde02aa0b0c043040e00e402f915d06fa058408c9263091a12720b0c4870939010e8ae82070072017c1be816123ba010c19482c7094e039426e80710cb62312163c05f091e1272021c161040e02948ae83790072017c1918043025a177c25380e50226137416387af01561d8401582030cb1177e098860482c302948ae820706f200e402f8f21073e177c194830902c2591c02a88c508a2196e22e80aa82c305848a387970f5d177e103915d06f200e402f837d0646044c08c88e908a202ac3b0802b040606d4aaf824c88a3017c24e42c78e2e) (q (ReplayFast.packedGroup 6 0x3cd438a873d04220de4181890d023a044c4f58273220e57ec9af8029296a044427e422f845e063436b86e52ab61a8a0f9c0170da207240f9824107da063411786e5178a0ac435143ed89a2133414686a30dca1cf4b1a873a851b3fa48aa80bb050717743a0424190fe09042338bc4848321bc36888b9022621d42e98bbe83e71b440f98241031a08bc3728bc50d46118c7f480bb092645543a0424189a215aa117c18d221a1f620f9c86f0ad5044643a84650baa23b40f980c0809b04c41294039807204442a0824080730b1c4918038807b1d84310923e80730de4163890d0222150418180390e36055c1cc82010fa600f40154039858e003c08880390876013440086a9045e06dc660850b07da58dc1c289c6845f0b1c0078111007210ec02689fd121a15041818f3500260a0c660850b045e2e1414683ed9632151c2a98cc2851b1ab480090531daa0a34140422f8a16330404b8d4107d608bc3569001217e414c76a8431051a11ec590422f8d522a044e389f3070a1aaa026c039082a07240db843b058e0fb4354890d022213e411788b90ec20134af784491982142c29d800f0f3a103c9b9422f836e150400783030226040409d822f0a76330428581e706720e04b1b890f16311056163843b07da00e4486811106063cd40898415002708041278b152abe480c00981b4882b13e401595ef0ec2112429d800f150227cc54e87d523e64ff48c6850510ca0e1443d841488770b1c1818715066a0b1c08885410e2a0e644868303001e00ac913803d0876126c19f443b858e1c5418181110a820e64486802b007a489c08b8f350e7a0e6c21d84a10486587221dc73b0b920304031807308690e66181811308760ca208bc715073247a201cc3790071013650786870aa243dc40882d92ba2166c5898d00807301341938038809b00e40e481b709ba0b1c486811702221504291810f117207e44e3804d070a286a01cc2c7121a3cd4089810f0ac22a941008253049e01cc01c4561840a557412744dd858e04442a084dd064e07244868523039213e454288b88a4710ec09d86e503ce2a9419c84f785961a8a26ec2c7022e0fb448681110a820c0c79a8113021e113437395ef08c21194233802b040206d413c84a1098a170447744a18e3e329a226c4fb066b080419f411782220b1c38f890d022e0cd40e483270899126e2a081e70eda018a226c7150a820c0c139843b8d76079c09d4335921a1c541818f3502260cd40ab820104e50cd638a810f04e61bc4014913284e7043c01591af0d41045e2228751194d04461638303066a044438c82150c2e1bc408e873e82230de41638335022e11340e481d504e6029400785eb111a0442052c8970606047400580a50202056405d81872b022a92139c44d039206dc1638335022e003c181849b09421bcc38d872311262244423886521fe047435a8f89079a18c421d8b41146637f45ab827289370cd4276844d03aa072408b82c706062cb43f0849b08c23c4435086e5067e0cf4102957889371bec005414f89da2cb401585eb111a053caf541118d521c8c44890ff127e287463f8dfd16ae044208bc379058e0cd408b844d0392075424d44a38e7e002c37891571069128627689df092e4f94b16449b8e2a0c0c08e8453092f277c7c4915711c511f6181832903aa0724229445b8e2a0c0c27684612c5a0db41944117822e11340ea81c9058e0cd4181811d08a71c5444b800b11c6040419e839b02b1045e22682c70e2a0cd418181d5038a045c0af84ed165a0db41f7444d858e24bc19a443b9ba2376c6448b4d04ca375a219c7232956224c423894d1b42162c6ad442f8c0e1a82215c1ed083f1824325433586f20b1c18182a9066a107c163800f13fa271c1408d41009a0b6490383851132227445287590ffe167c87983b109663bba20fc335058e003c1f686a90e46224c448884721fe107c3ea8a05085635ac6ae8c77070a37f4806859f0cfe2a4a215c599147a3a5c1ec89e2883f1aa4391889121fe22643ac841f08561664321948b166d10ae51c84331395107e3548723112243fc44c8759112610ac2cc8415085e53f46fe841f02462a72217c84714822a0459f8e97083e43cc1e684b3229d105620a8c7b085231d2215c6a90e46224487f88990eb2224c215842f08672d5ca7e8dfd153a048c51d442f90ca211c5208a81131e3a5c8798265079a12cc8a78a46885710544e989cd08531abca454335858e0c0c38a833504120854a5a84238c2e594219ac423066a27f4163800f248e1c8c0b8858f0b16280a211c33513fa0b1c486800f060622643ac85b90e2a0a046a090f323de1e6c39d83990b92526403184030ec6108603980c0866b0b1c22282c7001e0cd49fa880b140e289c42893ed0dee2254b2e889908920f343ac917510450cd6163890d001e4fd44058a2727da224c42383351d2d013649d85990099107e549948b16362ce4a7e8b3e882b26042cc8b1a87db3d7c0ab82052af24eac47f43b9896620ba140c2810b32163c599436d88c20724350890d09f25604afd81f6866b0f343c643238b3e4f8a163c2c7111a0b1c3b3801700be097457b430986e6034492e8329060b1b9c2d18afa858f0b1c50f41418fe6050487842c780be0de400b89af058e19d452189610cf90b1e4d7871f023a17ac0af8a6d107e) (ReplayFast.packedGroup 6 0x47bc02c85eb0283064c0a08572832711bc07889f5023a057c0c9887f16ce0ca40e49497092e1b44266847f13da20cc2f088ed0e7210541674193807251240a0c46f01e2134444688cd028216fc1b9939108f60ca40cb81d5235a064a0a0c4d1028211ec2e585c916e9050644681f30282583440491dd0612007493d8134861344d4238940b017e0b520a0c8cd111a13440a083bb091647742c3813482830fc425881d5226a515419440f186fa03c401c8141088a0c24207c11d00b10c260788141088a0c0c01c8f6f00b23cd40e48715060611bc22d8496828300e40a0811d0155085e0b8863a828300e4078847d015503c6078832701e206dc1ba85d908de00e40a0805904ba07fe0ff81c3042e166451b8a49131a103ca518a44842f2cf46ab8d691aca0b64330870a83ff27442cc8c78828300e423786b51f12018c00283cd057a07fc3188845108e475443d81410b2a2924a31898c828305046e341ff946e16546da40f186ea03c4089811908de17c43b0803900b20c242df8131025e18040158217118607fc12941419b7a2d2462480350282370a1bac0390b4a02aa078c329060e1ba41ba80f1049e01cc2d145a5911a16922f8c11d16d11766237803903ae27d408f85d900b217b60898119061216fc09788b30c0218ec23f962d0bbf0f4c74485828bb311bc4fa85d7807202aa2d2c0392891168e049873c8b030f9c31d4573807201622a9c877048509ce30f82728aa31b940da453f967a162c5a240bdac5a11aca4280bd1176160227bc6e50dce13dc12044dd802e3cd40ea81c90606055c10284dd1e4914961ff87ec8a4734e46af83ff1969142e691859b146d14166f48385192111e6459863688df11bc00b8925007211e424e43ab87aa0eaa23cc03908f1137ea8095790fa20e8a251d3531bb9128610082051549090e121873c855b16fc15685810dce4972249c7150b725a0447680c109ae03b2213c4271ba900ce27680331f1111e6446944088df11e423793f488f311bc01c95af093907ce1be845703e60ca2237c88d1e6200e4a2044638cca36f2226c62f1f6218246ef437586ea1cf2158c627031a0ac4219c6e50d45103e51f8661146d00f637386e5007a1454af5929511961a82201c6e715f50e762e5839c878b09f48aa80bb017e1ddc3a1403d803a1b9401e881d0d460b1c3a043998d461a9430e8468858f4554165839d00521b2201cc37d00710a0623186a084871eac39d4039919a00e210ac007050101460289503066a124a0b8d22725a500f6aea86a0807300e401e82150d66005c38c82092b9900f61bc81710bd600f2088c2ef038100f60b88111058e055c1008205007a0f1479a80e38226090a01ec2c706060444071817102ae080401e890d0e3600e42eb85d924be100c10285e1090d05c60b8888d058e05c407180390203047479a81c914da243418188971172040436884d5263e04d412586d282e300e407182c70e3e05c42a08ca71e5a065c486808f032505c601c80e3058e24340b880dd81ba064c177868a81bb023c06e868a848b4e442384171858e24340718111001e0c0c0b886a90e461684449885113fa202c0db88650c163cd40898aab04024a2c37386e52c5a53bc0da41718e3e15ac48683030e2a0e644fe8761066a00aa071c0e30bd605c416380e30a82243408e851309de1dca0b8c1710d520b1c071811d1e6a06dc088800f111a346ca55846e82e30b1c07181110606047479a87150392243425140e3858e0914088817101c60f160e48f5f02ae08140f39501026a29ec1214245858e003c08880e3036e05c49fa86a9048a14ec2858cc1232e211454e840f21fe1ac49b18b7c848b0b1c007811101c605c49fa803908f21414224832703aa072420a8245078a1b9c125857f0db244b43d68bb2878b0914373857f0b820ce409a813b0bf6098a122c6bb174905c616381710072038c2eb84a102ae079c1228327026a1a4436c417180c60b1c38a871f02e22dec6534171858e0444071800f078a06dc9fa84330df21bdc0b8858b1a6510ce2198800878b11149fa40e381c60b1c79a8111089a1c6c53d928b04020814121c71b060624347af95790f6a090c01583c50a7d113608880e3058e003c9fa844d08f3148ca7c84df0aa6163c23c45238d5227cc29293350e45113622684df0aa615344fd859b19f111361638f350226243407183030222141422495ef0dce1bac226450593e6271454e93311501137627c824081c70b1c07185d727ea12862e2855f2a1d0fce21a806281c70b1c1818715067e0b1c79a8113121a0c0c01c933d0e2a0fcc108871f04022f3403180e30b725a0406040e38da609242b580e30d2204f224dc5f106710446163811103aa00e420a849b13d61a8c37286ba893700e4088837908773fd43694415848a1b4a088c2c71e6a0c0c1bc81110072243408e8113082a10ec24d84d113f9126e36b944f02de123a249c10f03f200aa21dc11106f20b1c1818f35121a04740898415087600a430f8493221a1a82249c6a12baa124a21dc379058e3cd44868113087627aa249d3f508f72a8c300443ba20e10c68aa8338882b043c22686e72c5a119c0158201036a09e419c8241a75655e42c0411180720b1c181871504221cf439d839b022207240ea86d104e6229c2f095eb064e2a7a088c039058e))) (q (ReplayFast.packedGroup 6 0x3a541f583d5145a3d343fa90ac815f004404a80d10122004c05780ea81a30344182925c81d71a0c17985bf025e04c441f82ad272209743b08e9500be27a43d38a2d02ee3cf411e8752815f1ad404ac011064e0254008811d1fda0ac422840958022047410380110232044c08e801305e627acaf38e8d002d02460088091064e17b408e84388123004408e845100220c9c714403d8b1225ba01ccc8b13a206b46354017888e163c2cc8ab080230ca401e8011002e287c02c4017802606bc00b8039050613b47c4945b2bdd00e60099311036e0204140805f08da1df411180950879005e0098a75035e4c440db8683007220fc20b801709da57bc230805f03fe057c14880a5172605ba00bc01706ae512201cc013010200e45b140818026053a01cc2f3035e4c4400b8e1f008a27c200bc77d0b2a1e92008c329007a004401c8bd50c22005c7bc82be8073004419481cf007a004c98881b713ea40c4a0484170072017ca4b82cf01020244276883305b61b4436980eb14a5024602f8223012a1df201cc6110d4659a413e4011807a0ca40db8013007227d4048822f015e3df427a82dd06962c5c62b8bf900223172057c34b1892162461f409180be3df44fe4039807a0ca400980390ad62b0a01cc039007a0ca436e8f89090a1bcc2a0801305e602441ab81f9058e164c69440918026024456e859315590246009866d0e4622643ac88f9069a12e452790f321d900e6194801303be00f417981b70072017c0ff81f9108100e678a957b206200e201ec329002602440d78a75007a02bc26881d524ba064c9c841d589a209bc06d83090aca26b2057c329012200f40098a75035e02bc2df886f059e177caf740af8652024401e801304de017c21e813703a900f60098a75262206dc179803d015e476412e805f03fe387c8ee93691efe134c24740af802604dc21c403d807a476422883a50b7e06bc350846524ba1b9c57d840102aa02bc4a9403d836e00f402f81ff069619c201ec03d15ee02aa048c32901223fb40098137073a0874009813703e2017c0ea421d9fda004ca04821d0b7e08b4437857f00be525c9c78081810225ea10ec01303e2017c21e41f1802604dc0ef86111e02087415d8741016255ac7bf85f902690246009832926220bcc0f8837106ea0c9470f91dd01223dfc05880af0166134c12280dc86eb0dc4009813706ea0e762df822d074a244c2bf437580be06dc420822305ba0d2c1288c5700222fe21b8c013026e184478a8371026e0d5c05541f1865206dc00981f100be07fe0ff8af083e3004c09b86111e2a07c41b8c25d122507c600981370ece07c21b6c75d15ba2b242a18abc85b71eb436842bf8c223c0478a82bb08ca0afa167d3db08d50b1e1a58c48857f02c426d956a85773fa49fb827c81032bb452b8a8f155a2a844de825f01023aba148cc8b17f231f41ff84c8851b2b742ca897a85071b4c3689555241203acaab82828503063437286a30d420b1c3a084af2baa177401480bb04f909be7f682b0812b017c169809504a20a4412f87c723aa43c49d28589189109461a58c5c845f2af42cc897a83e32b442c58abc83ab07541a5858b187d02566458bf9190231ac64881f10896020480280951d51088e7598a56807b56a401e85650dd614ac28b86a7252a0f120fcc4d9097a07e20ffcaed15d2295c5478753002107e616e906d03af1a14a7f41d5984a0d2c55e41c9835e27c20c9c4010805053ea5f8f8882832864512411f8dae47c47fa848f00a627aa00bc1cf0c223c0400b8281051900e678095d5043a1d0200bc22f07da1a8cab58fe880270de4009915d0026047c5b58017023e1d440a78039028201620a7c017023e00e48df80aa8283005c08f8039237e512208fc01322ba004c08f8923002d047e0098987007205041ba811d1f120f3401c837d119a047c009814f00662d9c19481b70d66057c1288845109e47543e782bd014a05bc962825f21d631820b7ca450b2a370a0afca371bb22d2c2138db5190e31440c882d90445053e1ba82bb0025050602c811f8026248c00980170072223405180aa8203585492591c504de0e72078c711238a0afc32b40e387ae1d1a009c0e3124a004a071c017250e004e1bc801281bb230c24540a5931a16545a4409b870a1f32009c0a50136004c01c88cd00b20df4237811901b9029604d846f002603c400b837d00723cd408f81d501ba016204dc01301e2005c237888d020101469b78cf680270144078801700261c6c9458201040a038c00b405180a2004c078803909ba02aa028c5eb0027026c193809b01e2014400b830306fa11bc052876102260464009802a814b175c08e809b80a203c400b837d00723cd40db81d703fe0144078801706fa3cd4a4b81d7036e00e4202815f079a00148299521084e1b1c2268845108e43fc43d83fd0e66167c282879d089215bc4198da31b5200d45a2405188de03c400b837d0606029408e80510226046408784a103f222e42b0816f0e52093a028c0f1014a0474237801706060df401c809b0c22014437382db01550296078801706fa11bc79a80a508c21a84372836c814b175c07880171e6a07540eb81c906fa057c0a780f1002e3cd40e481d506fa0292078c37d01e205040c9846e83e71c541b841938606045c38a873d07362b020a0c0390282) (q (ReplayFast.packedGroup 6 0xa52190c61711b90c4610886b70e7504065b7810080670c440198a5a862b09647df431186a61c7c0098a170f610c261a9834d16bd0c1e9d7841d25750c16304884910aa4e644a642dd8aca2dfc8ec42db8c12337a167d2070e960b3c44988eb0c12211c48242cf972a166c4d040338e3e00ca0b4c2b302d10ac630d82b08597009c40942c9802627fa163c0132ae10b0628c876e857f18744fc40b789de02da15dcf3100210acead7801083f307e494242b186222b4a156c1bf08110a863df93de852703dc3bd42918d5e403a141d4d726010a0627688eb0d3e1a72137c5bd08ca20ca132c35304a309442a6899c84a32e342cd8998842b010c10a881683d70d4c0f5421584a2010c2b282651c52085413a426580860944137826504eb0d4c3a542659c520992139d5350a2109961f4826508f109be31d86eb052509a63b28f8884cb054c3fd42518086090a122c6f90dee29fa121c3530ab908e62af813a845b14ac350422394c2151c531421784ca2bba10ad62f0dba23ac1dd88e680cf157c0334207952a153455741ffa69a4e2c51d41eba9861554a3641e586a62752070d67501c204e20ead1ff1175073655f8ab71516252455d41ad841a505a021c2690085067e268847a80871c7c0198967033100ce019849d0066025435a944080672bdc02186ef00260474ad480328333004c3be859902e1010e021849d00862bda0b8c3572975039e3de875280230de407386b30021043626a82988023004c008810d0bd60c0c38a8206827f08f41d78e10821b039c359837d00260434333819900221c540868013027e05c422284c7036e067c1b6835700b1067e02c8a270dee168209fc1ad0022039c0b8810d002606640d78715060608440cf86d3064e01148ad813e835b00440b8810d0026066438a8445098e15aa0ccc0110e2a0c0c0b885ab2932043410881f30506088c927819903a9067e13988750d4215dc3784171833e004438a8303002608440b8419f80220c0c38a8275067d066600887150606043479a811d0565043600883030e2a004c108810d02e303ec19f410d821a004479a811d002607fa086c0111e6a047410880130446084c13a85ed27ed039e1be819f01ce00440ab91ef041a0c0c009810d035a079c0f2811900a6057409a8199270e05c403141ad80220c0c0cf80e702ae083430c81931e6905c640f8529058104360088303033e039c8f785eb1d9e13cc4fe40e786fa05c400980e703ce06b4920811903d604ea073c01302e2073453a80110e2a1aec0cf810d01ce0bcc222850f1c3e1d6c35e41eb833e004438a8171021a039c14041cd80220c0c0cf875b1d9d06b6008819f02e20434181822d1d9d039e009811d098e039c7c4410d86fa05c41938171035a079c00887150e7604ec09a85f7021906b60d6832702e106b60088303033e1c5435d81ad002605c40e68a7509fa0bcc35e8244839b183c1218634835b00441818171033e1c5435d86570dd6186c471851482e3067c0088f35030a044c0b881ad041a24aa0d6c01106fa3cd408981850e2a0c0c19d81ad060623a411c81b509f106b60f581cd035907561f980e503a905c60088f35023a27f40cf80111e6a0474181818502260df410b8251056a083c883801305e607cc38a88e9018205c40318651059208545dc87fc842b04c440f926304290946008819f030a3cd408987150255085e38a8ecf0c1e085c0e685cd0afa2cea103c38909e6081a0cfc19f00221c540098303071213cc2f58207a3de27f20cfc0110026088c103826f0446004418187151e6a04741be827505061114148876104a20acc0cf91dd164d0a46008822304ea11145e88f348507004411182751e6a0474140c4450ad509f61ab866884eb3cd408e87150606004c3c883890a665522137c22300221c54009826f22fa1e42137c01104d33cd40c2811308f109461058192848b387c00b42438c6605c2111c0110606087638a833e82cf15940b34207a2fa1e6a0ffc05906ae143a0fcc013252507c638a839b0e79037646180dd113e18120eac7fd00c5073692585770f0906b638a95fb0f35067e031843504d210dc031401186f200420c9c113023200aa0bbc19f232d057e13a8433111504360cc912e81e344e40864015876e00543a740eb8696315a008c0110e2603ac2e7873a81d700448f7866300221c4c121874d01d60b2cb0a40eb81e203ac008815f06b651220afc0f101d65102078c357002221c400980170bd60042075c31500230df400840958542166c566403391fa0d3c01c40118066004438885532c2a017c02c924b0e22154cb0a805f0b7e02aa019c09500221c4400980eb023a3e2407384c70be200ca073c60f01ce277a075c0f101d65122078c0110e22159408e85130e761bac07840eb812a017a071cad90b2a25da057cad50b2a25ca04ac0e3002100e64b587b880230df40088039012a02bc33187610cfa2f52057c01106e6025402f80ab002200e408e8b66807300e45b1809588ae004201cc0af0022004c1b980eb00be27bc21e8223012a0b4c33381bb0e1600e20a7c14315a103ae008830706e61ba41e286ed0d4502be0088321166902467ba81cc8023004404880590022024450f409580be0942008c11d002102460488011002602542df80d1015e21bc02f86b508f604c4268883f0cce) (ReplayFast.packedGroup 6 0x152c3918893108e01ac06e820d03e20064013811500160f344e492230c2e12420f8c06b01661c7c533831114bd0376059871f14ce297c20a806a816701ac38c82090d7602cc36f82f7080502ce0f8806b04121c6413280b304ca0374158426587e20e1a0f8c3b9102e01ac1048414824b3fb4019406b8042099414c8a6303e20494122800f0e3e188ca97806b0a9a0ffc865856514c2596c1ec8491215a0fac1e283ec84cb00fc092c24503e2003c0928a632a5e1534132829907fe4fa414e859914c10a762b280b70bd10a661a9835714d5099601981b7053904961328245001e04940f2844b0872224c44c884710ae1d6422981b7050a0a64183c62507b252e4518830729c10a66b2e86290c0e0fb47bc832e850b188c2f782990fba1abc20f82852709114e228845307b20282229d4e1263a28c2228c5ef263a1f72225c1f104ca0494223c44507d9049609281d183a20152092c1f101da159405b800f124222fc10081c70906093c168842f079a10f40928a35065d04961979223108e21ec92b8125270910f62f787dd128a573c339442f8c8a1442076c565016e1c542dc873b0b9203b408b830f03a222fa132c033038e07441c38033036e09140f8800f0aca225c28883cd0c62212c44c82650e4507c601081f0880752d42178252861f08143db41f183e21c7c533859527d10b8e0158897061d0a9e1ab803c854b164c15041f183e20ee214ec7231126211c4a68819087907c601f81eb048a003c3918893108e205c0f8830d0402071c152824f04a60cbc1719223079a0a9c59341f1801e07c440b837b03d6091414e805501961d8413483cd2cba0cbc7bc86e5053f0ff415f82050d750a76007881706f607ac12287231126211c0db829d0ec209a41e68630853b003c0f58817048a06dca55829d06f60cbc0e88897053e0bdc3b283a102b2061cac086a283e31c540f8830d066907c631180630e2a100c174803300aa225c4ed844306f60c3c0158a6d07ba07c40988a0d0ca61cea221c1990eaa045c0f980c080ab01c402a430f861e04540f9879e880707ac00782450e46224c42381b703a2205c221837b0805110e38a800f03321d544ef811703e6181c060862d01160f34b2982688807100c187811508a510f61a98b94886b0d5c55c44278b2e0a821c7d17d067d0aae37a86f906ae2b2a115c71b0abe440c29c85c504550a661a982aa816710dc1f680b305321d841c7929e85330b8c10487190d760bdc126807111d210d2059c01307da10f431180ed118602cc213830b08b20a62213c3a31faa109a21ec0bb07220ce4322824107d910e61a99350886f08241cd82b511ee03b646180c11216022c076443387220ce4a80813c884f0fbc1f642b18aca02dc10487190d76275c17b8427086a10cc18582b113b21bc2219d501086510d605f934e88670824a0b813d085f01c445f442784121f9c7ea830d0b65105638c86bb06230dec20a40dd84120e6c18884270aca111415a88f7016e11c406e4427ac62004c10487190d761056065840989da1d8434f87651221100e00982f70ec2032a1f8c013102e159401981d1038e082438c86bb0026188c17b889727aa0fc21f9c2eb04221c541f9408d87ba54f202ac08d02360f9402a43fd912e0afc18781152b360e8215fc96100550a7e15f83dd08be0a7c24643f38dae1cf439d818b0bc10e6e1cd833887e3088413a40ef874603ba1f7d34101810fb61a988fa87730d4c0b143878026090a1aac6e70dca14440da83cd04b24ec210bcaeb042e2a4213dc6ad07ea1aac1dc88a8833313b42e995a0829b2584351827b005501060a6834d0e3e06641aa801100822e3a1b9d64d248d01061a6871f03320d54008837300be097402043558e3e2a240098474866f1184b174199869a06641d28337026e06643b341378026047409b4337869a0664020c35300810c2647d8355002d042617f81bf02120c7a0ccc3730c46066402f833706120276276837b0f9202641db81530236498c04e433786f2296a184c71f00262d743d080130e3e2d7402f819906e615d4184837b0a8e481c449834d066e19ea112c22512850b864d28599175106661b9805f08c20664170962f079a15049038893108e153c7bc41998e3e066402f872d06e61c7c5ae8591045215d41848547070e048a19bc8470b32264419b902a8247048c45243d79d5a191c764409994da13b47c4818f01310f5626893592c290f16268846109160a9c36b43b789da147c8a743af88c20b841e6842f0c5102e623080b8874b26dc2ca83a4807b1e942ca803c874b16244da437588c20f021b9c37506e6004c1cec34d291d0dd638f83730026166c3be437391a20d4c50b4371a52a5772019c21500660dc4009835714550dc60198215059f0d4ca1c422d8dd608b2128c201296900ce0198251002624bc13e4251848609d416788170aca23ac27689a300661114254800f042a08841f793d506a609445cd42cf859e205c2c9859b00260d5c4b842cf80661c7c167859b0b2e0dc4008892f14150dc613a844526090db62af8602859f00cc167892f059e0d6e009827c82d33d7c0b482cd02ad0b3e019800f06b60c2c121827509da56a42b293b70952046c1df835304a30944167435b842a090c16e8274869f110c37143118e2a082421142958e2a16e418841bb8376))))) (q (q (q (ReplayFast.packedGroup 6 0x7d401882231312094408d875504320132046c33b03aa45a4975404d822a046c276892500260294a22804d0dca3de40b7808d04a606e2046c60b037e13b4b1682bd08920bfc12f87df26a901363aa80130c4624dc0e2804d033a15240dc956701190136492801301522aac1e682010099094627681f5124a07b401882231312004c3118a6d1f12063c1e682510dca3de40dc80a9814a51140b782bd037e02a47d841b980264edc2a4802b13ce08041c881b92ace1a240e040a9908a475405482ff04be3efc525425189da063c53688bf13be0cfc1008205005618849db83fc83eb07b401881f528b251220fad45903e9093e2ac8f7883eb188c111800503ea046c3aa821909da15b4239824f0dca3de4202816f21a60944100876504a70f74803425184360cac8168227036e1e740bb874f1eda44a2127c0a50c46088c00281f502361d5410c811509da004c49b89df0662089c202816f0402454c800876513ba4f940df83dd026214f45c3405180a2378a0fac6230dba159c00284ed0a2a0f344c48a6d082e063c2b684730026086c195837f276e0264015840502de066c10090d327621f2c81682b70e9e3db40fa42238e32082435d83872892081e2b3912483df343c1ff8d2483db51640f5c031288106e6276899e82f7118c66c415d99022f24ac48da6823f32045e48d751b460bfc0df80e38e0624c2035c6eb2bba0694351405784021912027c6f10c3e0a7a018c0310e3e038c0088f5f02ae0b341bc83a300ae01ac071803106ae004c311804f0a1d038e311806b0062013c07184a907d9038e311806b0062013c1dc40a18e360d7498482092c621aec1cd815481030c34128404f809e262453b830d041a52d2027c4eb0ab61c6c019815d03f100f61bc84d1002624bc2b286b5035e047c06d40318062004c01e804f06ae081c2a38a96809f00f4018801306ae005c155800f0e46224c4238081009e01ac31180a1036e29d49b494ab0c56181c07184350b3225da071d1f90e9201ba050c013002e003c391889121fe224c42383030e3e00441bc8f350ec2064c0d680a10b3225a428e897481433fb40e6404f86ae004c287403d8062004c497811d007a1594561403d810200c408e8013125e06dc1bc82ab001e013c1ab803c809f150436e82a6807b1c8ca558893007a211c1d780e2806300c40278a63044601ac00786f90e46224c4238a610c4654bc1ec859903720282092c353146252e457e842929c1013e018808100d6003c31181e5009e049412287231126211c1a9817b00c607b438a800f048a1c8c448882914622e7439d84450b3e14c45cf417b83ca0d4c0bd81eb16ed05ee1a982450e46224441488990eb2215c44988470c4605ec0f6c3d90b3218c474b875682f709145188b9d297251e474b949b26d62e7c1e6830711ea14ba092c04f0062020409282fb07d90496035800f03ca10e444c875904121c641a98fed02f604940f5c59913250496007806b0e32079421c88990eb205ec1a98893108e48a4092417b86a65384a5c8afd2916049e3568125884614ba027c3b9006301ac311804f03c600c4092804f14c61be4007952f0a9a1c8c035812705321c7c5338893108e188ca4d85950371049e027806b01020a9c1c393b706fd013e018808100d6013c065c56509a227747969407032e070409393b306fd013e0278245001e07ac391806b02f60f3406581eb009e0914018808100d6003c3118f89023607b402681b703d252ac0d281ef065d07b62768205040209a4a9e876108ba2cc42f0417b9126211c0bd8630809b23ac0268f8882f7224c42386231d2e1d5c2ca817a809f020438c82090d7609941df40318062298c37c808100d6003ca97854d009e099414e83ff0531013e39188990eb21c7c1ad8a66806301ac04081ed0aca27741008265049e00c411340358aca2774100830d043900c6040856513ba06940d481b7016e009400783530062094c21783cd0a1a00d438a804e806b01ac0078631108e21ec01a4253801e01ac1a980310c46145c1e68631108e21ec01a80630a9a2ebc2c78998806b1a8c01a403180620dcc4d0858f1785093e100856500d6003c0bf88eb079a089c0db81a50c6207bc4258847113221ec21c803586a614bc69a824f0a9a2ed401a8afe849f2be416c843c844f093c129807301260ce20f6c3f103d6003c122872311321d6442b8893108e01ac1138275036e07b40654275862211420f6c28504ea182474b83ff079a19344758f8903da01321f8c0810e32082435d83bf81960e1e2768409070e4f5434f8764870f13b4204818f06160efa1adc35306ae29bca318a4c8623526c13a4227a4ae0d4c11390f315fd09d61a98bcf160e518c5f0408181020d6c121808180d6188c040856504ea004c497811d297e145a13ac0810aca188c035803306e223ac13a408180d6188c40b8013125e047404082a685571c7c0088013055501ae1be806a83f71c6445f833c83e307b419c40e181b23dfc072848e80b752d432295d32c3a5514206805a81bb08040e3824e8167038409d406b804202cc53186f900d6003c06e952f0a9a1c8c449882503e2099453083d909ca14242cc81fb063a258a132c7190aca275c32b820d13b907c6a97854d0df21c7c1508819036e00ca06ec0b30e3e299ca93800f0166298c37c871f14ce) (ReplayFast.packedGroup 6 0x56ec6af8d69167a31e40df82ff035234e4430844509cd0216078806b2b7600c40058013010a2eac2cb858b17320bec5e4408580d608ac31180f100c656ec018800b0026049c0bb85b911ee0ad406081972b7600c4042867707b22c746e9858b09664e4464040858cee0f642dc88f7056a0304061863f0e5a56ec01885970b32162c0428b0105f62cba042c1bf20560214427810b0f310216815884710f6213c3e781bf05b2374ca5190eb29160a5c24c825b010a1afc41e877082ef56ec2cb858b1a520bec6d441278c46018c6b48b3d18f219dc0df94a30cea3592078c06b2b76004c01880f1170e2fac5858bed16e60e1433b812717c61abc37e8176824f004cadd8b870cee1c64115820917761bfc093817681e300c403595bb0c46002c009818f000a0664078819d035312a4add80aa833b179c0ce81a9191631a408b8c7c83531b1c0ea81a9168607146c341d599d22c940e2c38503731abc0bb41a989ca0bfc1ec8545232a165c30481a9169d03c6311800501e237ac6f094db1926182437e82ff092a140c8ca41999ada357c6b48b3d18f20e1424f418f806201acadd800b0e3208ac1048199031e331463e8b430cee06fca5184231b15063e018800b00d608ac0cc95bb0e3208240c785e7033a06e442e83d90cee15142cb8599035226320dcc80518d22c741ec82d9037e4bcc2cb858b0d5a31ac64083b5192106a637f84e5037e40ac422884d109e43fc41387ff0f9e14241c282d90e6a0ec414b85b1205d06763118cf716aa32541ec86770b2e06fca518dd3176e34ac6f484b3178e02e20ccd5bb0e32082453c818f9ad232d459e8c790cee06fca51816682ef46dca454109970e31a4592810913c9059e2118d6482bb249402c40dd837e0372027c925009d045e16d810790ae2154456887d0069041602382c481e31eec6b4401f863a007a06ec2ff01271bfca4340358d5e00d2046d1d30ce501ae492800b009f00c402c404d8b2a0192023d489015900d611f9336802b1c54952400b801615940098035002a2774796820101960bac0e38057049a04b4ad44015801656ec01885650c4600541bd822101290056018800b006a005410086232b761594023811b022a225c28888cb012500563228623002a013c0678565009a1442027c34f019e1594039812d0bfe181419c818b099e01ac2f2404d8c46004c1b895bb049a4fe417784330182294404a4035801600c401a804d01da07442b280b7117e277402a80810402071c31195bb05621014002841721a6439402b95a9016a0d547b385211b150136018800b006a56ec2b28623008e046c08a804f112e013428888cb011a024e04a82050aca08844798b310b7a26c4060408d8aca56ec311825500e60ce404a806b844223cc2de8940809f00a494a94f30169013631188970a22232c04a822111e62cc42de890a808f476404a4035801600c402780350c460994add856513ba080402680b7022a004c0028227036e06940d4804704aa01cc096842f06720f341c0863108aa21148ea806b011a132c302408d87022504351815b080a11c40ae8f9f0ae24362035d5bb049e101440140478aca277410086232b76099411381a9036e0014040804d05a22c5412580470506024c17a8fd5017e557428885e5080a0f3487392f31365011e1688623000a159412788eb080a0f3487292f31cc2011c679404f8062002cadd80130c46159404a84ed044223ac16f88f3009e0dc459885bd044e095c1028420809f159400988eb11e60dc42de822704921a3409e404d8aca56a437386ef009a16e439d81170b9203040cb8bbc809b159428b95a92b76004c311801513ba09940028201044e3f540db81a507021154026825523ba01ac2028ed520a60a2c83b404da3b246cc04994d702cd00568ec95bb0129002e02681ed009e0fcc0268925001600540f68989022a046c01894490eaa0dec2768aab038e080404686e5036a0ce41368240809f0134005801503da026408d80310c46013c798808b289102d608d8765117e0cd2045c44301e2022cb29404f809a002c00a81ed0132262408a811b0062188ca2c8005080a0dec0278aab0eaa071c10080dd011a0a6c2a8409992c2045408d876505ee22fc2414015840e00c40058115020a0262005c03100163cc40268623002a29b405a8107289203c60e888bf0e2a13b422180f105d1041e798871504121aec082c387289102d60e8805d86f6004c45f805505c6118422181f70d720ba200ac00b1e6207aa005c04d007e0134009803103da29b48a080a1001600542b3851300ae277200aca6d082e11cc3118005080a0dec78590d300ca00541e68f89009f176c36d401580ba511415e816f0b2a163c18e8105020e05dc3e5894704c20052005c04d03da29b400583e5009e22fc2b389dd00ab071c241400b94da145437784f105ee0154241800a809f00c402681ed06f629b41f288bf289213b47bc86e5009d028638c82090d760bdc02a910306590266018820728810136311804d1e6207b401880992892045408d80630e2a004c0508199126e1d542218387293207cc08b807311de095c10080b50eca0f7440f4099809a3cc4018862303da51245368715002613b449b818f0eaa110c4ef807301320aa42058620813302641bf404d8062249402694488153126c1d0404d83da)) (q (ReplayFast.packedGroup 6 0x295a0a7c20b1611047e36993fb0da1043e08b8f3506fa0de402789250022002c0188623023e043c0b7814f09ee0ce20a7c951086200a413c814f02e629a4369955508d105ce0cf94d705e21b4a0a7c68301ce0bcc7468f8312f6053c547416f822e061479a811313d5043e08b81851e6a044c087800b161d047e79a8113030a0c0c19f810f161d029634180a481372bd4574811f15da2a3c358809a814b039c1798126810b2bd44bd8ae9010a163c5788ad10b360dd4556404f822e0df40278623001602940b98719124a00c40c740a58016029449286230ccd02960058173124a00c408b8059036e0de414682bd2882512405282d30e1613b40bb816e831f131ca24417f841e52020b9c9250062045c2078f34824f101483b4117806224940b98117024e269c0c7817f0b1e2f22093c925001600c49e38031001624940cc8031001624940b9811702fe075208bc127124a00c40058173022e06f44d34127924a00c40058173022e2fb44d38a7117d6049c5f1859b173209940c7c5991755045e018800b124a4f1c08b81990016188c49281730062199c0e293c6822f00c40058925278e06640c7811702e600c40058925278e188c2b2837b1fda08840eac58f2851045e018800b124a4f1c53993a903320d4408b41c584ca067208bc173124a002c0ce8925001600c4550826513122ba408b9528831f063c018800b124a4f1c0b981bd9fda06762cd82a0831f00c40058925037a188c0f182f301ce063a0ccc5992a0d063e3288fe282ef11847bc87850dda2b5a0b9c92500625114005892514ce00c400589250b2a4f1a0b3c6ad241d04c6181838f0f21049e33c86fd0d5e0c1443e86cd0462089208fc6fd0dfe2b1a042c085129903667f1823d1c3a036409881331d4e001c7948eed0ed23e9a085c38103e10426708823d1f41037e3e48f11031259b419e4055861a015206ec5bd08b20f4a05cc56322cd023630b841108be0f741e5406f90f622a401a406b8c125844554938080931ab4399867704d5002e03595bb001600c4024806f072602aa042c845108e43fc43d803480df01241bd806f00920c2c03595bb0016004c0188085011a157c79289b11282170c26785fc811b02e42cc849d134e279451f8665011a1a544c68a4b13ca285451f86b1037e1b1c292408d89a2188c04640b98c4635b46af8cb517562cf469c86c70cca06fc1ff87ed12721274268808d92c202e4055408580de01ac0058031035200c4add80850b32188c0028a3f1492292c4f281171429021631180051ada357c6b48cb5022e34e2039cfed093901be1049419009301ac037804905d601cc38a85b904221a2c46f407380de01240358073001600c406f95bb002635b46af8bab18f20e1417f95bb196a199430486fd0c4602343149195010a2114271855f21fe54dca06408d879a0eacb068449015646341e28d64810b18a48ca884509c6139c87f91d5172e1cd2024c06b001600c4024805bab761114055404980e601bc03595bb002600c402d8049170e31a467b8ce919e60bfc37e860929fa22a442388870a0219ca024c06f00e6016c018806b2b76188c002800b002600842cb83d9011a162c0428048811b363463e8d911b0e0234a7e408587b21394981854501ba042c042810910a6322c16d8c9482172fb408b8be282130bfc5ad91950c0e18246d18f791bbd03765f58c9301ba3782024cd25009234a408b8d2a80b701acadd8623000a002c0188d6d1abe35a465a8c79070a1bf4357811729fa57141fb8d39115606dc259855f10aa0c3c17485c70856016a039c06f007e01ac03780730b720ad447b890b12aa030206fd5bb018501ce018800b00d601bc039806b2b7600c4061c59900c9021642388250c620c742844073ab76082411587190c4635b46b4952500e60eacadd8d6d045634e437f8cb50cee5494104871904f6059a039cd390dfe32d433b84231aca09ac1fa406f80d6002c311808500de1c542dc806304225a0424988ed0182037c44f807306da37dc20c80c281c7162c5e440c3a3ce024e1f5881e80df01acadd800b002600c40718031001601ac0428093018656ec19581a9002601bc0858c69198a33a417f84e505f21f8c084410b8cca05ca037c06f18d233dc6628ce9164a32fc17f84e501e306fc498406f802601bc63e8d910682361c17f86c7037e18244988503092901be1ec84e5260615142cb806f169e2c7406ec60905fe4652037c58b037e40ac08f8845109a4754413850906362d6c8ca89311bbe181c6f18c8b1a4a0c5403740c3ab7635b46af8cb5167a31e4a9286650dfa06fc17f949b1262211427181a921fe475427387350f021dfa049d5bb002608ac7f680931732165c5d54093968e030c04980490b2e34ac1a48d2701ba31aa049cb470186024c1ec8c6919ee331459280dd19dd024e5a380c30b32274406180931fda0122049c2ff09ca024c5aa8b510dfe2d6a049c2ff037e3fb42cb8d2b0126349a061cd6d167a31e44ca8d65070a4a6c1568fed1a0d021603595bb0016004c018862301e2018c04280050186038e5d58599134d030e005806b23de56ec01880130186038c1ec95bb00621664093902b109e1f8c4e881bf0b3256ec17f838d0a06042c50a4127ab762632085d5bb037e218451f40e39bc2536c64982ff23de363427280e28187) (q (ReplayFast.packedGroup 6 0x540178033086e0ac2019c015005e15944ee81c704020c3405b800b2b7602043c3879301da0c3c5ee80572b5202d43728339036a0e0413882410882240c2a6938a805f002c02c87931016002c02c8071005e2f7438a803304121aec1c38085021d00ce0058059005e2f74038801503a20174019808b010b16240cf405d83a2015402e8027057d00be0058059010201c400a802f01420dec3b08140810324cc6c24071a96236d2017c05900161cb43c385a900b2002c00a84bf005e05bc019402f800a0dec0e88055013200bc14f8a6d01a61b9401586a121ba25f4aca405980160112019cdb51b0a338c6e781051ba900be02a89dd0a82074444b800b000a0264536841700560e840ac8f791e2256042cf9567070200bc6ec88a51bb500be0178db70b2a28e2017c1231b6a361467190c71b9d00560058059005e00542af8033031e0d9494083428067021402c80150abe00bc0198081107608ac038408580b200540408179045612a42af800b0596200403380b8802b032c017801500b2002c0c7821522f21efc531800f0e3e1fe40b4854d0b2e0a6420b8a6107fe15948654015824a002c01780cb031e05a402c81990e2a0844067837f0726021400a4199805e032c092800b031e05a414c8a630e3e1fe42a6805909a2003c5398199240e502ca8d88910b3e551c5304125805e032c0de81c514c61be4007871f0ff215349c688990eb204943df84bb21e504ee1a98a64824b06a401780cb038a298c37c871f0ff215349c681bd0016063c0078a730d32298418481ed0c1e04943568f790921049644c87592915032e02c8125005e032c98d8fed042a07640f940cb8196002c167802e8197002c092802f00b224b406581c8824b04ec0178059024a00cc0ec81cb03e720541214125827600bc007805928be07540d4812503da07c61a9888883db079421c88990eb216641f68f7d008e07ae1a982e0808f07fc1d48046824b0794007843911321d6409241d58aca2d82085c6f90a9a4e3444c8857001e0ffc9c586af0216193a09dc00b005e24cc199854d125a04ec2cd87c28277002c017892d027607262cc8ba2827700bc007800b12661be448d872311321d6458280590aca09944ee80b71206105c10090cb204e191ca4540478d9a3eac3578a3a805f00bc02c80472b7604ea0ced2092aaa179209dd3eb027606720ccc197032a1b5caaa9557245e0ce209dd3eb0d320662023c02f00b2002cadd87c0805f00bc0238ae700b200bc02380810abe01c603382cb02f2157c367823900e200ac40687d2817302040bc855f01721b3c09d40b980e20eca039c557014d011e02380b900b224940394047805e517c02381a9a9c60dfa023c0b9005e249454189250386249402381779a72166450a4047924a011c24e411f9c664e3c20b83c30afd011e08f892510be19ac0558f7d080a522c0238694823f249408f40f5a71e3a5407a40b9805e0164ac2931b102900be02c802f010205e40d4402f801600bc4928a3702ee002c4928a3700b2032c0e4402f801600bc4bf95bb00b100be0058059017228dc0178265039100be02c800b017215946ec8b4b05b2338c51b8d851b9e00141ff802f0393166c691402f84360cac05b89dd082e0804833901b044e092c8f881a51c9e3b248219283005d05de2cc8d5682e719ac14840df99e62d4c6c68de1192637941ff80de80b301641dc8059001605cc0bb94b0838b0d4c99c41bd86ae54720dbd31b2b220eca0cfc3531781063e1ab967c82e701641dc817300b205de34c881682e7002c02c816f8b2a24b207ad4ed090d016607a892502de299c492800b00b236d20b4c71928ba05a20b7c925289103d649280f5288905a638c8cfd25024ffc0298b28829f1bfc0a740f586a203d20a7d42b2b924daa087c595146d03d6492828d124a511c49280f500b35104087805881eb165407a411f967a16644c6410f87c651ec7c482690236043a08bc6112b25043e22e802c820b19ac08240f5924a002c51b40df84be4112062c23329da18d2052c2ff070a08ea022c70f0089026e0f495dd26c9000654d800112e50216109853301e901d652c821715e5013e1ef83e7117d01167a4880a8063202c005c117009e05a408b837d008a013c08b8925001600c403a80850c460044193809b297e54fc24e409b864e0de401e84d114ea4da424780e100962cac13181fa810b021407382f306f20c9c04d849d0d6a025204dc265292e188c53a93690ca240cc77b90630a0e2652042c62314ea06bc38c83030c2e1bc43c280850fb6127435a8565221a17f2042c46104ca13f203ac925022e00c402283031e6a24bc0c28113035a24ac0554045822e0df403a8117064e01d408b89250022002c0188623008a029436991f10c46002c49281170022013c03a81af06f2011401880a5010a047c05f80bb14ea06dc36992031faa56a405595ef089211ac40483cd089a211443186950d2e37e449c95210b3250fa042c1a31611011608b8075009e24940058031008a04c437395a9010a012c02980c4810b188c0e440458062002c49281170022013c03a83790136188c0db868305e6021470f80450391026e311924122fa2c3c02986eb0dca145405580df093901d649281170022002c018862306f206141be810f014a047c058814f013601d40fe409b8136) (ReplayFast.packedGroup 6 0x845a4401f837e000418f82fd1891005605b84eb13460054015800d00262f4c28883cd014e36d40108b49205605ec38b82030255005608a8f4a801b2b742f58bd3068e0004624400b8bee571a003ce31084a38d2000c001001a0c0c00394b31ebe055c10690af03260de400880150651001e000871b0a3200341818013062e0cac003837d00160b241638f5f02ae17ac08986150356082c1bc8043247e056c31d90af22e6004429f802f02965564a80816b23b659d46f9807f0252520c3c4878f08e61dac3f28359010208dc0848e9f1ee603340b2400b8606004c19481cf03be00cc3da400780020034009800b05920b1c7af815703560de479a837d215e0114008814b2ab2460c3338006802b079c0bf400fa50e0042000c001001a003c18181ac801f00340008719002a003c1818193244e0c9c31e400f80021c6400687270022003a00ac00d002a00041819417022604644748719060608344e18654802b0034005800f05760acc405400f801a0c0c0009417001a0c0c19483790002079c0bf87a28003003c0068327001a000400a8925008624bc24e4015801a000400781131141003e006801f001a0c0c0008925002a003c7f68329039e077c40a801304fa205424e400f802a000400683030652073c0ef881506fa0de4492801100260314007957b292e09f401e400f800200341818015124a004c06280110a820ca40e781df102a0df41bc8325114200d437386e50de600c4a4b803d001e0d5c391889121fe22643ac889310ca004c0e680750b32011c4bc403d85e6039c1178405024e075c06f40319efa2c3c0544015802a003400fc3030652004c5614015801a000449280110ad60c0c19481df039e0de4009889700ad0006005800d00260054000804d06ae25fa000c001001a0054008801306f224bc08e837d003e00f4a5f953e803f002c02280af06ae28dc6ee8d85094636d416991e503224ad2000c00d06fa003400980150d060044005801f008a00c40008119009a4904098833906ae1bcc1c08dcf1bba06e46ec4001802600c4005801106f2202c0008a7500160bcc9b4804d1c3e03847bf83390162137a000c00b00220de44058013006229d40d7804505e61a0c848924122fa079c07d804b00a62e4459580bf0946055420d80010a76020a000c0010bf6123c4e2400186ae0002018c00b00260114179868306563cd40c28031009a3a348488007012e47745c28289046e0362026c9730b322ad2022ca5506ae2d2a00fc00d023a004c497801f2b521b9c098401f801a0474497837900260bcc00a80110016007c37385130a2a014cb4c80451c3e04cc0264045958a295456a8ae515c62b7c57085a90985007e006800b125e004c2638140802b002cadd8044801b003400f95bb00aa016403884270016007cadd800d0116183c00a8635250207749e78719009e13ec2c5806e80b3002c00f95bb001a022c00a856505022dc4037858d05410156005801f2b76003404580550abe019c4c482cb0d9e02cc02c4055801a007cadd809900e2015400780a080ab0154006801f2b760264038801500b61c542dc9681042203040cb8997084d016e02a801f2b7600343fc8085013201c402e801514e60dec02d84270ff201c42a2940b0b3e40a4416889b240e028202dc01f2b7600342138545003e065400a95bb001a13441318a7300ba1c0cac0833921221a8c248936b10b220b4a3c806f01ba0bb202ac00d003e56ec04c807100ba1fe4042800b0116005402d86d5279e0294539871500aa109a052c10b014316649f540998016007cadd800d01160b0c00a408b831e1f0200fc00d124a007c147408594c654aa00fc01f001a249453386990549015e02b804c810308c409f407194c2541a037c13b2ae9017614c954c80b707143e24059958618ea02bc90704262c0a01ac8bf006901561ef804f07ce00d2026c13514a6079ca91833880671bac3098032806b00ac35d9549067900ce38d88bf0711007e006800b031e007a006c01500420032017c0f901dd003600a803f0019007e4928015001601346da400d802a00bc0e98033003e08544478447006a003400a802f003e074c10a888f03d500d600a802f03a6007c10a888f03e1003600a802f001a007c122800f03a6085444781e50e46224487f88990eb2015401a8a310b32011a01ac00f0069015600a802f03a6007c10a888f0c223de41f6401f802a00ccadd802f003e2fac54195bb001a37840e9856500aa09cc6f283e907c2183440a88bf040255fc12c821d04e237ac20280a51925007e00a80332b7600bc00681d300ae01640bb805b2b76007c6f187031ada101467b8bed00a237a45db84e50cd6183408f805d1109007eadd84772b7601bc0e186c70cd60ffc038863b29da007c7f989bb0a8a18340a78bab0a360c6444240718d8e181c0838648803f1b1c1e694ed003d01be0618cb4803f19ac1ff8ff300de209400f810726d5007e297801f1ac9017618c8ff280b3015c01995bb005e12743088f790155015e00a80332b7600bc0e9856503aa015413983e907c2205445f957f04e2015cad480bd0129015602a86111b2e2052019c03307720574019c925002a00bc0e9888f042a5102017c033005e56ec00582cf0016142a019c00b1a3600be01795bb0066002c02c81c912590166005897e8067)))) (q (q (ReplayFast.packedGroup 6 0x2bec3a0818706d222ea005c5bf005e584c018873b01a21b9c00540318b7e4974373857f15f600c42fe88d7072a1d02018c12f005f0004ad38197030600bc92e86e715f6255c018839524ba16fc372936d002247641bf86a300be01c201ac47f23c500c68f785bf24ba1b9c2bf938f01820fbc4728a51120204cc0498062805f16fc74885bf26da49743a086e715f6255c780802f06d20b52017c011017e0e54200802708d600d41bf40238d5a018200ec0231fda00bc00e857f0b7a17042f98031004600747f6802f0afe1b442fa84d7027a3dfc559401da72a0072017c4ed077900767f68031003a52149eb86008047007401780230aca3fb42b494348047008c01885fe8047008c01e85cb034200fc45386d8807f008c01e85c9009500f601e802300a6015c022931b003a3fb401f827f002600c40c4818b06fe0ddc37680690c690116011931b003a00fc13f803d00ae004c01895852b161814916818903160112034c2350271015e2fa86d08097172c47640238096008c02b404b80961b4a02bc057007a4a1c0ce86d280af00f401880470022067436c85f514b9014e91686d0807b470401e8fed0129012e8e086d1123217d491687250546482201ec01d005d00c601885fb0da100c601885f90da100c6000801d280e17f4018803d00be0252018c65d006100f636885fb0e5500d603a804680671bf43818d90806300f41ed402d80021ec200ecfed003900ae1a580a680470df4023401d9e2a38a401892d91e0100361bd8379006a00340f18069003a008c2bf86e70189007601a801d00561b648f8848a805700d41bd8379001a0074015805303c248347f684cd005a2464023402d805a13cc2bc809f006500b689c80bd011500ae0478486803b00d41bd8379001a078c03491790d1200b401980af0da1003601a837906f6003423081f700d200ac00e942d0175003605c800d078e00d41bd837900ae00743448459005a02a449b81f90096014c404807e805b069413f400d81720dec02b803506f200741e080b5099a02cc276942d005a24dc058809b0e42022c46485270e1a017c006805f05ad02ee0599369090d02e601a837b06f2015c00e80230a9202d4059d369011f473c246405780ae4f640db405786f600d40e5827f03b213e4192803503b20c4c0db81530b0a0ddc22c818b0be500d601a8069006a015c0a9824680af00d431b863d0dd616144d586d0806b023c0fb805706f2008c22e8689006a1b4405783770dd20312057c8a30da5015e04780b30172135405d8151015e015c2c140b9811e07dc01a80b309a20de42f080b901860316393804681870de4373857f2ace02f6386804681735344384804681670dec1d6403586f600d405981a1072e178405ac1110db102ce01a837b011e0f0436982ef05ce07042f084cd02a202bc2c191f7013d02be0a8933b166100d6047837908b21174011857b015e006c01a818b11da1b5c268847f0bc20e54ab3826700fd02a601186e906ee062c39c88ed0dae13440549566815f1b4423f8fed08ba02ba058c5d503422a32057c26900fd02a629693c500fd023e1bd808f08c209fc13b80af01623fb405440b18baa2b02054c6d106f6023c230845d015e09fc13b81b322a6116423f85e128ea09fc0d981b1004a006c8a980a90da502be1bc802281530f1c45185d106f21bc4054812101aa0ce438e40a99f1201fa047c36f0b0a13b4047848b09a201fa047c37b06de0d9c054808f0382006c26884cd0b0a1bac37385831ef21cf493480bb24a902a61b7858509da1b9c1b5810c814f00045b68001014e27040008599026e3092053c001189216544e040a5818e03247da40a18e3e025a04cd3b9011e4efc016409780021222014ca1507fe279200ec029003a07a202ac6f700a9022e2f185da810b11841c5867f0d4a167c12c916323f6585a041c00116ba004c0b84081870a0fda03fc0010c7201fc1a2816280ff000431c80130696143a03ac1d32c4e1b944478e2900261c9c017807180ca00042cc8b5c80df0004517806f00262ba2037c00101d5019e000878280bb1bfc3568ef880ab1c1437e8c64800f2e0c02a800680b700045ae405980022d9202bc4ab124d015621f842d2105013e08e88d2809b000452d404780022a1a022c37f006b0c4c1bb403180621b42019c37f034e0dda018c033094e00f430891a31c5200d40a4804709ae457cb3484ed25d623940c08151008a210c2ff843b0ac658540184047807a468c71484a7029200d4308915f2386136c97580e5008e068c47080f70269011e000803d23460eec25386111c5205248af84ed006a4bac02291430cb200cc02380d50e39011e01e91a3094e1844714814922be13b401a92eb008a1c3402381cb039e2a1a023c03d0c22468c8af83bb13c10116378913901fa238201ed3d713560f2201ac03511b61b4a01ac4a7234605242e09492806700cc3a084af23461b4436981490baa236a019d395290a1d02018c0010e3900be000805e805706940f4801325d9007e4e085990b2a007c6128c49187e302c230825d09da15d47888c330b3e00ac62b83ff005e31841e283c0805f315c63284070d421844628402b803e0ed461f401f8b1e270200ac1bf05fe097c7d88845109e47543e78a2906bd0036006801317a63d2c08180a71b6a005442787e3003e) (q (ReplayFast.packedGroup 6 0x7e00f8065002d007e008805b00de01f41d3800b0066007c0488fed011a00a497f86af007e00c400080c2803f01f47f6807d00160044000839f018a01bc02a801f008603248c6844900e9007e042801e80ab004403e83a7023e002c02d8051013200a497f9088809b0004029401180020044026859927e10136008834501350046008804d0026017c2cc80a0800f0e7c0628006809b02a42cc804c805301f434c80ab00161b04037805b00f6021c7be80430052015407a90d280ab183400585a70952112402a886723d500a6055807d0052169c2dd84f30abe12b2014c02900dd021e7be80c68053034c2cc802880fb01f400880d080fb004c0658001068a2e2a032c58f00c901160058045010e01f4ad785650155021ead7809f010e003c0598345019e02d2043d5af013e02e42cc80a6808b011404391e706f6265c0ed82e505a9021ead7801d007e011414a810100de182400791ef013e002c00b80b30162057c05380b509d2023c17e886d02860e0c3f58360808b002c0228fed010e5a0439e818d06ce0e62043c00b045a1b9404486a0808b0114043409f8016163400b407da80e076c06d4059802201f2021c001013e00441a28059002614ba01cc0390085010601c8040804f00e40134077807201da038c03900e100a601c802881ab00e43eb406f807201ba028c03900a1007e01c801e81a700e429140d180720a32066c03903dd032e01c9444812b00e404a40c98072206a055c0390155019601c8064818f00e420240c580723c82061c0391fb5030601c88bc817f00e46c640bd807231f205dc039177502e601c8d06816b00e460940b380722e62058c0391a1d02be01c8d28815300e44bd40a7807227da052c0391491028e01c898c814300e45d5409f8072317204dc0391849026601c8dea812700e4695409180723252047c03918d5023601c8c92811700e45f640838072274203fc039149501f601c8aac80cf00e45a1405f8072269a02cc03915d9015e01c8a1480a700e44e0404d80722af201dc03918ba31843568c64806f00e45f68037007500e6000803880870004a2540198aca006201fc067002600fa020c9c10e0e285201cc05f0072010438f86110086013410a805700a6165c04140578396015c40a404d808600e402081d500823df400b871f0b16020a021c07f0082045c4d74039809a004c38f8039010616640274039802600440208043039e077c4fa88150071014e38f802d0026014a020c0410e3e01640098066807b00c49be40378d5a14ba013c6af0079006601389dc802f006400b894f006d009e1bd807d01b5006600b808b004e165400c408b80020e9200cc001002e266c1a289b4802f0234009808b0032004c0088016811b0004009801114f9022e0088ad080fb187c012801b02ea05341bf40698aca277430f8025003603a4034964f0116030203dc66b0d0201ba02dc07900f5015e0ec807c808b015c02d807f008a002c007870901c5011603f805b0016003c022405780b601fc005800f008a01fc384800b00b6162c02b405b8e12003c02d40458b160112045c27913d502262b280ff0a21021e369873d0fee1cea03ec581042900ae015921e801300ac004407b800220fa01ed61500dd00461a58011129e00f2008c011007b00f41ab80a6807b086c01e407981aa253c03f4077949229143568a4a8057000403b802b06a60d5c46c8013118d01de1a6802a80eb28845c0402b805600444a7802b80fa01ec460802b12b6021c2ca8599128e24a400583a712be24d437f807711aa01e44ac9347070a01d203cc07711aa021c4608595128e002c4af859b123a166449483a7126a1bfc276807900f60dec78889090b3e0d8a03bc087118216544a3800b12be1664494859b123a00ac4ad807d00ee01ec16c8ee10f8e1f3c8ea88631106022c34d890912b2118448b84b5129653741db40879182163c49e402b9182021c00e894b005625640448e0d11aa21ac1bd87ef01162422015c08d127a2304015809106fe00340474091811a24f446083c5011f166c48e408d8b1e2302045c07900f6384c7c288f1001e257a015c0130056233a013c345004d0226706886b0f9e022404588f10026233a045c07700f606ea044c07700f63a8a043c595128d01d61bd890880830004020403f80b200fc5ed40718e020b046c8406d8646035a031cb7100c501a60cb84d32a35018e05b809107c6046c475809880c30004079405780024f2a015c3510055014e000839c809f00043be404b800211d2022c001274500fe000934880671bdc019403d800235fa01dc0a117d500de000868e806b19ac82e40318c121abc45488ab115a211c42a87590ce64aec20e86ca804f009c0088bd2804f1c7c013402f89d602341904027800208a2008c0110e5500662b3804e8023159c03f400b8146002c01791d90b7e1d04222925d0dce2bec4ab818723de15fc9c786e526da00449c8872d0ada00f404481551f260b3400c8027007e018c01a803109024c62018c5e706fe1a8c143805f27ae01bc239940b000a247c370817d006220dc3b58045014a00dc043803b1dfd01161eb8ed4807f00f432f800b0b7e4974373857f0dca4e4400e806d0c6900f62df802f00161d0492e86e715f6061c2bf9391072a05b447240318b6e16d41fd84a521a500be2df925d0dce) (ReplayFast.packedGroup 5 0x3d74419401d86f601f4004858f002e002c000801100b619dc021860b0aca47644758103079a18a4423887b00724fcc17e803b291500562b289dc8013001402f800927e258c40234009814a004402d8699007e19dc021800f00ae030423984ff00fa179c03f80770dfe00241e7801510f21b341d4827a802b1bfc87f886300ba1cc4a7585af089d002637f86770c1618a41fc93b10092211426082b921fe017439880090b39003e002801100fa46cc2ab86c509d621a438b801d016e003c08a88b6801f004403e83a7002e163c007803f10d20f340028083005e1e140218021014600542f5805e805f004403e801d074e005c2c78557016e001438b84eb0d8a14d40178a4300a619f4014c34500bd007600780050e2e004403e886909d61b142ab91b3012a087c2d384670c2e540c45b8220801f004403e88690aae0f8c1f0853701290016008807d000a02541d3800500fa0254007801d006201bc01986af023e00a402d80cd00b601ec8694029800a01f4007801d0062004404a805b00f601bc01986af0dfa166c02b84bb02e6138443e859f101e2154056804304de468c1e680350a821312007c00f005100f6009805880530014008809505ba01f2007c379001e166c00fc05f068a0182007c02d000b007c037801100fa016c02a8005001e011400591bf002e163c051808300ae017c052870309d20bfc014807b01e200fa002c01100b601bc03e800500e6155c43483a7007e0f3400b858f00fe0194011cfed0149001603e8fed00b601bc036803f0cca020400280170b1e01fc06a803c800b0204008805b00de01b401f866500aa007c03e84ed023e01d402180c7000a0ffc0288067017a01ac20e802280eb13b403a408180da0154008805b003e01bc03e80a5017e163c1ff801709da047c0028075866e3c4423085f502c10016063800480db1a64008405580221a64008807d00aa0e9c00b858f06f2262499640658cca01f4036803c80ab00fc00f806f00fa015400780450016005c2c780a300ae029402f84e9037e218417e94e300a50156008805b00de00fc332801f00fa01540218065001a1ad408f80c7000a0ffc02880bf00ce02ec01e81bf0b3e25743ce4065802e163c03f80d5029e015a02ac03f00de015403280170b1e015c00b858f0022016c332807d0b5a00f4052801986f20062032c09d00210156008807f0b1e027400b401f86f6007a002c00521a500c6052859b015d007e00f8031006701f404a800b00fe166c049403180b6007c02a803106fa00ca02ac08f0b36020a019c0330b3600b2019c06f0dfa029c052807b0d5e12ec040403180fa0254008801d05b9))) (q (ReplayFast.packedGroup 3 0x3c0208053002201f45ad83cd2a7e047401440038012004402d800f00fa000c2b28069002a0cdc0cd80170b1e0294041807f01aa1a6401f8677009a003c2c780570dfe0304349807d0bce1dd41c588a9115a1fa43ac96172be209640a2802707ee1b3426084b7055e00ac0a383d08007000c004800500fa0f541bf400380220014001800f00fa159408e80b70a26104c87c4009800a004403e80090c2e005400d802502990026008807d0012003400c400986f200440048699007d002604b804300fa00242c780170016004402d800f0cee007404580bb006e1bfc01083cd0aca23aa010c60b0c5247cc422844921fe) (q (ReplayFast.packedGroup 2 0x13c009801e8003000c02180090022016c007800500fa159403180b7007e182c000801709da002c9a086b523b223acb1780150d3e104c23f844900e20a4c00392eb025a167c796804b02ce025a000c07d002215940018063007e002402d800f0b1e015c04184e90002014c180800d0cee008a006c043007e) (ReplayFast.packedGroup 0 0x790002000c2cd802d0002000c2cd803c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37099 : (runProg 6 (evenMask 217) (s37099,get4 s37099 0) p37099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h75 h76 h78 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s37099 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R Z7566 u116 116) u119 119),(R u1 Z4 1)⟩,⟨Z945,(R Z5015 u78 78),Z945,Z945⟩,⟨Z1777,(R Z5446 u100 100),Z1777,Z1777⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6751 u75 75),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z267,Z3830,(R Z7775 u119 119),Z267⟩,⟨(R Z1073 u69 69),Z5097,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1954,Z5564,Z1954,Z1954⟩,⟨Z2683,(R Z6900 u119 119),Z2683,Z2683⟩⟩,⟨⟨(R Z436 u75 75),Z4362,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u57 Z1248 57),Z5200,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2141 46),Z5712,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3031 57),Z7152,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4923 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5358 u100 100),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z5801,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3413,Z7349,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,Z7620,(R u65 Z26 65)⟩,⟨Z973,(R Z5034 u78 78),Z973,Z973⟩,⟨Z1821,Z5469,Z1821,Z1821⟩,⟨Z2556,Z6809,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R Z7793 u119 119),(R u7 Z308 7)⟩,⟨(R u94 Z1110 94),(R Z5136 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1995 7),(R Z5658 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6950,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),Z4562,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u94 Z1319 94),(R Z5247 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2198,Z5737,Z2198,Z2198⟩,⟨(R u28 Z3091 28),(R Z7204 u75 75),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4947 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u96 96),Z5375,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2402,Z5828,Z2402,Z2402⟩,⟨Z3470,Z7400,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7667,(R u65 Z62 65)⟩,⟨Z989,(R Z5050 u78 78),Z989,Z989⟩,⟨Z1837,Z5487,Z1837,Z1837⟩,⟨Z2619,Z6857,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4115 u78 78),(R Z7821 u116 116),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1149 7),Z5157,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2049,(R Z5676 u100 100),Z2049,Z2049⟩,⟨Z2878,Z7005,Z2878,Z2878⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨(R (R Z1392 u75 75) u92 92),Z5278,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2242,Z5765,Z2242,Z2242⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7259 u75 75),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z885,(R Z4964 u78 78),Z885,Z885⟩,⟨(R u65 Z1698 65),Z5391,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z5847,Z2431,Z2431⟩,⟨Z3522,(R Z7459 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3800,(R Z7704 u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z5078,Z1041,Z1041⟩,⟨Z1905,Z5506,Z1905,Z1905⟩,⟨Z2667,(R (R Z6883 u116 116) u119 119),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z365 71),Z4274,(R Z7849 u116 116),(R u71 Z365 71)⟩,⟨Z1205,Z5180,Z1205,Z1205⟩,⟨(R Z2082 u100 100),(R Z5695 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2947 57),Z7062,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,(R Z4904 u78 78),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),Z5319,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2278 76),Z5782,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3353,(R (R Z7282 u75 75) u119 119),Z3353,Z3353⟩⟩,⟨⟨Z911,(R (R Z4997 u78 78) u100 100),Z911,Z911⟩,⟨Z1746,Z5409,Z1746,Z1746⟩,⟨Z2451,Z5866,Z2451,Z2451⟩,⟨Z3568,Z7518,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7597,(R u1 Z12 1)⟩,⟨Z952,(R Z5019 u78 78),Z952,Z952⟩,⟨Z1790,(R Z5451 u100 100),Z1790,Z1790⟩,⟨(R u57 Z2509 57),(R (R Z6762 u75 75) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z272,Z3837,(R Z7780 u116 116),Z272⟩,⟨Z1077,Z5101,Z1077,Z1077⟩,⟨(R Z1973 u118 118),Z5576,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2687,(R Z6911 u75 75),Z2687,Z2687⟩⟩,⟨⟨Z459,Z4415,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5204,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),Z5716,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3045 121),(R Z7168 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4932 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1563 32),(R Z5362 u100 100),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5810,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3424,Z7367,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R Z7630 u116 116),(R u65 Z33 65)⟩,⟨Z977,(R Z5038 u78 78),Z977,Z977⟩,⟨Z1825,Z5473,Z1825,Z1825⟩,⟨(R (R Z2581 u54 54) u58 58),Z6823,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3882,Z7798,(R u7 Z316 7)⟩,⟨(R u94 Z1119 94),Z5143,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2010 71),(R Z5664 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6965,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4583,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5261,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z7213 u75 75) u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4951 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5379,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2407,Z5835,Z2407,Z2407⟩,⟨Z3489,(R Z7410 u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7674,(R u65 Z66 65)⟩,⟨Z1002,(R Z5054 u78 78),Z1002,Z1002⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨Z2634,Z6863,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u100 100),Z7827,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5163,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z5680 u100 100),Z2055,Z2055⟩,⟨Z2897,(R Z7020 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z621,Z4675,Z621,Z621⟩,⟨(R u28 Z1398 28),Z5296,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2247,Z5769,Z2247,Z2247⟩,⟨Z3319,(R (R Z7264 u75 75) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z892,(R Z4972 u78 78),Z892,Z892⟩,⟨(R u65 Z1704 65),Z5395,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2435,Z5851,Z2435,Z2435⟩,⟨Z3528,(R Z7472 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3806,Z7719,(R Z163 u12 12)⟩,⟨Z1048,Z5082,Z1048,Z1048⟩,⟨(R Z1919 u69 69),(R Z5530 u100 100),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2671,Z6887,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z369 71),Z4294,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,Z5185,Z1220,Z1220⟩,⟨(R u57 Z2095 57),(R Z5700 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z7076,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4909 u78 78) u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u94 Z1476 94),Z5323,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u76 Z2287 76),Z5786,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3372,Z7298,Z3372,Z3372⟩⟩,⟨⟨Z915,(R Z5002 u78 78),Z915,Z915⟩,⟨Z1758,Z5414,Z1758,Z1758⟩,⟨Z2459,Z5871,Z2459,Z2459⟩,⟨Z3591,Z7533,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R Z7603 u116 116),(R u1 Z16 1)⟩,⟨Z964,(R Z5023 u78 78),Z964,Z964⟩,⟨Z1805,Z5457,Z1805,Z1805⟩,⟨(R u121 Z2538 121),Z6779,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3858,(R Z7785 u116 116),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5114,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5582,Z1977,Z1977⟩,⟨Z2692,Z6926,Z2692,Z2692⟩⟩,⟨⟨(R Z464 u12 12),(R Z4494 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),Z5212,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5726,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3055 121),(R Z7182 u75 75),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4937 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1591,Z5366,Z1591,Z1591⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5816,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3430,Z7384,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,Z7639,(R u1 Z37 1)⟩,⟨(R u28 Z981 28),(R Z5042 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1829,Z5478,Z1829,Z1829⟩,⟨(R (R Z2586 u54 54) u58 58),Z6849,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3911,(R Z7806 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5149,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5668 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z6976,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z587 76),Z4603,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1349 28),Z5268,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z5755,Z2226,Z2226⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7226 u75 75) u119 119),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4956 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5383,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2420,Z5839,Z2420,Z2420⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R Z7683 u116 116),(R u65 Z70 65)⟩,⟨(R Z1019 u116 116),Z5062,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1894,Z5497,Z1894,Z1894⟩,⟨Z2655,Z6869,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),Z4210,(R Z7831 u119 119),(R u7 Z341 7)⟩,⟨Z1182,Z5170,Z1182,Z1182⟩,⟨Z2070,(R Z5687 u100 100),Z2070,Z2070⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z7031,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z641,Z4702,Z641,Z641⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5308,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2254,Z5773,Z2254,Z2254⟩,⟨Z3325,(R Z7274 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z902,(R Z4977 u78 78),Z902,Z902⟩,⟨Z1717,Z5399,Z1717,Z1717⟩,⟨Z2440,Z5856,Z2440,Z2440⟩,⟨Z3545,(R Z7485 u119 119),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3822,Z7727,(R u76 Z181 76)⟩,⟨Z1054,Z5086,Z1054,Z1054⟩,⟨(R Z1923 u69 69),Z5543,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2675,Z6892,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),Z4307,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5190,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2119 121),(R Z5704 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7105 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4914 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,Z5336,Z1484,Z1484⟩,⟨(R u46 Z2304 46),Z5791,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3378,Z7303,Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z5007 u78 78),Z926,Z926⟩,⟨(R Z1762 u100 100),Z5424,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2472,Z6716,Z2472,Z2472⟩,⟨Z3608,(R Z7538 u119 119),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7615,(R u65 Z21 65)⟩,⟨Z969,(R Z5030 u78 78),Z969,Z969⟩,⟨(R Z1816 u100 100),Z5465,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R Z7789 u116 116),(R u7 Z302 7)⟩,⟨Z1103,(R Z5130 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5654 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6940,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4510 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1290 28),Z5221,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2189,Z5731,Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R Z7196 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4943 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1597,Z5371,Z1597,Z1597⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5820,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3446,Z7388,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R Z7658 u116 116),(R u1 Z41 1)⟩,⟨(R u28 Z985 28),(R Z5046 u78 78),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1833,Z5482,Z1833,Z1833⟩,⟨(R (R Z2610 u116 116) u122 122),Z6853,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4094 u78 78),(R Z7813 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5153,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z5672 u100 100),Z2041,Z2041⟩,⟨Z2848,Z6988,Z2848,Z2848⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),Z4631,(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5272,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2238 u75 75),Z5759,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3256,(R Z7242 u75 75),Z3256,Z3256⟩⟩,⟨⟨Z875,(R Z4960 u78 78),Z875,Z875⟩,⟨(R u65 Z1689 65),Z5387,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2426,Z5843,Z2426,Z2426⟩,⟨Z3506,Z7454,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3791,Z7700,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z1899,Z5502,Z1899,Z1899⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z6876 u116 116),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z361 71),Z4255,(R (R Z7842 u116 116) u119 119),(R u71 Z361 71)⟩,⟨(R u32 Z1197 32),Z5174,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2077 u100 100),(R Z5691 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7049 u75 75),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4715,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5315 u100 100),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2271,Z5778,Z2271,Z2271⟩,⟨Z3335,(R Z7278 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z906,(R (R Z4993 u78 78) u100 100),Z906,Z906⟩,⟨Z1726,Z5405,Z1726,Z1726⟩,⟨Z2446,Z5860,Z2446,Z2446⟩,⟨Z3551,(R Z7499 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,Z5092,Z1062,Z1062⟩,⟨Z1931,Z5549,Z1931,Z1931⟩,⟨Z2679,Z6896,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),Z4334,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z5196 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),Z5708,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z7139,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4918 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5354 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2334,Z5796,Z2334,Z2334⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨Z941,(R Z5011 u78 78),Z941,Z941⟩,⟨Z1768,Z5429,Z1768,Z1768⟩,⟨Z2489,Z6725,Z2489,Z2489⟩,⟨Z3613,Z7554,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7572,(R u1 Z5 1)⟩,⟨Z947,(R Z5016 u78 78),Z947,Z947⟩,⟨Z1782,(R Z5447 u100 100),Z1782,Z1782⟩,⟨(R Z2505 u128 128),(R Z6755 u75 75),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z268,Z3832,Z7777,Z268⟩,⟨(R Z1074 u69 69),Z5098,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z5566,Z1957,Z1957⟩,⟨Z2684,(R Z6903 u75 75),Z2684,Z2684⟩⟩,⟨⟨Z440,Z4366,Z440,Z440⟩,⟨(R u121 Z1265 121),Z5201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2143 46),Z5713,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3032 57),Z7158,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4927 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1554 32),(R Z5359 u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5804,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3415,(R Z7351 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7621 u116 116),(R u65 Z27 65)⟩,⟨Z974,(R Z5035 u78 78),Z974,Z974⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨Z2560,Z6812,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3875,(R Z7794 u116 116),(R u7 Z309 7)⟩,⟨(R u94 Z1113 94),Z5138,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1996 7),(R Z5660 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6953,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z4570,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1320 94),(R Z5253 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7206 u75 75),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4948 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),Z5376,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2403,Z5830,Z2403,Z2403⟩,⟨Z3471,Z7402,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7671 u116 116),(R u65 Z63 65)⟩,⟨(R u28 Z990 28),(R Z5051 u78 78),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1838,Z5488,Z1838,Z1838⟩,⟨Z2620,Z6858,Z2620,Z2620⟩⟩,⟨⟨Z334,Z4126,Z7823,Z334⟩,⟨(R u71 Z1158 71),Z5158,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z5677 u100 100),Z2052,Z2052⟩,⟨Z2884,(R Z7007 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z609,Z4655,Z609,Z609⟩,⟨(R Z1393 u75 75),Z5283,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2243,Z5766,Z2243,Z2243⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7261 u75 75),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z888,(R Z4965 u78 78),Z888,Z888⟩,⟨(R u65 Z1700 65),Z5392,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,Z5848,Z2432,Z2432⟩,⟨Z3524,(R Z7460 u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R Z7710 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5079,Z1044,Z1044⟩,⟨Z1909,Z5507,Z1909,Z1909⟩,⟨Z2668,(R Z6884 u75 75),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z4278,(R Z7850 u119 119),(R u71 Z366 71)⟩,⟨Z1209,Z5181,Z1209,Z1209⟩,⟨Z2083,(R Z5696 u100 100),Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7066 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z657,(R Z4905 u78 78),Z657,Z657⟩,⟨(R (R Z1471 u30 30) u61 61),Z5320,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2280,Z5783,Z2280,Z2280⟩,⟨Z3355,(R Z7287 u75 75),Z3355,Z3355⟩⟩,⟨⟨Z912,(R (R Z4999 u78 78) u100 100),Z912,Z912⟩,⟨Z1755,Z5410,Z1755,Z1755⟩,⟨Z2452,Z5868,Z2452,Z2452⟩,⟨Z3570,(R Z7520 u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7598,(R u1 Z13 1)⟩,⟨Z954,(R Z5020 u78 78),Z954,Z954⟩,⟨Z1791,(R Z5452 u100 100),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6764,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,Z3839,(R Z7781 u119 119),Z289⟩,⟨Z1079,Z5105,Z1079,Z1079⟩,⟨(R (R Z1974 u110 110) u118 118),Z5579,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2689,(R Z6913 u75 75),Z2689,Z2689⟩⟩,⟨⟨Z460,(R Z4474 u100 100),Z460,Z460⟩,⟨(R u121 Z1274 121),Z5206,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z5717,Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R (R Z7172 u116 116) u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4934 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,Z5363,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5812,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3425,Z7371,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R Z7631 u119 119),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z978 28),(R Z5039 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1826,Z5474,Z1826,Z1826⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6827 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3883,Z7799,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z5145,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R Z5665 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,Z6967,Z2826,Z2826⟩⟩,⟨⟨Z519,Z4586,Z519,Z519⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z2220,Z5752,Z2220,Z2220⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z7220 u75 75),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4952 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5380,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2411,Z5836,Z2411,Z2411⟩,⟨Z3491,Z7417,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R Z7676 u116 116),(R u65 Z67 65)⟩,⟨Z1008,(R Z5056 u78 78),Z1008,Z1008⟩,⟨Z1879,Z5493,Z1879,Z1879⟩,⟨Z2635,Z6864,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z338 7),Z4177,(R Z7828 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5164,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z5684 u100 100),Z2058,Z2058⟩,⟨(R (R Z2899 u54 54) u64 64),Z7023,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z625,Z4687,Z625,Z625⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5301,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2248,Z5770,Z2248,Z2248⟩,⟨Z3320,(R Z7266 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z894,(R Z4973 u78 78),Z894,Z894⟩,⟨Z1706,Z5396,Z1706,Z1706⟩,⟨Z2437,Z5852,Z2437,Z2437⟩,⟨Z3530,Z7475,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z164,Z3809,(R Z7721 u116 116),Z164⟩,⟨Z1049,Z5083,Z1049,Z1049⟩,⟨(R Z1920 u69 69),Z5540,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2672,Z6888,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z370 71),Z4295,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,Z5186,Z1221,Z1221⟩,⟨(R u121 Z2112 121),(R Z5701 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z7089,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z705,(R Z4910 u78 78),Z705,Z705⟩,⟨(R u94 Z1478 94),Z5324,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2289 u100 100),Z5787,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3373,Z7299,Z3373,Z3373⟩⟩,⟨⟨Z916,(R Z5003 u78 78),Z916,Z916⟩,⟨(R Z1759 u100 100),Z5415,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2461,Z5872,Z2461,Z2461⟩,⟨Z3593,Z7534,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,Z7606,(R u1 Z17 1)⟩,⟨Z966,(R Z5026 u78 78),Z966,Z966⟩,⟨(R Z1813 u100 100),Z5462,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2541 121),Z6787,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z7786 u119 119),(R Z296 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5127 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5584,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,Z6928,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z469 76),(R Z4495 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),Z5213,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5727,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3056 121),(R Z7184 u75 75),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4940 u78 78) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1592,Z5367,Z1592,Z1592⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5817,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3441,Z7385,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R Z7641 u116 116),(R u1 Z38 1)⟩,⟨Z982,(R Z5043 u78 78),Z982,Z982⟩,⟨Z1830,Z5479,Z1830,Z1830⟩,⟨Z2596,Z6850,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),Z3955,Z7808,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5150,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5669 u100 100),Z2030,Z2030⟩,⟨Z2839,Z6978,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z590 76),Z4614,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1358,Z5269,Z1358,Z1358⟩,⟨Z2232,Z5756,Z2232,Z2232⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7227 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4957 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5384,Z1659,Z1659⟩,⟨Z2423,Z5840,Z2423,Z2423⟩,⟨Z3501,Z7441,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R (R Z7687 u116 116) u119 119),(R u65 Z71 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5066,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1895,Z5498,Z1895,Z1895⟩,⟨Z2659,(R Z6872 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z4235,(R (R Z7832 u116 116) u119 119),(R u7 Z342 7)⟩,⟨(R u32 Z1193 32),Z5171,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2071,(R Z5688 u100 100),Z2071,Z2071⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z7032 u116 116),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z644,Z4703,Z644,Z644⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5310,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2256,Z5774,Z2256,Z2256⟩,⟨Z3326,(R Z7275 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z903,(R Z4978 u78 78),Z903,Z903⟩,⟨Z1720,Z5401,Z1720,Z1720⟩,⟨Z2441,Z5857,Z2441,Z2441⟩,⟨Z3546,(R (R Z7488 u116 116) u119 119),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3823,(R Z7728 u116 116),(R u76 Z184 76)⟩,⟨Z1056,Z5087,Z1056,Z1056⟩,⟨Z1924,Z5544,Z1924,Z1924⟩,⟨Z2676,Z6893,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),Z5191,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2121 121),(R Z5705 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z7112,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z714 7),(R Z4915 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,Z5338,Z1485,Z1485⟩,⟨Z2310,Z5793,Z2310,Z2310⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩,⟨⟨Z935,(R Z5008 u78 78),Z935,Z935⟩,⟨Z1763,Z5425,Z1763,Z1763⟩,⟨(R Z2479 u64 64),Z6717,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3609,(R Z7551 u119 119),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7616 u116 116),(R u65 Z22 65)⟩,⟨Z970,(R Z5031 u78 78),Z970,Z970⟩,⟨Z1817,Z5466,Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z6800,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3863,(R Z7790 u119 119),(R u7 Z304 7)⟩,⟨(R u94 Z1104 94),(R Z5132 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1990 7),(R Z5655 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6942,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z481 76),Z4535,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1291 28),Z5225,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2190,Z5732,Z2190,Z2190⟩,⟨(R u121 Z3060 121),(R Z7198 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z811,(R Z4944 u78 78),Z811,Z811⟩,⟨Z1598,Z5372,Z1598,Z1598⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5821,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3447,Z7392,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3755,(R Z7659 u119 119),(R u1 Z42 1)⟩,⟨Z986,(R Z5047 u78 78),Z986,Z986⟩,⟨Z1834,Z5484,Z1834,Z1834⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6854 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4103 u78 78),(R Z7815 u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5154,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,(R Z5673 u100 100),Z2042,Z2042⟩,⟨Z2849,(R Z6990 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),Z4642,(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5274,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2239 u75 75),Z5760,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7244 u75 75),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z877,(R Z4961 u78 78),Z877,Z877⟩,⟨(R u65 Z1692 65),Z5388,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z5844,Z2428,Z2428⟩,⟨Z3517,Z7455,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3793,Z7701,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z1900,Z5503,Z1900,Z1900⟩,⟨(R Z2663 u116 116),Z6878,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4258,(R Z7844 u116 116),(R u71 Z362 71)⟩,⟨Z1198,Z5175,Z1198,Z1198⟩,⟨(R Z2078 u100 100),(R Z5692 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2941 57),(R (R Z7051 u75 75) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4723,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨(R u76 Z2272 76),Z5779,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3341,(R Z7279 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z908,(R (R Z4994 u78 78) u100 100),Z908,Z908⟩,⟨Z1729,Z5406,Z1729,Z1729⟩,⟨Z2448,Z5861,Z2448,Z2448⟩,⟨Z3563,Z7506,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,Z7771,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,Z5093,Z1067,Z1067⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨Z2680,Z6897,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z4342,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5709,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z7143 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5355 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2336,Z5797,Z2336,Z2336⟩,⟨Z3388,Z7328,Z3388,Z3388⟩⟩,⟨⟨Z942,(R Z5012 u78 78),Z942,Z942⟩,⟨Z1770,Z5430,Z1770,Z1770⟩,⟨Z2498,Z6732,Z2498,Z2498⟩,⟨Z3614,(R Z7555 u116 116),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7582,(R u1 Z6 1)⟩,⟨Z948,(R Z5017 u78 78),Z948,Z948⟩,⟨Z1787,(R Z5448 u100 100),Z1787,Z1787⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6758 u75 75),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z269,Z3833,Z7778,Z269⟩,⟨(R Z1075 u69 69),Z5099,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1963,Z5570,Z1963,Z1963⟩,⟨Z2685,(R Z6905 u75 75),Z2685,Z2685⟩⟩,⟨⟨Z446,Z4403,Z446,Z446⟩,⟨(R u121 Z1268 121),Z5202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2147 46),Z5714,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3033 57),(R Z7162 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4929 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1557 32),(R Z5360 u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5805,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3418,Z7364,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7622 u119 119),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),(R Z5036 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨Z2570,(R Z6816 u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z314 7),Z3880,(R Z7795 u119 119),(R u7 Z314 7)⟩,⟨Z1114,Z5141,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5661 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6955,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4571,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,(R Z5256 u100 100),Z1322,Z1322⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7209 u75 75),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4949 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u96 96),Z5377,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2404,Z5831,Z2404,Z2404⟩,⟨Z3472,Z7405,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R Z7672 u119 119),(R u65 Z64 65)⟩,⟨Z997,(R Z5052 u78 78),Z997,Z997⟩,⟨Z1839,Z5490,Z1839,Z1839⟩,⟨Z2623,Z6859,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z4130,(R Z7825 u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5159,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,(R Z5678 u100 100),Z2053,Z2053⟩,⟨Z2885,(R Z7008 u119 119),Z2885,Z2885⟩⟩,⟨⟨Z615,Z4666,Z615,Z615⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5290,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2244,Z5767,Z2244,Z2244⟩,⟨Z3317,(R Z7262 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z890,(R Z4969 u78 78),Z890,Z890⟩,⟨(R u65 Z1701 65),Z5393,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2433,Z5849,Z2433,Z2433⟩,⟨Z3525,(R Z7467 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3803,Z7714,Z141⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨Z1911,Z5508,Z1911,Z1911⟩,⟨Z2669,Z6885,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z367 71),Z4282,(R (R Z7851 u116 116) u119 119),(R u71 Z367 71)⟩,⟨Z1212,Z5182,Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R Z5698 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7074,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4906 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5321,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2281 76),Z5784,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3357,(R (R Z7288 u75 75) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z913,(R (R Z5000 u78 78) u100 100),Z913,Z913⟩,⟨Z1756,Z5412,Z1756,Z1756⟩,⟨Z2453,Z5869,Z2453,Z2453⟩,⟨Z3586,Z7531,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7599,(R u1 Z14 1)⟩,⟨Z958,(R Z5021 u78 78),Z958,Z958⟩,⟨Z1802,Z5454,Z1802,Z1802⟩,⟨(R u57 Z2518 57),Z6773,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,Z3841,Z7782,Z292⟩,⟨Z1082,Z5108,Z1082,Z1082⟩,⟨(R (R Z1975 u110 110) u118 118),Z5580,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2690,Z6924,Z2690,Z2690⟩⟩,⟨⟨(R Z461 u12 12),(R Z4486 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1276 121),Z5208,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5718,Z2171,Z2171⟩,⟨(R u121 Z3047 121),(R Z7173 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z758,(R Z4935 u78 78),Z758,Z758⟩,⟨Z1579,Z5364,Z1579,Z1579⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5814,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3427,Z7377,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R (R Z7632 u116 116) u119 119),Z35⟩,⟨(R u28 Z979 28),(R Z5040 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1827,Z5476,Z1827,Z1827⟩,⟨(R Z2584 u58 58),(R Z6837 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R Z7801 u116 116),(R u71 Z319 71)⟩,⟨Z1129,Z5146,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5666 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2827,(R Z6969 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z583 76),Z4590,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1346 28),Z5263,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2221,Z5753,Z2221,Z2221⟩,⟨Z3211,(R Z7221 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4954 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1614 32),Z5381,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2413,Z5837,Z2413,Z2413⟩,⟨Z3495,Z7419,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R Z7677 u119 119),(R u65 Z68 65)⟩,⟨(R Z1017 u92 92),Z5057,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1885,Z5494,Z1885,Z1885⟩,⟨Z2637,Z6865,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z339 7),Z4182,(R Z7829 u119 119),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5165,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R Z5685 u100 100),Z2059,Z2059⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7025 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z637,Z4695,Z637,Z637⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5302,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2250,Z5771,Z2250,Z2250⟩,⟨Z3321,(R (R Z7270 u75 75) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z897,(R Z4974 u78 78),Z897,Z897⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨Z2438,Z5854,Z2438,Z2438⟩,⟨Z3531,(R Z7477 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3818,(R Z7725 u116 116),(R Z165 u12 12)⟩,⟨Z1050,Z5084,Z1050,Z1050⟩,⟨(R Z1921 u69 69),Z5541,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2673,Z6889,Z2673,Z2673⟩⟩,⟨⟨Z386,Z4298,Z386,Z386⟩,⟨Z1224,Z5188,Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z5702 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z7093 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4911 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1479 94),Z5325,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩,⟨⟨Z917,(R Z5005 u78 78),Z917,Z917⟩,⟨(R Z1760 u100 100),Z5417,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,⟨Z3594,Z7536,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7612,(R u1 Z18 1)⟩,⟨Z967,(R Z5027 u78 78),Z967,Z967⟩,⟨(R Z1814 u100 100),Z5463,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3860,Z7787,(R (R Z297 u69 69) u78 78)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5128 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5586,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z6938,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z470 76),(R Z4506 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1282,Z5215,Z1282,Z1282⟩,⟨(R (R Z2187 u110 110) u122 122),Z5729,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3057 121),(R Z7185 u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4941 u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1594,Z5368,Z1594,Z1594⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5818,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3443,(R Z7386 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,Z7652,(R u1 Z39 1)⟩,⟨Z983,(R Z5044 u78 78),Z983,Z983⟩,⟨Z1831,Z5480,Z1831,Z1831⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6851,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4058 u78 78),(R Z7810 u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5151,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,(R Z5670 u100 100),Z2032,Z2032⟩,⟨Z2842,(R Z6980 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),Z4615,(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨Z2236,Z5757,Z2236,Z2236⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7232 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z859,(R Z4958 u78 78),Z859,Z859⟩,⟨(R u1 Z1663 1),Z5385,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2424,Z5841,Z2424,Z2424⟩,⟨Z3503,(R Z7442 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3787,Z7697,Z87⟩,⟨(R (R Z1021 u92 92) u116 116),Z5067,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1897,Z5500,Z1897,Z1897⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z6873 u119 119),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z343 7),Z4247,Z7837,(R u7 Z343 7)⟩,⟨Z1194,Z5172,Z1194,Z1194⟩,⟨Z2072,(R Z5689 u100 100),Z2072,Z2072⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R Z7036 u116 116) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4706,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u28 Z1409 28),Z5312,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2259,Z5776,Z2259,Z2259⟩,⟨Z3327,(R (R Z7276 u75 75) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z904,(R (R Z4991 u78 78) u100 100),Z904,Z904⟩,⟨Z1723,Z5402,Z1723,Z1723⟩,⟨Z2443,Z5858,Z2443,Z2443⟩,⟨Z3547,Z7490,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3824,(R Z7731 u119 119),(R Z190 u100 100)⟩,⟨Z1058,(R Z5090 u100 100),Z1058,Z1058⟩,⟨Z1925,Z5546,Z1925,Z1925⟩,⟨Z2677,Z6894,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),Z5192,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),(R Z5706 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),(R Z7116 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4916 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R Z5352 u100 100),Z1487,Z1487⟩,⟨(R Z2321 u61 61),Z5794,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩,⟨⟨Z938,(R Z5009 u78 78),Z938,Z938⟩,⟨(R Z1764 u100 100),Z5426,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2485,Z6719,Z2485,Z2485⟩,⟨Z3610,Z7552,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7618,(R u65 Z23 65)⟩,⟨Z971,(R Z5032 u78 78),Z971,Z971⟩,⟨Z1819,Z5467,Z1819,Z1819⟩,⟨(R u121 Z2550 121),(R Z6804 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3864,Z7791,(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),(R Z5133 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1992 7),(R Z5656 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6945 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),Z4547,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1302 28),Z5233,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2194,Z5734,Z2194,Z2194⟩,⟨Z3069,(R (R Z7200 u75 75) u116 116),Z3069,Z3069⟩⟩,⟨⟨(R u1 Z814 1),(R Z4945 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u96 96),Z5373,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u46 Z2370 46),Z5822,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3452,(R Z7393 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7661,(R u1 Z43 1)⟩,⟨(R u28 Z987 28),(R Z5048 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1835,Z5485,Z1835,Z1835⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6855 u119 119),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4113 u78 78),(R Z7816 u119 119),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z5155,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R Z5674 u100 100),Z2044,Z2044⟩,⟨Z2850,Z7001,Z2850,Z2850⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),Z4643,(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5275,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2240 u75 75),Z5761,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z7246 u75 75) u116 116),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z879,(R Z4962 u78 78),Z879,Z879⟩,⟨(R u65 Z1694 65),Z5389,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z5845,Z2429,Z2429⟩,⟨Z3519,Z7457,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3795,Z7702,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R Z5076 u100 100),Z1030,Z1030⟩,⟨Z1902,Z5504,Z1902,Z1902⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6879 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4266 u100 100),(R Z7846 u116 116),(R u71 Z363 71)⟩,⟨(R u32 Z1200 32),Z5176,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2079 u100 100),(R Z5693 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2945 57),Z7060,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z651 u69 69),Z4730,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1461,Z5317,Z1461,Z1461⟩,⟨Z2274,Z5780,Z2274,Z2274⟩,⟨Z3351,(R Z7280 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z909,(R (R Z4995 u78 78) u100 100),Z909,Z909⟩,⟨Z1743,Z5407,Z1743,Z1743⟩,⟨Z2449,Z5862,Z2449,Z2449⟩,⟨Z3564,Z7508,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,Z7772,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u69 69),Z5094,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1947 u54 54),Z5557,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2681,Z6898,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z430 65),Z4346,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,Z5710,Z2131,Z2131⟩,⟨(R u57 Z3029 57),Z7146,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4921 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5356 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2339,Z5799,Z2339,Z2339⟩,⟨Z3390,Z7337,Z3390,Z3390⟩⟩,⟨⟨Z943,(R Z5013 u78 78),Z943,Z943⟩,⟨Z1771,(R Z5444 u100 100),Z1771,Z1771⟩,⟨(R (R Z2501 u110 110) u128 128),Z6733,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3617,(R Z7560 u119 119),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7586 u116 116),(R u1 Z7 1)⟩,⟨Z950,(R Z5018 u78 78),Z950,Z950⟩,⟨Z1788,(R Z5449 u100 100),Z1788,Z1788⟩,⟨Z2507,(R Z6760 u75 75),Z2507,Z2507⟩⟩,⟨⟨Z270,Z3835,Z7779,Z270⟩,⟨Z1076,Z5100,Z1076,Z1076⟩,⟨(R (R Z1971 u110 110) u118 118),Z5575,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2686,(R Z6906 u75 75),Z2686,Z2686⟩⟩,⟨⟨Z457,Z4414,Z457,Z457⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2154 46),Z5715,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3034 57),Z7167,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4931 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1560 32),(R Z5361 u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2347 u125 125),Z5809,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7366,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7628 u116 116),(R u65 Z32 65)⟩,⟨Z976,(R Z5037 u78 78),Z976,Z976⟩,⟨Z1824,Z5472,Z1824,Z1824⟩,⟨Z2576,Z6818,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R (R Z7796 u116 116) u119 119),(R u7 Z315 7)⟩,⟨(R u94 Z1116 94),Z5142,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2007 71),(R Z5663 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6957 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z4582,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u94 Z1331 94),Z5258,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2216,Z5748,Z2216,Z2216⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7211 u75 75),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4950 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1605,Z5378,Z1605,Z1605⟩,⟨Z2406,Z5833,Z2406,Z2406⟩,⟨Z3488,(R Z7409 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,Z7673,(R u65 Z65 65)⟩,⟨Z999,(R Z5053 u78 78),Z999,Z999⟩,⟨Z1842,Z5491,Z1842,Z1842⟩,⟨Z2632,(R Z6861 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z4131,(R Z7826 u119 119),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5160,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R Z5679 u100 100),Z2054,Z2054⟩,⟨Z2888,Z7018,Z2888,Z2888⟩⟩,⟨⟨Z620,Z4667,Z620,Z620⟩,⟨(R u28 Z1396 28),Z5293,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2245,Z5768,Z2245,Z2245⟩,⟨Z3318,(R (R Z7263 u75 75) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z891,(R Z4971 u78 78),Z891,Z891⟩,⟨(R u65 Z1703 65),Z5394,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2434,Z5850,Z2434,Z2434⟩,⟨Z3527,Z7470,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3805,(R Z7716 u116 116),(R Z162 u12 12)⟩,⟨Z1047,Z5081,Z1047,Z1047⟩,⟨Z1914,(R Z5522 u100 100),Z1914,Z1914⟩,⟨Z2670,Z6886,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z368 71),Z4286,(R (R Z7852 u116 116) u119 119),(R u71 Z368 71)⟩,⟨Z1215,Z5184,Z1215,Z1215⟩,⟨(R u57 Z2089 57),(R Z5699 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7075,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z663,(R Z4907 u78 78),Z663,Z663⟩,⟨(R u94 Z1475 94),Z5322,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u76 Z2284 76),Z5785,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3359,(R (R (R Z7292 u75 75) u116 116) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z914,(R (R Z5001 u78 78) u100 100),Z914,Z914⟩,⟨Z1757,Z5413,Z1757,Z1757⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨Z3589,Z7532,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,Z7602,(R u1 Z15 1)⟩,⟨Z961,(R Z5022 u78 78),Z961,Z961⟩,⟨Z1803,Z5456,Z1803,Z1803⟩,⟨(R u121 Z2535 121),Z6775,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3854,Z7783,(R (R Z294 u69 69) u78 78)⟩,⟨Z1088,Z5113,Z1088,Z1088⟩,⟨(R (R Z1976 u110 110) u118 118),Z5581,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2691,Z6925,Z2691,Z2691⟩⟩,⟨⟨(R Z462 u12 12),(R Z4490 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),Z5211,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5723,Z2177,Z2177⟩,⟨(R u121 Z3048 121),(R Z7179 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4936 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1590,Z5365,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5815,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3428,Z7383,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7637,(R u1 Z36 1)⟩,⟨Z980,(R Z5041 u78 78),Z980,Z980⟩,⟨Z1828,Z5477,Z1828,Z1828⟩,⟨(R (R Z2585 u54 54) u58 58),Z6848,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3886,Z7803,(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5148,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5667 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z6975,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z585 76),Z4594,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1347 28),Z5266,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,Z5754,Z2223,Z2223⟩,⟨Z3231,(R (R Z7225 u75 75) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z853 65),(R Z4955 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5382,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2418,Z5838,Z2418,Z2418⟩,⟨Z3498,(R Z7421 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,Z7682,(R u65 Z69 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5058,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1893,Z5496,Z1893,Z1893⟩,⟨Z2638,(R Z6867 u116 116),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z340 7),Z4183,(R Z7830 u116 116),(R u7 Z340 7)⟩,⟨(R Z1177 u119 119),Z5166,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2064,(R Z5686 u100 100),Z2064,Z2064⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7029 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z638,Z4699,Z638,Z638⟩,⟨(R u28 Z1403 28),Z5305,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2253,Z5772,Z2253,Z2253⟩,⟨Z3322,(R Z7272 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z899,(R Z4976 u78 78),Z899,Z899⟩,⟨Z1715,Z5398,Z1715,Z1715⟩,⟨Z2439,Z5855,Z2439,Z2439⟩,⟨Z3534,(R Z7484 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3821,(R Z7726 u119 119),(R Z166 u12 12)⟩,⟨Z1053,Z5085,Z1053,Z1053⟩,⟨(R Z1922 u69 69),Z5542,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2674,Z6890,Z2674,Z2674⟩⟩,⟨⟨Z387,Z4306,Z387,Z387⟩,⟨Z1227,Z5189,Z1227,Z1227⟩,⟨(R u121 Z2117 121),(R Z5703 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7101,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4913 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1481 94),Z5326,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u46 Z2297 46),Z5790,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3376,Z7301,Z3376,Z3376⟩⟩,⟨⟨Z924,(R Z5006 u78 78),Z924,Z924⟩,⟨(R Z1761 u100 100),Z5421,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u46 Z2469 46),Z6715,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3596,(R Z7537 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7614,(R u65 Z19 65)⟩,⟨Z968,(R Z5029 u78 78),Z968,Z968⟩,⟨(R Z1815 u100 100),Z5464,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2544 121),Z6794,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3861,Z7788,(R (R Z298 u69 69) u78 78)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5129 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5653 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6939,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z476,(R Z4507 u100 100),Z476,Z476⟩,⟨Z1288,Z5220,Z1288,Z1288⟩,⟨(R (R Z2188 u110 110) u122 122),Z5730,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7193 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z802 76),(R Z4942 u78 78),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1595,Z5369,Z1595,Z1595⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5819,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3445,(R Z7387 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,Z7654,(R u1 Z40 1)⟩,⟨(R u28 Z984 28),(R Z5045 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1832,Z5481,Z1832,Z1832⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6852,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4062 u78 78),(R Z7811 u119 119),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5152,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R Z5671 u100 100),Z2036,Z2036⟩,⟨Z2843,Z6983,Z2843,Z2843⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z4619,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨(R Z2237 u75 75),Z5758,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7234 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z864,(R Z4959 u78 78),Z864,Z864⟩,⟨(R u1 Z1672 1),Z5386,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2425,Z5842,Z2425,Z2425⟩,⟨Z3505,Z7453,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5071,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1898,Z5501,Z1898,Z1898⟩,⟨(R (R Z2661 u116 116) u119 119),Z6874,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4254,(R Z7839 u119 119),(R u7 Z344 7)⟩,⟨Z1195,Z5173,Z1195,Z1195⟩,⟨Z2076,(R Z5690 u100 100),Z2076,Z2076⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z7047 u75 75),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4707,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5313,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2269,Z5777,Z2269,Z2269⟩,⟨Z3328,(R (R Z7277 u75 75) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z905,(R (R Z4992 u78 78) u100 100),Z905,Z905⟩,⟨Z1724,Z5403,Z1724,Z1724⟩,⟨Z2444,Z5859,Z2444,Z2444⟩,⟨Z3550,Z7495,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R (R Z7732 u116 116) u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z5091,Z1060,Z1060⟩,⟨Z1928,Z5548,Z1928,Z1928⟩,⟨Z2678,Z6895,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),Z5193,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),(R Z5707 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z7126 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4917 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),(R Z5353 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z5795,Z2332,Z2332⟩,⟨Z3385,Z7316,Z3385,Z3385⟩⟩,⟨⟨Z940,(R Z5010 u78 78),Z940,Z940⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨Z2487,Z6720,Z2487,Z2487⟩,⟨Z3611,Z7553,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,Z7619,(R u65 Z25 65)⟩,⟨(R u28 Z972 28),(R Z5033 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1820,Z5468,Z1820,Z1820⟩,⟨(R u121 Z2551 121),Z6807,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R Z7792 u116 116),(R u7 Z306 7)⟩,⟨Z1108,(R Z5135 u100 100),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z5657 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z6948,Z2764,Z2764⟩⟩,⟨⟨Z486,Z4554,Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z5234,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,Z5736,Z2196,Z2196⟩,⟨Z3071,(R Z7203 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z817 1),(R Z4946 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1601 u96 96),Z5374,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2401,Z5826,Z2401,Z2401⟩,⟨Z3469,(R (R Z7397 u116 116) u119 119),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R Z7665 u116 116),(R u1 Z44 1)⟩,⟨(R u28 Z988 28),(R Z5049 u78 78),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1836,Z5486,Z1836,Z1836⟩,⟨Z2613,Z6856,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),(R Z4114 u78 78),(R (R Z7817 u116 116) u119 119),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5156,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R Z5675 u100 100),Z2047,Z2047⟩,⟨Z2851,Z7003,Z2851,Z2851⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4646,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5276,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2241 u75 75),Z5762,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7258 u75 75),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z882,(R Z4963 u78 78),Z882,Z882⟩,⟨(R u65 Z1695 65),Z5390,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2430,Z5846,Z2430,Z2430⟩,⟨Z3521,Z7458,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,(R Z7703 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5077,Z1032,Z1032⟩,⟨Z1903,Z5505,Z1903,Z1903⟩,⟨(R Z2665 u119 119),(R Z6881 u116 116),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4270,(R (R Z7848 u116 116) u119 119),(R u71 Z364 71)⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨(R Z2081 u100 100),(R Z5694 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2946 57),Z7061,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z653,Z4731,Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z5318,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2275 76),Z5781,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3352,(R (R Z7281 u75 75) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z910,(R (R Z4996 u78 78) u100 100),Z910,Z910⟩,⟨Z1744,Z5408,Z1744,Z1744⟩,⟨Z2450,Z5864,Z2450,Z2450⟩,⟨Z3566,(R Z7510 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3829,(R Z7774 u116 116),Z247⟩,⟨(R Z1072 u69 69),Z5096,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1951,Z5559,Z1951,Z1951⟩,⟨Z2682,(R Z6899 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z431 65),Z4351,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z7150 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4922 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5357 u100 100),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5800,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,Z7347,Z3412,Z3412⟩⟩,⟨⟨Z944,(R Z5014 u78 78),Z944,Z944⟩,⟨Z1773,(R Z5445 u100 100),Z1773,Z1773⟩,⟨(R (R Z2503 u110 110) u128 128),Z6742,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3619,Z7561,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37099 ok37099)
