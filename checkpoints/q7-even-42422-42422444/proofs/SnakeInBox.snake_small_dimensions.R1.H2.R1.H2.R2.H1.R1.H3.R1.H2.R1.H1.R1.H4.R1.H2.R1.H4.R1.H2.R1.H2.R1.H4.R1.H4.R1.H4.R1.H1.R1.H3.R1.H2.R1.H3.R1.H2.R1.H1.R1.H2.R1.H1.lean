import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 8486421102795223040044) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1103503964429336596) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 7674674278363839266836) (lf 15772442819) (lf 15772442819))) (node (node (lf 9664798852) (lf 94567060717612) (lf 9664798852) (lf 9664798852)) (node (lf 8633859947400709554314) (lf 1053941277307781172) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 1103503967650562116) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 6789149506826970382372) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 8456699915) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 119855223881800) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 972852292208558088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735103) (lf 8781623064364780814404) (lf 8523735103) (lf 8523735103))) (node (node (lf 3825475605) (lf 100060390408232) (lf 3825475605) (lf 3825475605)) (node (lf 12886417588) (lf 1026940569861783642) (lf 12886417588) (lf 12886417588)) (node (lf 1794139) (lf 6789077436038792790028) (lf 1794139) (lf 1794139)) (lf 3375405))) (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1026915281496997932) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 134702522892320) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 738672804677025814) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 86321394720901) (lf 105562445381696) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062946280693907620) (lf 8265105215404137693238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 16040960177) (lf 7969876235535350530084) (lf 16040960177) (lf 16040960177))) (node (node (lf 12013756563) (lf 810733703289798684) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 963882478497087564) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 6494019600652427411464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251)) (node (node (lf 14698127515) (lf 112158239719464) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 1053967665184194660) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 7969786150348663422988) (lf 53332690034775) (lf 53332690034775)) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 30239321546787) (lf 8412580087702768582708) (lf 30239321546787) (lf 30239321546787)) (node (lf 50033081294923) (lf 1103512761596231716) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 7231889371298733047830) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 112159246712908) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 8412634137495366893632) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 7453151213295266594824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 8781478932684030279718) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 918820093944234012) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 112158642733132) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 8191237149027105013768) (lf 135804653068439) (lf 135804653068439)) (lf 3326223)) (node (node (lf 10537353356) (lf 126451891093544) (lf 10537353356) (lf 10537353356)) (node (lf 12953518256) (lf 1103490769484300296) (lf 12953518256) (lf 12953518256)) (node (lf 8265145767599913156766) (lf 7305586274501646270484) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293511))) (node (node (node (lf 188423) (lf 85770967646236) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 954862085505450036) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478226456714) (lf 1103496269726875696) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690250) (lf 747687700647411744) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433759) (lf 1026943869403299936) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 1053947873974894656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430150867) (lf 7969669054559328321544) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 8781623053369664536624) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 85770363666460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639543) (lf 116556689244244) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 6051198665889813790732) (lf 8120901719) (lf 8120901719)) (lf 3211553)) (node (node (lf 14966579355) (lf 819749698234925100) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1103490769752735756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062288) (lf 828743699054985236) (lf 123709958062288) (lf 123709958062288)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 8634031084182186917932) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1103486372377247766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848542276) (lf 7453367392674450538516) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 1026919680415924276) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8265006136212335362102) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1103500669249847366) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584176538449985582) (lf 8191102056431446442020) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14027202705) (lf 1026906483658653724) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1053967664244621384) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 6789140484234552836104) (lf 117112149942421) (lf 117112149942421)) (lf 1040481)) (node (node (lf 5973155861) (lf 100063611633704) (lf 5973155861) (lf 5973155861)) (node (lf 12013887643) (lf 1053962167626055770) (lf 12013887643) (lf 12013887643)) (node (lf 1558297154224209946) (lf 6789095450437302304780) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506477))) (node (node (node (lf 1597575) (lf 3260783) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 1053936879261270060) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 134704670638112) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 972859988789952534) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 112159246352456) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 981884782781349942) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 7453115184498247565320) (lf 16040730831) (lf 16040730831)) (node (lf 1941681) (lf 7969930278730879074340) (lf 1941681) (lf 1941681))) (node (node (lf 3557007381) (lf 7527136358968959959068) (lf 3557007381) (lf 3557007381)) (node (lf 30239992635415) (lf 8412724216084984234060) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 7231916385199915925512) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 8043492070650799079562) (lf 1026937269984591912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 126452293894246) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451359) (lf 8191210129628363997196) (lf 69825364451359) (lf 69825364451359)) (lf 3277119))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 954862082686779444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1103489671985922086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1884388) (lf 7969822184643240591382) (lf 1884388) (lf 1884388))) (node (node (lf 81605370723245044590002182) (lf 1053958870097805396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 954868682172563520) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 8781316786604770230280) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 7674737338654227218470) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 954848890963263516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 981901275053113428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8191246156226359771144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 2214846491) (lf 6715425585324827770924) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1103503963624030216) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 8191029990041315360788) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162443))) (node (node (node (lf 1237127) (lf 94567328481320) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 8486484157588052852788) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388921925) (lf 1103489673193881656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 792724797103849504) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 123154631426144) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 112158239719496) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 7305604282303086018568) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 8781532985775163473976) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551422750854) (lf 1008900880973791272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 8412724221582542372950) (lf 3825639465) (lf 3825639465)) (node (lf 66526426865737) (lf 6789068428839538032652) (lf 66526426865737) (lf 66526426865737)) (lf 3195173)) (node (node (lf 2214846493) (lf 8633941012189639344172) (lf 2214846493) (lf 2214846493)) (node (lf 55531042054213) (lf 134700106776596) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101264080) (lf 972858889278324756) (lf 15101264080) (lf 15101264080)) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 963864886713696300) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1103500666028621846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848296484) (lf 7674737328758622568468) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 98965107228724) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 864791192469504054) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1103500669920936016) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 7305703376888051138596) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 126452293746760) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098995421161226388) (lf 7969732104954111623176) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 794689)) (node (node (lf 5973155849) (lf 105561572507688) (lf 5973155849) (lf 5973155849)) (node (lf 11946770586) (lf 1026943868799320160) (lf 11946770586) (lf 11946770586)) (node (lf 122610245066907) (lf 7674584201973245181964) (lf 122610245066907) (lf 122610245066907)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 7896026217641687826484) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 1103478676735262756) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 7231862349700968775702) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552966797) (lf 123154362794056) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1026920779055136822) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 5682263782215928414216) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 7969786164642314584102) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 864776898415689756) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 1008918475173527628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 7231952413996934955016) (lf 135804250415303) (lf 135804250415303)) (lf 3260685)) (node (node (lf 15944730714125) (lf 117656200593448) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 1103464381204840456) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195735) (lf 7674737324360576057356) (lf 123710025195735) (lf 123710025195735)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 7822338320538517733428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 1103503965637296166) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 7969876227838769135638) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 1035945571099918422) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8412697187890150195264) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 6272568599774962565128) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 7969849220534656024624) (lf 1728691) (lf 1728691))) (node (node (lf 3691175955) (lf 981870488727535644) (lf 3691175955) (lf 3691175955)) (node (lf 31339772813353) (lf 1008922873220038740) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 7969930263337716285448) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 2080595991) (lf 8043591158634331406380) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1103466580496564236) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 6493947549655459119124) (lf 53332690018337) (lf 53332690018337)) (lf 3342667))) (node (node (node (lf 2751602697) (lf 117656804573224) (lf 2751602697) (lf 2751602697)) (node (lf 10994736874783047434250) (lf 1008905280631341108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495239061920104516) (lf 1103503966845255736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 909834881834975264) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 125353654681700) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 116556286296136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 8191047997842755108872) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7969930289725995352120) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972877333) (lf 864790088797028392) (lf 5972877333) (lf 5972877333)) (node (lf 66524816023593) (lf 1026938371241181270) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 7453151215494289850380) (lf 6510288969) (lf 6510288969)) (lf 3260711)) (node (node (lf 53330676293661) (lf 954857684640268332) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1103478675661520916) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 7231862348601457147924) (lf 7181492323) (lf 7181492323)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8486511174787770613804) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 1103472078994309146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909316706469) (lf 8191264177221939052564) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 100064618856502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 918834387595395126) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 1103512765085892696) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7969822192339821985828) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 7527082315773431414812) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8265096220299510841420) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7231871349203642138632) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 8053653544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 1053965466563592288) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244826) (lf 6789149493632830849036) (lf 122060489244826) (lf 122060489244826)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 864790089333997620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460469257547055112) (lf 1103490771363348516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 8781388851895389683734) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 9060728904) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 100064014827574) (lf 4228243495) (lf 4228243495)) (node (lf 44535523156041) (lf 6493920521460625080328) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 7453313359374526644262) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 1008892084880998428) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 1035940072535146572) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 7305793433487435923464) (lf 122609976631447) (lf 122609976631447)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 123153356161064) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 1103475376321282056) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025162911) (lf 6272568606372032331796) (lf 123710025162911) (lf 123710025162911)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 8265096207105371308084) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1103500667370799146) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 7674755344256643710998) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695883) (lf 119855828107354) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 1008911878103760960) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839167571) (lf 7231799291609604079624) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 7969876242132420296752) (lf 2007221) (lf 2007221))) (node (node (lf 5838921751) (lf 1026906485403975708) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 1035944470581657684) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 8781623031379431981064) (lf 5973401685) (lf 5973401685)) (lf 3473693)) (node (node (lf 6375596055) (lf 810742498980167724) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1103475376589717516) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 7674539170375017906196) (lf 53332287299617) (lf 53332287299617)) (lf 3490125))) (node (node (node (lf 79174032212100) (lf 8053391371) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000427) (lf 1026919679543509044) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1103500668712976446) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 936857579513495584) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 128651921129578) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 117655797940296) (lf 1482931) (lf 1482931)) (node (lf 48933972254741) (lf 828737101985218568) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264353848) (lf 7674755369545411149892) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3825393673) (lf 1008905279020367912) (lf 3825393673) (lf 3825393673)) (node (lf 105565532897460) (lf 117656200872022) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687700) (lf 8781316788803793485836) (lf 123159866687700) (lf 123159866687700)) (lf 3195179)) (node (node (lf 1335331) (lf 94566456295468) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 1103490770289606676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369789603) (lf 7305658332095684329492) (lf 15369789603) (lf 15369789603)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 8633995055385167888428) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 1103512760522489876) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442787) (lf 8191183112428646236180) (lf 15772442787) (lf 15772442787))) (node (node (lf 1138699) (lf 94566456066059) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 98964503199796) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1103512763743715396) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833839) (lf 7231871364596804927524) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940557) (lf 9329164408) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1053965465221333064) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 999873890375434248) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523604031) (lf 7969930297422576746566) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972959253) (lf 918834384642424872) (lf 5972959253) (lf 5972959253)) (node (lf 12819259563) (lf 1026940570264436826) (lf 12819259563) (lf 12819259563)) (node (lf 52232909840411) (lf 7231799293808627335180) (lf 52232909840411) (lf 52232909840411)) (lf 3391789))) (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1035922480349102124) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 134703328296992) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 747680004065984534) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95117487743109) (lf 105562176995392) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 963870383869182006) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 6493884492663606050824) (lf 14027448523) (lf 14027448523)) (node (lf 1958097) (lf 8191237164420267802660) (lf 1958097) (lf 1958097))) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296204436) (lf 963882478899740748) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 7231889363602151653384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 10671579283) (lf 112158642372648) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 1053967665586847844) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 7231952416195958210572) (lf 69825498701915) (lf 69825498701915)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 8633941016587685855284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 1103475378334548006) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 7231916392896497319958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 112158239719435) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 918839885153534016) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 7674512142180183867400) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 7305793449980110340134) (lf 2007251) (lf 2007251))) (node (node (lf 810733704834072708) (lf 918820094346887196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 8265105231896812109908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 8781532959386884407304) (lf 135804116066455) (lf 135804116066455)) (lf 3227925)) (node (node (lf 86321998758028) (lf 128650914381864) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1103492968507588616) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973726) (lf 7453160227091591118868) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342663))) (node (node (node (lf 319495) (lf 85769960259595) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 963869284357554228) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 1103500667773452336) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690218) (lf 792723697592205344) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 1053947874377547840) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 8191029983444245594120) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 7305793459875714990136) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 819749693805658152) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953542185) (lf 8412697199984778100822) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 6124985642184786214924) (lf 53332287332425) (lf 53332287332425)) (lf 3244321)) (node (node (lf 12819095703) (lf 819749698637578284) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1103496267310956556) (lf 1613893) (lf 1613893)) (node (lf 15101313240) (lf 882786895388737556) (lf 15101313240) (lf 15101313240)) (lf 3260753)))) (node (node (node (node (lf 548871) (lf 3440993) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 954857687056285740) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1103489670912180246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848542244) (lf 7674728321559367811092) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 98965107179572) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8412580088802280210486) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 1103503967784779846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503584176538181550126) (lf 7969759141945038684196) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 936845489248239752) (lf 85769960357916) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387139475112869924) (lf 125352379449416) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 7231862342004387381256) (lf 119311307415701) (lf 119311307415701)) (lf 1040449)) (node (node (lf 3825475593) (lf 100064014286888) (lf 3825475593) (lf 3825475593)) (node (lf 12752142506) (lf 1053962168028708954) (lf 12752142506) (lf 12752142506)) (node (lf 1558295504352788506) (lf 828739301008474124) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522861))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 94566456688684) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 134705073340448) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 6272631657866327261206) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552868493) (lf 117653516124167) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1008906380142968886) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 7674476113383164837896) (lf 13893198023) (lf 13893198023)) (node (lf 15906513073) (lf 6789167522324991524902) (lf 15906513073) (lf 15906513073))) (node (node (lf 5704491029) (lf 7822284264148849655836) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 8486511192379956658252) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 7305703361494888349704) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 1286173) (lf 116556286296104) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 128651317149802) (lf 12819292319) (lf 12819292319)) (node (lf 105784551419033653416149022) (lf 7305793435686459179020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326271))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 1008905279020531764) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1103490771497566246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7305793441184017317910) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 116557293224020) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 954868682575216704) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 5682272789415183171592) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 7969885243834116915238) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 954848891365916700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 981901275455766612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 8781541966586139164680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162395)) (node (node (lf 2214846487) (lf 7084360466799689891884) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 1103512759717183496) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 8781325800401094754324) (lf 1843297) (lf 1843297)) (lf 3195211))) (node (node (node (lf 1368199) (lf 98965375057960) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 981883682867068980) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1103490772705525816) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941739) (lf 828753594659684384) (lf 1941739) (lf 1941739))) (node (node (lf 1140957193) (lf 123154363039840) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 112158642372680) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 7453178234893030866952) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 7674737348549831868472) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780949) (lf 94566053412904) (lf 2214780949) (lf 2214780949)) (node (lf 66524279119913) (lf 1008923972329013334) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385289) (lf 7010429357724455305228) (lf 5973385289) (lf 5973385289)) (lf 3162407)) (node (node (lf 35736342749213) (lf 864785694508711980) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 1103472078591655956) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 999880487445200916) (lf 1859683) (lf 1859683)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 981879284820557868) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1103503964563554326) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676963) (lf 7969885233938512265236) (lf 15906676963) (lf 15906676963))) (node (node (lf 1663115) (lf 98964502642699) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 100063611781174) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1103503968455868496) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 7969786163542802956324) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 8486276978811053899804) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112755220) (lf 128650914381896) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098997070629994644) (lf 8781388844198808289288) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1729451534196670528)) (node (node (lf 10330573028833030733832) (lf 112155286896680) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 104465551409306) (lf 1035951067651424352) (lf 104465551409306) (lf 104465551409306)) (node (lf 122610245001371) (lf 7969732107153134878732) (lf 122610245001371) (lf 122610245001371)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 8412535051706494795828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852041) (lf 1103483074781839396) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 7453223278585886048278) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 125353386082376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035927977907241014) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 666607513789169672) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7010591501604692099110) (lf 974931) (lf 974931))) (node (node (lf 83418980840616371454885892) (lf 864776898818342940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 8634103159368411021388) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 7305739390291907379208) (lf 119311441649815) (lf 119311441649815)) (lf 3293453)) (node (node (lf 18143888187405) (lf 119854821228584) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953509409) (lf 134699301470216) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025195727) (lf 5682272796012252938260) (lf 123710025195727) (lf 123710025195727)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3178881) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 8633995059783214399540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 1103490771766001706) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545428901930) (lf 8191237156723686408214) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 117656804851798) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 981890279936835648) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 6493929528659879837704) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 7305793455477668479024) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838659603) (lf 1008892086491807772) (lf 5838659603) (lf 5838659603)) (node (lf 3825655861) (lf 8634103163766457532500) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 8191291192222633558024) (lf 53332287348821) (lf 53332287348821)) (lf 3326235)) (node (node (lf 4228112411) (lf 8264952087519248678956) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 134699569905676) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 6789095454835348815892) (lf 6510338129) (lf 6510338129)) (lf 3375437))) (node (node (node (lf 4899282953) (lf 123154362794024) (lf 4899282953) (lf 4899282953)) (node (lf 11745468587) (lf 1008905281033994292) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104460) (lf 1103512762938409016) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1941733) (lf 936856480001851424) (lf 1941733) (lf 1941733))) (node (node (lf 2214731785) (lf 125352782102539) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 116556688949320) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 738665108095631368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 7453376426261984362564) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214780937) (lf 918833285130780712) (lf 2214780937) (lf 2214780937)) (node (lf 8120705081) (lf 1035945570093285462) (lf 8120705081) (lf 8120705081)) (node (lf 8120967257) (lf 7674512144379207122956) (lf 8120967257) (lf 8120967257)) (lf 3309863)) (node (node (lf 6509830161) (lf 963864884029227052) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 1103483073708097556) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 7674584206371291693076) (lf 15504023779) (lf 15504023779)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 1008900882584829996) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575395639430) (lf 134701180551200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 7969930269934786052116) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 954868683179196480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 918834387998048310) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 7305793448880598712356) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 7822230220953321111580) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 8634031101774372962380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 7305658325498614562824) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 10404368998033136959498) (lf 8456306728) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732696719620923899934) (lf 123153759010912) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 122060489179290) (lf 7453232280287582666764) (lf 122060489179290) (lf 122060489179290)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 7527136372163099492404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095304) (lf 1103496268921569316) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781927) (lf 6789149499130388987926) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 954875280248963148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 105561169920064) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 6789068426640514777096) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 7674674288259443916838) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 85769960620060) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1035940072937799756) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 7453367386077380771848) (lf 118211661586583) (lf 118211661586583)) (lf 3244303)) (node (node (lf 1279039888305586188) (lf 123153758814248) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953567416) (lf 1103478674856214536) (lf 12953567416) (lf 12953567416)) (node (lf 122610245099727) (lf 6493929535256949604372) (lf 122610245099727) (lf 122610245099727)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 810733703893778460) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 8412670159695316156468) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314768067) (lf 1103483075587145776) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 747682203089240090) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 119854821228555) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 1026926276210622528) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 7305586267904576503816) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7674737344151785357360) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 1035913684256079900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 1035944470984310868) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288983) (lf 5534689831825006821388) (lf 6510288983) (lf 6510288983)) (lf 3490077)) (node (node (lf 6375858207) (lf 810742499382820908) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1103483073171226636) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 7969687075554907602964) (lf 6510223393) (lf 6510223393)) (lf 3539277))) (node (node (node (lf 79174032212100) (lf 8456044555) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 1035926878395613236) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1103490773510832196) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 972886377069330464) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 128650914381835) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 117656200593480) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 882780298318970888) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 7969930296323065118788) (lf 2007277) (lf 2007277))) (node (node (lf 5972877321) (lf 98964099989544) (lf 5972877321) (lf 5972877321)) (node (lf 105565532897460) (lf 8412724223781565628506) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564376788) (lf 6051207673089068548108) (lf 14564376788) (lf 14564376788)) (lf 3244331)) (node (node (lf 2617548835) (lf 7822338316140471222316) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 1103492969312894996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772475619) (lf 7674593213570546450452) (lf 15772475619) (lf 15772475619)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 918828890037256236) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 134700240994326) (lf 56630151028807) (lf 56630151028807)) (node (lf 8634112179769926238370) (lf 7231979442191768993812) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 98965106786356) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 7527136373262611120182) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 1103492972668338246) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438291503) (lf 7305658340891777351716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 774704900767809564) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 123153356161096) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 6125057697579801018376) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 8781587036667273412678) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3825377289) (lf 963870381587218472) (lf 3825377289) (lf 3825377289)) (node (lf 12819259547) (lf 1035947769116541018) (lf 12819259547) (lf 12819259547)) (node (lf 1558297154224275530) (lf 7453160222693544607756) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440941))) (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1035922480751755308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 134703462531104) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 828744798566613014) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 105561572507659) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 963870384271835190) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 7231754255613330292744) (lf 14027448519) (lf 14027448519)) (node (lf 1958065) (lf 7674737337554715590692) (lf 1958065) (lf 1958065))) (node (node (lf 7748434236364146507923) (lf 819740902141902876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 981896877006602316) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 7674611221371986198536) (lf 122610110882003) (lf 122610110882003)) (lf 3178761)) (node (node (lf 14698143899) (lf 981901273039798312) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 125352782266468) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701911) (lf 7453313345080875483148) (lf 69825498701911) (lf 69825498701911)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 864790092555223092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1103478676869480486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 7305703369191469744150) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 112159246762060) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 918839885556187200) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 7969660047360073564168) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 7674728331454972461094) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 8412670146501176623132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 963886876543598676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 7674737322161552801800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227927)) (node (node (lf 10537304204) (lf 128651317035048) (lf 10537304204) (lf 10537304204)) (node (lf 4765294659) (lf 1103496267042521096) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 7674521155976508391444) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408201))) (node (node (node (lf 581639) (lf 85771236081692) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 963869284760207412) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 1103503966308384816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 828752495148040224) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695919) (lf 123154362990688) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 105561572966464) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 693629111553441800) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 7453367412465659838520) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 864785690750451752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 981902374564741206) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769429) (lf 6272559594774731063308) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 14966579351) (lf 8043645201829859950636) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1103500665357533196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313232) (lf 891794094777696276) (lf 15101313232) (lf 15101313232)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 954857687458938924) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1103490770423824406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603336999258325028) (lf 8191237155624174780436) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 98964099989515) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8633941017687197483062) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1103512763877933126) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 6789194542823244169252) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1204243) (lf 85770363011100) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869908) (lf 125352782102600) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098997070630109380) (lf 7305649318299359805448) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 991329)) (node (node (lf 5972959241) (lf 1026926274868150312) (lf 5972959241) (lf 5972959241)) (node (lf 12752142490) (lf 119855224127578) (lf 12752142490) (lf 12752142490)) (node (lf 12765570287405265141786) (lf 6789140486433576091660) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178801))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 7084369478396991160372) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1103473179177041956) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911075) (lf 6493992586751244533782) (lf 16040911075) (lf 16040911075))) (node (node (lf 112710479093893) (lf 117656804573256) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 1008906380545622070) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7969624018563054534664) (lf 14966972619) (lf 14966972619)) (node (lf 1712305) (lf 6789194543922755797030) (lf 1712305) (lf 1712305))) (node (node (lf 5704425477) (lf 7896071240443822080028) (lf 5704425477) (lf 5704425477)) (node (lf 65424633159703) (lf 8634085144969901506636) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 7674638242969750470664) (lf 135804653084887) (lf 135804653084887)) (lf 3195149)) (node (node (lf 18143888236565) (lf 116556688949288) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1103458883646619656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 8191237151226128269324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 98964100153396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 1103496269055787046) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7453367393773962166294) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 116556286296075) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 963875881427320896) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 675614713043927048) (lf 15101206733) (lf 15101206733)) (node (lf 1859795) (lf 7969930279830390702118) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519248516) (lf 963856090218020892) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 8412724220483030745172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 7674755336560062316552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 4228128799) (lf 7527082324569524437036) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 1103463281961631756) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 6125012668180596998164) (lf 53332690018385) (lf 53332690018385)) (lf 3244363))) (node (node (node (lf 1630343) (lf 4832165899) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 981883683269722164) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 1103496270263746616) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 972878680487821344) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731789) (lf 125353386246244) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 963886874261880904) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 7674539163777948139528) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7969885253729721565240) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675913) (lf 94566456066088) (lf 1543675913) (lf 1543675913)) (node (lf 8120639541) (lf 1008923972731666518) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 7231790286609372577804) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 4362346525) (lf 864785694911365164) (lf 4362346525) (lf 4362346525)) (node (lf 97926090784102505085681668) (lf 1103473178103300116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 6789140490831622602772) (lf 6913040483) (lf 6913040483)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 981879285223211052) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 1103512760656707606) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789637) (lf 8191246162823429537812) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 100064618807350) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 100064014434358) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1103512764549021776) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 7231952429390097743908) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 774704905868115996) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 128651317035080) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 6494001586253917896712) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 1269787) (lf 116553870278696) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1035951068054077536) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 8191093036038052151308) (lf 120410684874907) (lf 120410684874907)) (lf 3326257))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049378) (lf 819754096281436212) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101460473106039095364) (lf 1103486373316771876) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911047) (lf 7674584207470803320854) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 9060679752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1053942376416755766) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 6051198663690790535176) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7231952430489609371686) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 963856087936204828) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 1026932873280389196) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 7674674271766769500168) (lf 135804250415255) (lf 135804250415255)) (lf 3326221)) (node (node (lf 1279039888305635348) (lf 119855223881768) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362543137) (lf 1103472077786349576) (lf 4362543137) (lf 4362543137)) (node (lf 123710025195679) (lf 675621310113693716) (lf 123710025195679) (lf 123710025195679)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 85770966892555) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 918833288083767348) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 1103492970789290026) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630361895557480490) (lf 7674737329858134196246) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 117656804900950) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 981890280339488832) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322190992) (lf 6789077433839769534472) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007269) (lf 7453367408067613327408) (lf 2007269) (lf 2007269))) (node (node (lf 3691241495) (lf 1008892086894460956) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136309) (lf 1026937271326900308) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 8781587002582412951560) (lf 48934106603593) (lf 48934106603593)) (lf 3391773)) (node (node (lf 6375596059) (lf 8412526040109193527340) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1103472078054785036) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 7010456383720266088468) (lf 53332689952801) (lf 53332689952801)) (lf 3440973))) (node (node (node (lf 79791760605864921497911300) (lf 125353654517800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 8634103146174271488052) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 1103489673596534846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941709) (lf 972885277557686304) (lf 1941709) (lf 1941709))) (node (node (lf 3288473609) (lf 126452897874022) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1008923970718318664) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 747672307484590088) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 7674737355146901635140) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3825475607) (lf 963869282075574312) (lf 3825475607) (lf 3825475607)) (node (lf 8120639529) (lf 1053959968602800214) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 7969660049559096819724) (lf 8120901705) (lf 8120901705)) (lf 3326247)) (node (node (lf 6510092321) (lf 1053936877918814252) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276964839618) (lf 1103486372243030036) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772459235) (lf 8781388850795878055956) (lf 15772459235) (lf 15772459235)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1008900882987483180) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865442438) (lf 134701583253536) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676901) (lf 8191291198819703324692) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 105562176946240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 954863184614424630) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 5534653800828964536328) (lf 6375989319) (lf 6375989319)) (node (lf 1958125) (lf 7453367401470543560740) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 8412526031313100505116) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 954875279242330188) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 7674593206973476683784) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 10671595675) (lf 954875276826345512) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719070564040734) (lf 1035953266674679908) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410617757850) (lf 7969759128750899150860) (lf 120410617757850) (lf 120410617757850)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 7822284277342989189172) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039078920) (lf 1103500666968145956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 7969741119849947774998) (lf 15503777959) (lf 15503777959))) (node (node (lf 385035) (lf 963882479503720524) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 105561572573248) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 7231790284410349322248) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 7969822193439333613606) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 85770363273244) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 1053954471044661324) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 7674728314962298044424) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 86322065875085) (lf 125352379449384) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1103483072902791176) (lf 12953567408) (lf 12953567408)) (node (lf 122610245099679) (lf 6789077440436839301140) (lf 122610245099679) (lf 122610245099679)) (lf 3227975))) (node (node (node (lf 1105927) (lf 819740903148535836) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 8634031088580233429044) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 1103489672657010736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 828746997589868570) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 119855828156506) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 1026926276613275712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 7453160220494521352200) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 7969885249331675054128) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 1053928082765594652) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 1053958869091172436) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882121) (lf 5682263784414951669772) (lf 66526426882121) (lf 66526426882121)) (lf 3522845)) (node (node (lf 10671579287) (lf 7084369473998944649260) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1103486371706159116) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 8191048004439824875540) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178833))) (node (node (node (lf 9195012228) (lf 94566053412875) (lf 9195012228) (lf 9195012228)) (node (lf 15772016811) (lf 1035926878798266420) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 1103496271069052996) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 972891874627551264) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 128651317035019) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1053962166686400584) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 891787497707929608) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1999084) (lf 8191291225207982391364) (lf 1999084) (lf 1999084))) (node (node (lf 5973155863) (lf 98964502642728) (lf 5973155863) (lf 5973155863)) (node (lf 12416630964) (lf 1008926171352268890) (lf 12416630964) (lf 12416630964)) (node (lf 15034163414) (lf 6272568601973985820684) (lf 15034163414) (lf 15034163414)) (lf 3309867)) (node (node (lf 2885984291) (lf 7896125292435443646508) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1103496267847827476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 7305703368091958116372) (lf 15504007363) (lf 15504007363)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 918828890439909420) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1103483073842315286) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 954862086109429812) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8043645207327418089526) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 1103496271203270726) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503516619794991923246) (lf 7969741127546529169444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940553) (lf 810733698323644444) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 123153758814280) (lf 1466515) (lf 1466515)) (node (lf 119311307530389) (lf 6493992579054663139336) (lf 119311307530389) (lf 119311307530389)) (lf 1040505)) (node (node (lf 5972860937) (lf 1026920777309929512) (lf 5972860937) (lf 5972860937)) (node (lf 12819194011) (lf 1035947769519194202) (lf 12819194011) (lf 12819194011)) (node (lf 1558297154224275482) (lf 7674521151578461880332) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1053936878858616876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 134704133701664) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 891795194289324054) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293082253) (lf 105562445430848) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 981884782378696758) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (node (lf 1941713) (lf 7969885242734605287460) (lf 1941713) (lf 1941713))) (node (node (lf 1220629) (lf 819740902544556060) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 981896877409255500) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 6789194527430081380360) (lf 119311441748167) (lf 119311441748167)) (lf 3227913)) (node (node (lf 14698111123) (lf 1008922871206674472) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 1053968764695822438) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451415) (lf 7231979437793722482700) (lf 69825364451415) (lf 69825364451415)) (lf 3244351))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 864790092957876276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 1103483074916057126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892581) (lf 7969786155846221561878) (lf 1892581) (lf 1892581))) (node (node (lf 647215) (lf 1026937272333533268) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8412670166292385923136) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 8191020976244990836744) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 7969876236634862157862) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248530) (lf 8634031075386093895708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925142) (lf 963886876946251860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 7969885227341442498568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277079)) (node (node (lf 1302559) (lf 8456699944) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1103500665089097736) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 7969669061156398088212) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490121))) (node (node (node (lf 1122439) (lf 85770967695388) (lf 1122439) (lf 1122439)) (node (lf 31339370061833) (lf 8412697181293080428596) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 1103486374658949176) (lf 1679437) (lf 1679437)) (node (lf 1062978719843958954) (lf 1071946878649925664) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7600842271574581133446) (lf 123153356161035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 981896874993221704) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 6051225685288554807304) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 7674728341350577111096) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851398) (lf 94562832187432) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524816023605) (lf 981902374967394390) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (lf 3326241)) (node (node (lf 14966841503) (lf 8412580083304722071596) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1103464382010146836) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958062288) (lf 936830091722489876) (lf 123709958062288) (lf 123709958062288)) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 963864886311043116) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1103496267982045206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 7453376399873705295892) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 98965375615028) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 864791192066850870) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 1103500669518282826) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 7231916400593078714404) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 1812111379) (lf 1812111379)) (node (lf 11363446580124630417428) (lf 126451891093576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098997070630109332) (lf 7674584199774221926408) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 991297)) (node (node (lf 5973155873) (lf 105561169854504) (lf 5973155873) (lf 5973155873)) (node (lf 12752076954) (lf 1026943868396666976) (lf 12752076954) (lf 12752076954)) (node (lf 122610245066955) (lf 7231862344203410636812) (lf 122610245066955) (lf 122610245066955)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 7527091336166825705524) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1103475378200330276) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007367) (lf 6789140491931134230550) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552835717) (lf 123151745351687) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1026920778652483638) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 5534689829625983565832) (lf 16040714443) (lf 16040714443)) (node (lf 130857723101360) (lf 7305703377987562766374) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5704687637) (lf 8412580074508629049372) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855654) (lf 1008918474770874444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 7969786148149640167432) (lf 122610110881943) (lf 122610110881943)) (lf 3244301)) (node (node (lf 18143888236557) (lf 117655797940264) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1103463281693196296) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 8781532961585907662860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 98964502806580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1103500667102363686) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 7674728322658879438870) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 1008923973335646294) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 963875881829974080) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 6051207670890045292552) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 7969786166841337839658) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 963856090620674076) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1008922872817385556) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7969903241739952013320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 6375612447) (lf 7822230229749414133804) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1103464381473275916) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 6272586620770541846548) (lf 6510338137) (lf 6510338137)) (lf 3293515))) (node (node (node (lf 1122313) (lf 112159246352424) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8412724202890844700724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 1103500668310323256) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 891820483057057824) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473613) (lf 125352379449355) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1053958868151468104) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 7969687068957837836296) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 7969903268128231079992) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825393685) (lf 819754091852234792) (lf 3825393685) (lf 3825393685)) (node (lf 4362543145) (lf 1026938370838528086) (lf 4362543145) (lf 4362543145)) (node (lf 66526963769417) (lf 7305577262904345001996) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 6509830173) (lf 918828887084433452) (lf 6509830173) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 1103475377126588436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 7010501419716539875348) (lf 7181475939) (lf 7181475939)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 134700509429786) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789605) (lf 7674755343157132083220) (lf 15369789605) (lf 15369789605))) (node (node (lf 42334217805837) (lf 100064887242806) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1103503968992739416) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 7674674287159932289060) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 774704906270769180) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 8456699976) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 6789149491433807593480) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 10404098780955983101962) (lf 125351037042728) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956087) (lf 1053965466160939104) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489244874) (lf 8781388846397831544844) (lf 122060489244874) (lf 122060489244874)) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 819754096684089396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101424440460528091144) (lf 1103489671851704356) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911015) (lf 8191093041535610290198) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 9329115208) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1053942376819408950) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 6124985639985762959368) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7305739406784581795878) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 981870486714122268) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 1026932873683042380) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 7969822176946659196936) (lf 122609976631495) (lf 122609976631495)) (lf 3162383)) (node (node (lf 1279039888305635340) (lf 1026943867054456872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 1103473177297993736) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 6051207677487115059220) (lf 123710025162959) (lf 123710025162959)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 918833288486420532) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 1103496269324222506) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245323) (lf 7969885235038023893014) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433739) (lf 119854821228551) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 1008911877701107776) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 7010438362724686807048) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7674728336952530599984) (lf 2007253) (lf 2007253))) (node (node (lf 5838725143) (lf 1026906485001322524) (lf 5838725143) (lf 5838725143)) (node (lf 35737953558569) (lf 1026937271729553492) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 8191327221019652587528) (lf 66526426882133) (lf 66526426882133)) (lf 3440925)) (node (node (lf 4228112407) (lf 8633886968994110799916) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1103473177566429196) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 7305604288900155785236) (lf 6510338081) (lf 6510338081)) (lf 3457357))) (node (node (node (lf 79174032212100) (lf 9060679720) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 1026919679140855860) (lf 11611234467) (lf 11611234467)) (node (lf 1495239061920055308) (lf 1103490773108179006) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941677) (lf 999906875724562464) (lf 1941677) (lf 1941677))) (node (node (lf 5435957257) (lf 126453166309478) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 1026938369496236104) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369477) (lf 792708304429383688) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147481) (lf 7969885260326791331908) (lf 8121147481) (lf 8121147481))) (node (node (lf 5972959255) (lf 981883680853491752) (lf 5972959255) (lf 5972959255)) (node (lf 106115288719541) (lf 1053959969005453398) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 8191020978444014092300) (lf 123709622509781) (lf 123709622509781)) (lf 3522857)) (node (node (lf 87046201075363972919820304) (lf 94566053642284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 1103489670777962516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789635) (lf 6789149498030877360148) (lf 15369789635) (lf 15369789635)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1026915281094344748) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 134701985955872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 6125012669280108625942) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136398098442) (lf 105561169854475) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 954863185017077814) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 5682227753418909384712) (lf 7449731143) (lf 7449731143)) (node (lf 16040960209) (lf 7674728330355460833316) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161207443) (lf 810733702887145500) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 954875279644983372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 7969741112153366380552) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 10537361555) (lf 1026932871938015272) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 1035953267077333092) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 7674638245168773726220) (lf 1826911) (lf 1826911)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8043645206227906461748) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1103503965503078436) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 6494019608349008805910) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 1026932874287022156) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 8043699256020504772672) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 7305577260705321746440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 8191183122324250886182) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 8265060165114212745244) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 1053954471447314508) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 7969876220142187741192) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 10537353364) (lf 125352782102568) (lf 10537353364) (lf 10537353364)) (node (lf 106115624272048) (lf 1103489669972656136) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926708973774) (lf 7231799298206673846292) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260743))) (node (node (node (lf 73735) (lf 954848891969896476) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 954862085102796852) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 1103490772168654896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 6789149501329412243482) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 119856096591962) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 1035933475465379904) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 7674521149379438624776) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7969930285327948841008) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 1053928083168247836) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136297) (lf 1053958869493825620) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401673) (lf 666609712812425228) (lf 5973401673) (lf 5973401673)) (lf 3178785)) (node (node (lf 12819095707) (lf 8412535047308448284716) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1103489670241091596) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 738671705165398036) (lf 123710025179345) (lf 123710025179345)) (lf 3211601))) (node (node (node (lf 9664798854) (lf 94567329103916) (lf 9664798854) (lf 9664798854)) (node (lf 15771984035) (lf 1053941276905127988) (lf 15771984035) (lf 15771984035)) (node (lf 112713566560397) (lf 1103500669115629636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 9060728952) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 119854821228616) (lf 1499315) (lf 1499315)) (node (lf 12544182333624451366932) (lf 936823494652723208) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523735135) (lf 8191327254005001420868) (lf 8523735135) (lf 8523735135))) (node (node (lf 2214764553) (lf 864791188308672552) (lf 2214764553) (lf 2214764553)) (node (lf 12886417590) (lf 1008926171754922074) (lf 12886417590) (lf 12886417590)) (node (lf 15034163412) (lf 6493929530858903093260) (lf 15034163412) (lf 15034163412)) (lf 3326251)) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 1103500665894404116) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007331) (lf 8191147083631627206676) (lf 15504007331) (lf 15504007331)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p29336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d723f7c80d0fdd1f6640687d88f8f20343e3475b901a1d6a411c83110451f5e41887d6902b20c440a471d90a21c7240ec85110391eb63d6882e90131eb440447e58f5a1f923dbc7ad0f6d201e403882c900b20ac402476590561d9238bc84d0e2d1ece42687b28ed321343b4471390a61c4a35ec8390d7920ce41b86bc8e3b20cc35e40198e3a006238cc71900311c5e38b8018832f07240cb4fef894a3fba7e4c06b1f913d2e0488f4a88bb024c22e40bb811a02ea05bc08d016d0c7e36c831e86431b64190424d80d6093222fc09308bd118e049846284a301ac128424f80d6093a129c06b04a50a0604882808a1f1b5c287441980da10620b0c06902c1059e034816682d301a40b440b5811a02d2059c08d016502e604680b882cb01a40b2416380d2058a311c6d50c45144e36b85128a1b1b5c28645118dae144218ec6d906390c8e36c832286371b6418d4f09811e3c220d4c08f0351106e036841a883b01b420e441780da105a79ac6d91e693cc61eb8f309f770b447dd477180d21dc20cbc087021e06b40cb46018c0200da811c66f0df940863ce878790621e1a80fc6790df940763ee84c285bf0abc16f441f80da107a3d3c5c50b8e13a42ce476f8ede20ec3d347d18f5a1f4280dc95f0e0e25723a5c84b0e95406604280ef0516010404c5017840a0b3c803c06b200d40561028236a0270b2c34d5011851603bc7c4473d809a01e2064c73d01913df602480671ef93c8e0268f2280ff033c06d807ea01f042425380e680ef009c0108076a01b1dcc04e500b820a4026033807e8103013c04050078c6e093a7cbc7b90e491cde0648f970e6d1c7e02f808b0e3e3fc27f7c06b1fdd3e7e7cf80c8a00b042480050038f761f2e42687caa003024415f80e688c3024c2304fff80be032439b884b0e4a01d4003823c9ffb0bb40734465812611927fdc06b0582039a7fcc42f097d3fde25385c89feb00e404e473f81921cfc403882d0d153fc6247805f07923fc27f9c05f1fe310a4205473b81921cec39380749fdf18f420e47418e8203221cec70507393fb6285857e9e3b175478e4feb8e6e032211ec23d04893f8e7f180c89e773cec1704f2d80ae3cb27f4c2eb07793f9e1d882e09fcb17542624f9f9f3e091a7f1c73d0f5320ac3d44f93803203247c987168efb201c3be4fd98baa3f627f0c06903ca14bc0b147b590761ed27efc20705453f760898f8a8f871eb43e14fdb8e0e24f23b9c77301911ce639c80c89f2b03247ca81969fb3124c78ec0c9098a3c7439b4f81822601a47c04fd78e1a2c1a7eac4df0b42161a7e9c5a117213f4632382389f9f1f943d687349f9b1c1c540471b8e361f927e5c129025e251a7e4c2c104993efe7df8baa9f8f0df41dd47fb909e1fea420c84310813f1639f80c88fd3213c3f44fc3899a1aba7e0c70714fd3efe3868b989f7b1c3c5d54fbb8952039a3b5c0ff0ed53ee648b870712293e2e03481e31f153ede38789ec9f6b01347a04fb380ce041c03f4fb190761dba393c83b0e4d01f6033804b00f91d1603080c90e8a056a7d7c3d109153eb65708ae38e0e2b8a396c84d0e593e1e7c382dc9f1f1af47c7880e8ef321343bc4f9f9f3e1dba7cdc1c9035e032404d87738e6e212c395476b811a0124059471f8f861c6e064871f0e811c563b587730e2a1c6c39287c11f353eae39d80c89f373e6c03a47bd90761ef27d4c773100e1f027d3c04d1e413e9604c82db0e5a21343c74fa3809601da7d0c0930946039a3a2c7451f3f20ec39d4f9d81921cfc16f87938e361e4a7cdc00908151d4641587509f33212c3b5474d909a1d327cbc7150fba13023dcc84b0f713e563a68f93909a1ce27c8c0cf05e11dc608981608e8f1d1c41587709f1f21444194f2f81263cba7c6c71b0ee5207e427881e9f170ce40b0423d8ee6032438d873e846b08d4010823c9f130b6c7c3c0c90f1a212c39b4f8592d63e0e383896c9f03078c0b04f7f809e01e27bec0ff00f53dee10782110da51e6642787989ef31b6417b831c9eef3ccc01b4f7580a608da3d1c8510f453dce26d84fc9ee305641984835906a1af27b7c7a506611fe626886ae8fd7210c3f547238e461fe42c24f6d80ae08da7b5c7e71ed321443fc4f6789a617a2390c7f70b0a1c843fe4f658fce1fce42887f29ec704a41864f61871a0e3c18282809ebf0c347aec7570f37210c3cd4f5b877a3d6617782e701cd3d5e34e86fc9eab1a941de4f53815207027a8c6ed0ab63d3e0ac85229e9b1b0437e4f4b858e0a027a4c4d909f53d1e00f803307ed0826104820707213d161c683910122081c16482809e8714fc29b81249e83019c03e454d87ae153279fc09309560f5c2324f3d85ba3cee3b5884b0f193ce620c8f378c5e18e43694f3585f20c6a06cc0d901be00da799c20904161b4a798c06d0956105a797c4ad08c93cb618c81429e5712d40734f298d8e1b342a44f27891e130a401c84b10053c9608981449e47019c082807a9e43019c03d4f1f8f723c7642587dc8a9b024c255845c8a8f153436485469e33024c1e88f188b8701b41e784188b7f170c07185be9e37129c2e2407980ce041c03c4f1988f2128c22e4f17846208ac01b4f158d861bf2789c4430ca53c4641f8811909e2042787c6c31e1b19f437e4f0b8886162a784c12303513c1e27284e7006d) (ReplayFast.packedGroup 6 0x45c630590d3a1a620628b7c039109545b63f387f30a4545ae36b9040a2d3087c3085167824e13f28afc093011e166a6c3d15f1b0e11a46c1515f88d611b472747138f921c4a81ac093012240d4046802f003a19bc8af516587d620ce41991638fde13ea8b0cde11ba606bc6b451558cea45528afc3fb09114576305915b902a1e7289ac08d01220bac89a4f6385ea3d8a8acc2f50619455e2bb90c29113201c7e248758ada1be2435c86b043a088c43a486b90d6087c4445155812602342668486a2a7087c89751518ce61bf28a7c08d00560074047914d8292070a8a5c4430b094526049808f2279451e3768f70a28b13642ac84fc9ecb1bb40ac85590256148c7b284fca287110c32a514189b6159c097913f89fa0c343d087f0a27b138c2ce513b811a44e604781c0a26f18b436951358cee0a8a899c8150c1144c610f90e6a25f17bc305512d8db21bf2895c5a30b0d4486163820d049d26a61609120933b015405b4995935226741f38994a25312c441c51278426085436951258da608541c8512381120aac7e25121840a093a88fc49b079218a4208511d8c52103a88dc08b09321f22112c25903f6089288cc33d02c144560289114a22f17342d74eff9dfe17342ec8e769dff3bfc2ea8e74a22b040414b80b688fb11f437e51138b323c62888c4b30839443e01990f91e0e05122a3c0690a8d443627490b8a13715dc270909aa21717bc30748bf80b640da459d0ff01ce023c1c848a9916622a41f488be91670fac1f288b2a21311ac2348d6ca20f1fac41051059aea05ec6ad40198fa200622a3c06d0a8d440e2c18444a203015c0a447318ea21cc404d50ff81220b2407350fd9e7e15343378662a1f7016c01b50f98bfa1bc436950f785d219f405582a2a1eb0aac0fe828504dd01de07280d300ee093a879c1dd023605a2878c52b21df12c420e50df8956437a876cdc71b9214ac6e047598eb206e2875c39f05fe0e2a874c0b10389403e1e0900f0bd1439e2f6860a829b13a42cc4147829a007c0a350e585920eb2871c5b308bd4386271850ca1bf0f5c20c50dd8cf61bf286dc60921b3203441050bb8ce21bf21ffd0bb08e90fd61fa802307fd435e08180b6a1ab0f441fb50d38f420c2a868c7d708e9433e271850ea19b0be41c850cb8fd2204430486b709f543262718510a18f0be419050c590461952861c4e10a1d0c7e17b831ea18309e41c850bf896e15442f050bd88ae165a85dc81d0fa542e60d08598a16f1ecc3ef50b58bf217dc01b50b389c6165a7fec2e51ff942c609f8320a15f1d6c856c131037142ae3c58290a15309e433150a784f20e2a852c2eb0d5d428e1038280a143022c044909c83e307c40db509f894e134c073509d8bde195284dc13f0a1d426626d858a8eb31f5c3ac509780c61f043de8f8d1f56003c1225095879e105a7d7c4611f5e1192849c31900ae08e2848c72d0f75367e07b80eb01ea367a7cbc40b1f2e01d2847c1b30131423615783b10731422e36c86d5047142262fd8660a10f421c76e84311da5421e212842b1db142162dd84e90b2d420e33e84888b2316447845081820a020283fc1dd02c141f630f83f8a0f713a42d88596a0f308d411b82fb063941de1e7853f206118063018600a0eb16042e450738c0a1b4a838c6a10df941be36b86fca0db02340e1506b8cee1bf2834c3db07b21b4a7cac089056a3e52833c4a50831419640d87fd0b09418e26d8584a0c30bdc18d505f89261f2282ec06903c6039a82dc6a90df941660f28160a0af19bc33350558cd61bf281ac66b2069414e2f6860e8d571aac37e5051875a413e17f8390a09b19dc152504b8746039a807c2c303ce403a824c1e71e55411e2ec84bea08b0f1420446918d22039a821c51502c5410633a86fca07f044c0b4503d8eea40ee3d686869f77078c0348fbaa073058c0198416a06f0f4c1fd4f2b85a23caa81ac5f50ccd40ce3358666a06312c420b502f88de026a816c035047140ae2528416a05318d420f50278d4e1bf2812c3cf07ed404601a83f88f871f243a087250f86404280ecf33046d404603a80090811170628a85c0a01b3ccc11d4ff98e4e01d27fac4b30b853fce38e87969fd71f2480e4fe7878a102a7f2c7dd097d3e9616883ac9f47172c2bf4f9f8206120c05b4f9b879e0fea1e9c3d507a61b4a79cc1d50f91213e07780410516213a429c61d0df90d2e1a5816290a314cc20e434b8de60d1214fc29f0df90d0e1a186cb0695213e0428fa4909b0214808484b810a403211ec0630479210e0318f9e907703b47cd483980da3ce238fc4970e3d1c56032871484db0224136483781ee3fe241ac4931fc920c61578fe680f701b403d482f89223fca416c0851fe901d602f80748487018c121409d810a0272137c08904dd066604381988337021c0cd440d80ca1032205c065081502660428098888f022c223440980ca1022208c0650821103e032840e8493018c124424580c60912123c063048d056e030815a888b022c22244498116112204dc0850135027e042809e84e30224138444b8116112a415c0691f45206e42188349027210c40d47f790861fda3a4c8430e91203642188128f07213c3c14755909e1d5238cc83b0e311d0e41d87428f93212c7f547af90961f223d0c7af0f411e2e3d7878a8eef1ebc3bb475d8f5e)) (q (ReplayFast.packedGroup 6 0x19c0358cb700d232bc02e885711ca064c6618e0709220cb41e683291992080c31286a51972019c0358cb710e6192412a861f1969080e42b820311c50f3603380fb19650cb60348067195e072c659420380ce0f340358cb700d232bc5d7805d06520cb466482f3226d08060338cc7040222b42be8cc48403019c0358cb700d232bc06f805d196605dc66285df1986381c248842101f60f2c203851b0a3e08041e68203010a022c0438c9b198232c42c991a2879b019c0358cb705760ab466486a51971080e0e58fc51f1a0f32100c06700d632dc0fd8203040232d4407883d0c3e183437c88ec879b056412442018406080438e43cb8976234a196cfab0f7a104400a83cd07961d141968748865318a415d8fab0f7a104400a83cd07961d1419683290e931be438e883c8bbb33142138cc289771c1c46a40bf80ce172c25d886f017e330c0c9c6a700ce2ebc37e40bf8b9621bc25d80bf00ce01b45e090271a8902fe0c984bb10de02fc033801b004e211c5e28d0f0632214c11c4193897621bc0338bbd204e34d205fc86f097602fc2b885dd10161d240c948558d9a1b1c2a540bf90de02fc423c6a71c021c5e012801b225a0522202c7c7108d02fe25d8067017e15c46a840bf80ce12ec6a98bc51fda34f41e280470e2e02fc82d8d2c817f01a40338cdf039601ac68e81fb04aa03e405f84048e2f019c0428087195633b40f781bd10a91016156805d1f8a3e340a88242817f01ac0338d1d055a01a466f80df01b6017405f8405092e09146a6876d0e2e044467688778b261712437c4bb00d237e44378fed0afe21dc2128edd1c0205cc727483b810e20ea76ec57f0dae3fb48138e7290ef15fc43b806d1cf215fc700c6d7204d21de36b902700da01a40b98e5490df1c34437842b084a37e470084bb00d6009c8ee88f51dba3c0443b861f21253c0677d86a31e01477603580270c8e424c43bc8771f273e4c12c82631d9a1ab47584f939d0e3aa412e86ad1d253b76215806b0c52313c8138ecc90df15c425d806d00d63c0c76586ad10de3b726fec799062537e625d8f9300d601b46fc8e110d5a37f4437c25d10dd3e4e25d80290036009c2128eaf204e382c8f383f923ba3e4c6f951dd80d647746fd51e780d637ec30f8df323bb09644374eaf8052006c36b86d507f62fda72dc1cb1cb5380625d8eaf1c022fcc8134eaf897615c47578c6f204e3bc2757c06d0afe142c36b90271dd6395e2128ee690df1c3443b44bb9cae47742178433097612f4036857d19123bdc37e867500da01ac765802900360fe430f8ea704b221ba290c6bb0d6a148272bd1dd085e10cc25d806d00d2395c7578fed23cb392c0b98e6ea3c71b548a84e57a3ba10bc21984bb00da01a48f2816d181a395c725857f0a0a478a8f2c4bb23ba10cc0368e071c2a2fe470985250afe478e8f1861b0df943b60bf817321d9389e03680691c4e05b46f251e38dae00a400d851123c31bf433a83f8a3bb01b425d80670bb633f23e6c67d0162122a25dc4210852109c25d84bd01be036c03391d91a7e35048ee85c500ce2efc6a084e30afa14543e6859d0dfa477e06f8029239d1f362c08067177e01ac68c85931a760f2422287cd0f7a447c7ab8d42a3bb019c2108429084e15fc69f51db879211128ecc029003647641fd86d523a947668e9906ea3af088c30851d58dfa474e014801b0cea474630d83f8a39f19d4335845ea2db46e469944ff8dda13648b684fe9f2f005c0038f96a39b0bac1e051b9885210bc7714f93a3721bf2703c06d1f2610a42178e069f2701b40338155997e108465e415182aa05447c951cba3921bf2848d09101354726014801b0c360fea757c06d00d210a473dce5702e639ea742ce8504c63aba8e3c06d00d6019c21384331a3547167f9830aa387456c30451c184aa096469751bfa1a6439a458c2f5044217b487386eb1f1d22b645888cf0ae222b2458c55b0abe22c20becccd02fa33e26f0ccbb02ea32ba6dec16b19a91d1e3a3818b02e605fc6de47478e8e37840bc8db48e8f05b40c28e2482b709243a3815aa37b05b40b98deaa37706840df4dc582e605fc6e251b98cfa08da746c25d04b23a32846c1cd211946de156823c8e2b1c5412251b58d9a1b4410b51b383ba46c62998162a35f0f142118408a35b07ec8d5c2bb04893fe625f8ff90fc146a60278f40a34f12cc20c4299841a0a643358f4aa34b034c068869aa34711fc3bdc3d108b909be08781b1033107f602082b703fa0a2438c877b04dd468615880ef1f5542167bd824c8f9f111c34388070f9d40f62c1819a873b076c15e839ca0770f7c3694889819a032c1e88059006d1dfe227908485b30194314808b0c9a07fc16c903d04890b6616c826f20761dfa16cc2d911121a1a8cfc36f06ca25ea8cec4cf0bc9466e41187fea33320743cb494582c60d32424c7a110921be2443c887025204bc4a24887923a04ac52d485b910e216c097885e910f04ac0948886a32f13848cac6f30da5464e27283f8a3230fa428187ed0fe220543d0860f0d720c3a8c7c3e9231b17bc304518b8d661ad489f518987ce18228c3c1c1037e014405b51858bda182423891838fb2205a8c0c2fd02720c828bfc5a30b0945f62f7880f22f7207432751798cfa02c4151517780aa02ea8bacd171d6a109475b51738bde) (ReplayFast.packedGroup 6 0x2166042808b1b35196600c816d003205c40338bc703e6196469f8421204e354232cd1d30cb1215e145809883e7006442b81271c4e07ca42bc01902fe07ca28bc72d01310f3612c8e90865306cc076809a83e70064033806d00d2336c0b58cfc81b71b8442286f88033036c00c86a71131054e27085108033476406d887110ce054c00c859f00da01ac034806700ba21bc2bf857d0a2e141c45d854f0dde22f40f98d4b1a72346c6a284a1057603ec2ea8857079a23841f38fea83e7476406d887102a621bc00c859f00da01a4433857d0afe141c2a786ef117a22ec28a85170aa201ac033849d112a07cc21085d51a32350c31488e283e701ac033805d1a3a355431488e311ea21640f98328917b037c06e90550d3522ee0368067115b33ec67f842119f922a62cf90270bc9219e00c859f10ce22a22eec2ad0bb922a606d889990de1bf244ac06900ce3364439c42119bd21c60338e07198521be033802500361b6436b8149175d219e35385e48bbb0acc690451f80d2019c5d88cd90842409c66f40db8a3e177403680db17f21bf2429c1731b8117762ee842f0a3e1a9c4294847851602722eec51f23b201b4737806d00d205cc725451f885210948ec851f1d5e409c705451f885210948ec8069108e147a2a3c59f0bc9145e0348067039e076466643cb82e6357a16cc7e5098508060fd824283fb1fc43d0831282a700642cf83cb05b207f410085170bc2054a28bc59f0a8e1784456420180da019c2cf854700d235146a38cdb0b9a145c2f088ce83fb167c2a3806d00d207f410085dd0866395476d851710dd177603680691cf50b6643385dd08560b62433c06d00d6219c625902690cf01b40348867181a409a433c3cb0bba01b4433908718be4752433c5dd04ba00642cf854710ce01b4644902685b3109416c902690df097443848678a2e21c232cc067178e1bf22eec8470032167c2a3806d00d2019c65f8caf198a14742118cbd115a019c0358cb700da32fc014801b099a1a8c1fc8cc90c8e19621e5c3cb0d5a01b42ee88671c2610cc7084867885610a470d45dd80da019c2ee8cbe8cb318a4468465788523bc2309c4331dd50f2e023905a8327321c2178c7a82a7167c2a3806900ce34046a88ce10baa1474467401982a6064c00c83ca8a4307fc11e451b844613ce18984bba2b618421e5c42508560b6481381fc85b302fc63f41fd885610942148c9123aa3bea0c9c01902a601b4034819303fa10cc0bd8e5483fb01b47818c89085e475477b419382a60064034806d1cf6054c218819300da31ec8134153803201b4033815303fa351c6a2842d1a72019c0368bc123a907f603381fd178e354421091d51a7d07f60338427084634f40338bc523a9054e00c8153032702fc8134153a04e01b40338bc71782108c5df40cd84aa46da05fc02900361b5c36a83fa803302fc28d80190bbe019c5e490268033146c0c980670052006c1e580191aa6108425d8d408033064c28d83cb00321084066806b00ce00a400d84bb1a31033606680db808e1bf2066c49100d2019c0668cd919f6072c06d8d2305661a748ef86a91a8634ec16c8d2881b7037401386770cd60a02066c50b2391011e012801b0db21b5c0a440198a36019c5e286fd0cea0f2c28d8067032602fc69a84f30a1634f41e285070aee01a466f806b1a3a037c066805d0052006c06d85810a4204fc18c80b51a1e32ac02381fb010a00646a6859308be33b432586570cb204446aa81fd1a49006604283c500ba125c23688bd088a054c00c452180ce009400d81430a42184c2c981bd10c335342368caa8c27037c06680290b3a461c338845e8a43230438388c481b7146c0338193017e34d4279857701be036c2e444f380ce2f14012801b029215ec37e83170a5a14948e486d31a7a184c33a88a911760f9c46343cb80ce146c0368d49032600a401283cb0a42141c29284f28a430f2c28d806700da02fc6a4819300ce01b46998bc101be036c012801b0b9215dc29681490dfa0c6418b8d0d0da6184c0368067239234e40358d1b0d5234ac33a8255115226521e5c51b00ce01b405f8d490b620f2c033851b00da01a466d81931a6602fc6a48cfd0b6215ec0ac8521112a219c44e81ed10c204fc1c0486780ce01b45e086fd107b1aa41cf83bc8a43019c28d806d00d2336c2a881931a6602fc6a48cfd0b6205642bd86e10df220fc41e87990fe61484383830d1132224409f837710ce07b4451451b817e146c212842f00da214c2ef8c8b204d214e03680691caa05cc73c451b8326146c05f480b9cde10a473944bb8a1612ea28dc0290036146c285871787f60fdc33cc6d5203d146e03680690a3610a48f2451b8a36147e72781731ce5146e2ef8e5302e639da25dc3fb07ee19e438b43cd8dae454205fc0bf065b239438388ea840301b40358ecb238e3b220c9c19300ce01b465f80691b8205cc6f241938326109405f8201065a3abc813432d884a3abc2148e0b0052006c013832d1be6187c11b8f0d07f10cb60358dfb04b221ca100c193085610a41004203a19e1722100c069040246f46e4420180d208046e28de6840301a42ef8dc702e637a20c9c20100ce331c05f80670326108c65e82030aea2392101c067175e455c8e541938a2a019c5d78cc50a4a14b40c991570bbe330c8e58e068327))) (q (q (ReplayFast.packedGroup 6 0x9cc8a28bcf220f1bf436a80b1087e451438884cd22a21f342f0844d07c615441fd8059038606548cb8fbd9f7a1c2c3838ad29f7b2b543878b8c8ca7194c88e8bcf9f7a1c2c5e74fbd95961c3c5b0465384d610fc88e91eb0e22133437e85e10daa15447d686530e161c3c5c68ba51f7a2582329d1070e0e24c456981310ca5441e4998ad515ba3ef609884db220e42727d6cfad0e163ef2388c71123db1c34387870715b11c468f6870b0e222e6a8f6cae50e122b5a329c4db09fa1fb43f388231ed2194c37f8584a3d747a470ec70f1c3947a6541870b1489479e019802302914796411909ca3ab008c11c40df8052037a8a2d1d505d6451488b802908c947760ca9098a3b30e0461951d58162024c257846500520f443e684d101ce06740e040df81be11928a2c0b101260bac852911708f213448a2819d01cd472e3f78816a393466c2c551c783ba046c0d451bd907e46de3cc87e9061a1aec27e5107a20e13f28d9c1fd09f946ae41087eb1026140427e84230c55468e3cd8312a34300dc183919f89da1b4a8cbc4db21323dae7b584faa30b17bc85bd0b70c1145be3838932a2a313347d750c5a18a1ffa88ec27301260bac88b846500520f446cd911d228b1bf424586c509a2412c1c6511d85d6445c04980ab01ce1bf41d186c50719445e2648f0f895e1aba02ecf0f00b942de86c86549e1f0684787859880bb01747e0cf150b313bfe02d848a98070d548ac405d865a017242dcc0117ea1c14601432d899a179214bcfc1150107c65c88707171d017602e844f012607c419684d1052d07c613b81a700ba07c422784530126122c196829710b600da77ed0d90c1537ae2b1856516152f761aa8a8c97af07f42814bcf8e0e2b22464ca610e0e297a448c70715b9154e2b185650aa62be242ec94b0e0e252202ec1f1089e114c0498283034e0e241c382770dfa017414b803709a2122c42dc05b05da0a9a02ec6bf08ce006c034806b02960d34464847911223bf4036806b00ce017442e885b18022fd45fb8bed17f22ebc0ed804305721274075884a90bb01ac0348bdd179a2f3c5eb813106562172448c8910e0e222a464c06b00d2019c02e84671192216c6f54efd8e1a232a6f5cc0117fa2fd45f68baf092603c40ed82b922dd23265d68bcd02da2f3a0f8c44f08a611fc23d80af015607c4049832d052d231e5a7870716a1226e383895490bf29c42e8c70714e50a5e13981a501cd07c614b80950ba206541358093087e069c1c38277006e232442f81f11bce231a0f8c5ef0caa209c3ae81f1077a226a6f3c6d50df9219e35d830c8ba3069c2e8484185961aba2e8c14b0ba11d5e42087568ba3024c37e8277006e219c2e890b7192117462a885d10b9a176477f84f91bd517466f38efd0ba239ca876c6dd0dc628da85bcc290baa325a855c5630aca2932849ca451c3b1c1c5234de789f238742e88de6a0fb06348764ff981ee3fe23e7c49b0f9d3e5602d907c83a7074c7ca40bf81f202fa847c0852341421e1f39184a0ff03f4170503d8926445a38fc0f70e3d241e0468906917b19c445e48478082211a746c25f1d1940be0ea903ca03f0dcc8cf4fed8dae465a112c03b04493e9624f911c9f2f03c48174f6589b23d927a5c03f211d09b615a826c906b03ec41a483181f220c2691c20f1a45234e24788d290ef078443b4f2b83c221ba194c03f06513c0608d91b29de3079c7d24edd823641fa416c0eb10593abe17c838a8b2307842c84e918cee19ac33a8e851d22034c05c80b71c0e008c2314e918cee19ac33a8e8508c2117c703802301753a166fd8e53016d39ee029823a9cef118422f84e31cdf0f442884e538042008c713c28101ca117a70dc6290e2938460d0859a9c0f0684700c5990da20e426fdc0d101a60a0401a845e9bf312d416580e69be712c429590949b370e1c1de4883810a022444188f31aab088c1484d53834223aa6a6d0a10446352e85588269a930bfc1a24d43825e45126a0c80d0c153496018801f0471348e19982509a431f2400884089a0703d438a4cfd85f20e32676c10301711c567cb8714997b12d40f385c4996f0fac8854b118de61bc420d499387220a547a2491187d60fa44c9490f96220f9c59d490996b20fac59c490780ce03fc795490580963c9247ac61f11db081c11b48eb89c61662471c6d307a623862ff803691ab0f3c81548d3878e11a422248d18c6a469a467c20d1e950f36742825d079921de2568876918b046c7c548c19182231448782211221231610e821f1239230648289090446241a45ec279054122ee02a80b28f6710b4237804301e212441e288bb235e1eec3de87b30fc20fb42b384be917710b4237804301e215642ad83ed216e12fa454c5590ab6215e2b08b4e8cb340247a080d30046105a28fc629235507ce0bf8e28817f06cc42b4019803207cc32c851f084a409c03480bf1815147e0348067003207cc5d8851f0df922562c18cdc8a3f474c28f4659803207cc32c91d303e6006432c80bf0df919660348895084a10a472741538dae15fa00cc01902da476432c801900ce05ac0a988bb0bbe340c5d988a8917700648ec816b1175153e36186bf0a9d054e2be812702a615fa44cc64707f521c626d84fa819b07ec066486f8b2606a2433c06d00d21b0c36b86bf0a9e15e2119c2330c45) (ReplayFast.packedGroup 6 0x2584385892f0bde088c1f59219196e117c407803500460f4440e823b1d461bfc327492992861c2c49452319c0e45bc38390eb122e250c4ac892704460bd4917c355245b434c65b4e0192421c1c48f4c019bce02bc1cd8e01052e10fc6008b3d144e025c5d083eb244940ee1ee903a980304c43838fad167e2e8c87583eb180138066f38e00a15f28ac3848a1a9c4f28ac90e8a229c0302bc1cd8e271c0210fc8578131245a025c911922507ca2c2a916c39b166a17bc111920521d62a64914c2f522ba0c42913c3e915d525a611089689c0302bc1cd8e27087e42bc5028131244e287c1f5922921d61bf44f08e010d8a0bd4374819507160e54915830d0f2e1e7c3d1875b0fde0cc40da81770a0548ae1a8896aa4531c2c05789eaa44f02bc5155225826211d43ea87db0fd61d7428090ad09ae06542cc50af82621c3c383921f2442025c8579223844648361f5920ca15f04c456e90eb156238046018195215e1e7a910cac5166e43ac2f7822322ba3f3290fc7070e1e04c44f68a21140e43ac2f783eb13c6470c6014e279bce389a119c035004608ca90cc0e501a6486290ec5f10d02193a713ce27015e10fc53b8a5513b20fac04b84750faa203465b91fd843e25ea8c2c09708e9434608482f08ba31c342e84e27815e10fc48c85ef0e0e276c52b809707d611d48fe87d492331c1c53c43b59c4e394c742922087370e6c1da891923ea252248cc70723ea252a1dac39b015e389c1da826b087e0ffc48c8b5d04d610fc5aa909d104e1e2c5058b1d1fa3088c04b8290923310fc057826b1c4e0ed41cd8a5f07ff0ffc48c8d4b8e0e2d7a48cc707163e28346a58b5687ff1c1c530439b815e389c1da826b087e0e6c8fa83ff12ba47d448c891e939b230465b49199282255c90f891487ff47d41cd80af1c4e0ed41ff870712bd1c4e361859887ff09ac21f871307fd226e386889a8e271bf4361859903421c1c48b8943243e25621ffc26b0dfa1b0c2cc81a112310e6e7e880af1c4e0ed47298e85119e09ac8fb81ab02960e6c1ff81310e262732600ca291802025c868879c939b1bf451389cd167930065148c01156d3f8e3d083108e2704c421f87129f9b281c54d8c0184460bd41884bf5965e1c245a04bed974a1c245c74713875e09ac37e8fcd0d862fe45f68c01179a42742cc8065093a02144138195070e1d740da8bf50bae03b40e7870305721c4a7e6c6fd143e2cd44e6c09717990ffe53f843f13b229dc1ff8a5487373a14467826b23ee10fc4e6813107361c1c5148fcd167d220e17f839f07190e6e098826b0e0e461484e8821104e1e6c3ae878b1806220c1d786fd0d862fe45f68c01179a1664032849d032a0e1c0da8bf5039e03b41cd82b91fc546165108b371f9b025c4eacbcd0df927367e689cd0e0e295c53c83ff812e0fac1ff909c939b27548c289cc9fa302bc7138e531d0a48747e89223244224c2911c70b12c248860d0914ca43b02bc71383b504d610fc7e8921d15862b845228adb13d6487e2f783eb213a088c86c860ea43b02bc7e88e27076a09ac21f92051f5a47ac3858a2b174a352e11180971a96427290cc2f11e1d3f460578e27076a09ac21f92011f59389e01880331c4d0ed672983b5006a08ce1ef83d104650ed622f80d9042a081c1fb8622815f02bc8fa83b524323f445e75219815e47d41da92191fa23eb290cd1f52431486e8ad8310a4333f448f586fd0daa48640989209a41245be387916ea433486c902921d0e162b6c1f592190442263a90ecba507d6486411089c6a4371c3c3838ac515ba0fac90a9219996e485e40b88190f421fbc908d21106214856110899097bb0d9c5ee5213894617927e8c2eb1e1e0a84151845f00a600d405a80d1020642947e8869aa4231aec280520f8fde140a906ccb72417460c23a43b5815e0ed45e782eb1e1e117c1ee8599070e3fa2463c8c70e121c345b043b59bce0ed28fdc709172d38161a8898e876b02bc8fa83b51f5a0bac787845f0066008c1e8814b1c0a2e8453f8b3d23f62572702c70717462a0459f91fb12bd0ed613580af23ea10fc70286fd0d8616640ca83871fd247ac9009205076a48264b0870b12610ed609883b515b642741f58821104a1fac3ec92078a0642fc23843b582621c2c5d2909d07d62084413879b0fd61d7428081b50d760ed418652059586480e3858b40a4031c1c3878ac5230a2b728fec80d0c11381605791f50e220bac787845f0066008c1e8814b23fa47fc70281311c1b258438489529c0b117c1e8826b087e48045c78b2f17360fac70687031c0a0e1c1ee8598a4031c245d28b41213a0fac4108e0d0fd6173c28151ff95061c2453851fd8e1a1c1c5398b3112aa2e448fdc3eb02622fdc37e4f0f89463c3a843c4f1034e166225ec4bd210d3d26251845e923b0fac7a44919923224748c2c3eb230947e617f90f8a3ef0f5c255845ea3eb06847e0429f80ba02bc14f91f0a3e71b1437e40af80ba1bf436a80af23e30cb43885051835241428f7c1950b11445e17f83ab07150a7e17582a10546445c14f84650d8a00cc1c8838b03be06a2057c44f01261bf417590f70d861b1415082a30b320e2c05781a50742039c0138238a28b1bbc322511d81263c1c286850f07a204dc01b4e6f8b4e16125b1c093006e050c73746538b4a2d8a02ec05d0ca6)) (q (ReplayFast.packedGroup 6 0x46aa1ffcb8d1736271c58b84db043a158c27e87ed0fce1fc43c38f690f420a3c84c831104d60ffa2e7c9cf076a0cb428180b30b9e1c248578bed04463bf41f48b048b9f02bc4e783b5065a140c0598131087e2e348578bed1736088c2f7860b09b6203c40b8f690fde16142e784fc9413179438849cf876a06ac057846108c60394071803500660a040d4891a928f278c0ac8a108fa7034c07282f0876b140c05981ab015e0a7c230846301ca038c25184af1e1e00cc1ef83d1214a0ed414a8623128e1c2c902898f0fa62b6a4a3d205138e2e943e9c3eb04423bf2281c0b3026202bc383870d0a061f4c1968a1d16fe136c4dd8b07043a0dac2b491b28fa71c3c3838131035610fc230846301ca034c01a8033004608cc05c823b0502052c90f9221012e488c6b0821d137d140e0d580af087e0a7c230846301ca038c25184af1e1e00cc1ef83d1214a0ed413582950c464802059c1ab015e140c3e9829f128e06ac25791ff08ca008c8a8919d0165251e4a38607046a2a0c4ec897b043e1bf461f86ff1881251e6f38a768fa706ac057846108c6039407184a3095e00d401981a90fa60a0448dd1f307211f4e85291ea8a0706ac057870723d6140c14f89db0dfa1b5453c8147025608d44be821f17d5140e21f846108c6295c25184af214a276c119897d012e29e410f920c87ff06541798390876b06a4828838e815f140c05786750ce63a4433b83b50fa60ffc5048b1b128e2d4c04b83f515de051c7e583e71ad90ffe05786770cea0ed4281885d0fa602bc33b8675076a140c3398e9107fe246c4e7822314a2025c0a38129046a3582528c6751639273e33b8a0a923719cc5aa43ff8fa6140c05786750ce619dc21f8bcf0e0e2d5c50685ef04460ffc8759219153d0ffe13583fe8fa702bc33b8675076a140c3398e91087e273c5288a5d1236298452d80970bde0fd452483e708ea36b43e986ff22f5275e135909c8a0702bc33a8e910cee10fc1da8503203619d44eb8a75161248ec59f870716792c2633a86731666025c91283e5161129d633b8a5394521c1c51349d78cea19cc33b8a5314ea275c04b83eb07ea051c0958d6c8a07394c2818fcd2496088c1f58cb7102e20643f787a1025e4842925c0af0cee19d41da8673249625643838956a4973f347298503015e10fc04b922507ca492c3838673161549363f58d42a49702bc72985031f9a10fc04b922507ca19cc5865207819a358a7e6c0af0cee19d41da8fcd217f250c38389409f9b394c28180af0cea19cc7e690bf04463bf41f49206a46b1c1c574520f89b21c72903c7070cea2ba285fc70716693f3633a8673166e088c9138efd8262485c8854a198c1628064078819103a1e8484e8fcd13df09ac8754503815e19dc33a83b50a063ee2489d20f102d140e48989ef07d602bc33b8675076a394c281908723be1bec21f8a010e0e28642ca81310cee42bc4f0922b22b21e743cf87d70fde481a50cc7070e1619dc4f54a01887e02bc4898e530cee19d41da8503210e19cc8ef86fb140227b42ca89e3145604c490f8c0304d647943ce4a018cee1c3c51549ef815e19dc33a89cd940e1c1c50249139dfa02ba281c6730cee10fc77e89ef0a06244c4e689168a070fac33b843f0262280438491f9101e205c40e87d90fde48742388503217e28628fcc3eb2319280633a86730cee10fc5008a2aa16f08844b64a0187d617bc90f826b216d27be33a86771402281c90e8821101a463c4f74efd8ce619dc5108707143d394e05786770cea0ed4700843f015e19cc77e8e53246a19d49234e5394f21c1c53b49cda43a208440689cc8b2b1bc4049888321d61654729912723f200da77ecefd015d0ed61da8e06a4930fac304524794ae1c1c52a4efd8cee204e4ed870713b118ae41088130c551bae2f782231df90e6e17a86eb0e3902be057839b24870cb4463522985ea0c2a8f8d15b0625468e3788348815f379c1cd80af23ea0cb4706c89b1c194536054914c815f0e6c0578d419a822eac384832d172d3506383870d065a2e62440c3a1116521064678d48815f02bc1cd9243108222048d18d4104460cb42f7813123e21c249148aaaa3e317bc9148ab8a34704c421f8d410446468c8f852458bde45728d1c6fd21d60e7c35f826b119e42746a48821069e468a6a0c32d215d0d8e1b189c691030cb45f648418e0e1c3492288411102088c6a04efd9dfa193a6a0c5ef02624574601831306d6262a440c32d143921062f7870d0e0e1c3c22780931082088c6a0843f1042427413590eb23e121064f6888110822872922c32d1721490e921832d23fd490e383870d065a29ca920c6d1072521068758883099a46740d290011082039a91fc289213948f623a91830c1d48ee1f58097244948e640a918ca46b025c1f5892988ea11ce8c1918c87370e6c703892910ba24a42398b5f0e0e2d72239cde712520e6c057843f246a297c5aa85ef1416088c58e80971a821e143ea8821052611cc32782d3096e19fc357523780a602ea91acbcf0e0e43ac5308a0d16ae2a7c918c5ef0446486617a8c0186aa45c2494c39b1c0e300480d8de7015e0e6c7038c011c0210fc91889151252250490c89570bde088c65b880f103a193c37f8235246730fc37e5219a1d62564493822305ea32dc40c87a1025e0c42494c43f1252) (ReplayFast.packedGroup 6 0x42bc87582231eba36543848ba9097a2c5a6cac5ef15563f3417a8a25104136465be87091719294606d862b08c6008c11980350476118406980b7095e128c0578bed17ea38348578097044636546cb8a511b21421e019802302853dbe37885ff0da53d7e2d385a316d502be06d862b08c2128c05785e501653d765a986ef0af93006467838a94331b343648a1896372824365864516a6233c166838e94130e441c682c9050102be06d805d141245ac23084a30bca45ac231803508c2039425184af1e1e0a048758023015e037c600911d0aa21c1c3868b1b143a2ab411182f506aa3a463718e2790920c2a600d16b015e118425184af1e1e118c01a80e5050200cc07181a911060e4417987070e1a2c6c50e8aad0bde088c6004b6986aa0dac4c34a0981b618ac23084a314112d8e17f8fec9433092c322462ba2d601722cac5a716d1101e367838a81b7017436b843f1aa61bf433b86730cea036c2038a77123e29544ec85ef012e16541f38a4c8b2b47f491e440781b601745b18d530c56383436b86fd0ce6354c4ab85ef0cee245411189610cea25048ef9087087e24ec8ee83e70aee183c4a68819080e1e844ad8595124a0bd448cc353061518ae06d805d16c61b5c37e86750ce619dc8438919143218ac36b86fd0cee19d450285ef23be10fc4fb83e71c4e16544f0922b0252470c8ac4e2787ce17bc86d8e268c5701745b180db210e1b5c37e86770ce619d42718599123228640ca82230bde1b5c37e86750ce6477c33b84e3087e477431585951d22025c91e83e714022a4a748c5ef09c62a6417a86e9144a20843278bf50e0215dc590835302b2458c7b74a258f36203418891070c1d18ae2f78a25012e18ac91e921d18070f9c5874a2595d22ce45fa84070aee2c8250cc4e30b321b5c37e86750ce6477c33b8195210e10fc50f8b35012e18ac90e8b9d0b2a2abc500c2f502520d4c7af81b88c57209c412875d0fb24542203c6e70bde1a0490e84070c55246621f8a2b16822e9411180970bde48f43abc3e7162d036e02e8d5301b61d5c38389208eaf036c02e86d70dfa19cc21f89190e0e17bc33a867714ae276c04b8a4f07ce482c8c440db80ba1d5c38386d70dfa19d43398d5312b2250c2f7889b23ba24f42a885772312253c40a836d01b51d5e5b1805d09c616640d286d70dfa19d43398e9123be19dc0ca90871aa610fc38391f323ba15442bb81630eae165450085ef143228944fc89e3231204a48ad8c02944b138c04b8223247a0f8c1f3851115f62a540a181591f7e35ea50cc5ef140e088c0948a1894032cdc5108ab1012e04a4601890f9eba06e23abc7570bde28044878a2513f21b7c8c4836d173f3c4437c490f8bde025c111923d121e1b7c1b686f922c620fa500cb3b140e088c0948a0121cd1d5e59b8b9f14421b7c04b812906da1d5c37c51f38dae1bf433a86730cee10fc58d85ef0e1a2cc450e8097044648f48f8c3e7160d4776271850d219e0f448d9c05907f146ae562809713d9467637786d2a2c7138c8b1517ba3e2442a8b1c8110f32442c883831296c7017436b904100ba138c6a990870e22484c22f80350052008c5b15151812e11d40dc910787c6049c28850a5a2ba0c4a828c2ff07520e2a3abc75703713f365cd921d17253f2e07c80cc9f7f138c02d80570a2108ce3398232815f19cc2308463094612bc852823280bb0174921805d015e118425185e5118d3c3e33b90a49dfb08846194ea389b2394e1f4918f1bcf458c40b4d4187d63bf24b2c4d916c9174e111822112c90176057805d0cea118425185e50ba52cce3eb8823196e48fc23a45d38b9e017433b80af0cea11840728463006a0a0433985d301661c44383870921d62fb45fa90af16fa2aac2f783eb0446136c17a86e916652d4e12686448ba711840728463006a0a04011823b07a2128c0598711163643ac5a98b9b168228ac1f582231d46174c74f4b538bde1c3450e8b7f16622ab411184db07d60bd43718b339f1e442a58dcba514eb1c345c8405d80ba02bc1ff405d80ba173a375c351061501766f380af00ba1bac1ffc3ff0bc91bae05986fd0dd6128c78c8465006a008c11d8a75215e2fb41118c3707d22c2658b8709160929d6383870d17222c1c50e822307d230da375c6fd01661c4421f86eb0cfe1abc11a8a75215e2fb41118c3f14a230ea53ac2e70dfa024c21f87070e1a2e445bf89bb143a088c1b5912f1866203c1db8f6923ba3d82375ca75215e1bac5f64a758e0e1c345c886eb143929462e986ff173502ce2e891fe80bb02cc057805d05ca0bac7de871109b60ffc90485e10aa2441c52892050a0629765d28a5b8e162b6a528c7070e1e2b742818ac480bb02bc787805d08c10ffe25183fe939f016c1fd46e587d6432a281c3eb053f48e43f684fa80bb0a7c02e9178876b049c18940b3815e02cc1da85030466350423145cf9f7e1c1c8fd4503815e02cc1da81ab052e04c42e787070e12289c5d08b97065a118423185031679173e05980af076a0a5c09881ab174628a45d5870d17320cb42308463167e140e069803300460f441f580970172052c6b643ff899a11821dac0af03560a7c23084a3095e42947d680b3815e10fc05981310a060ed44e7832d0b9e08cc2328f0f0c8e0b4c85783ff0e122e4c5be8b050be21a04372921d09b6)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc11182f50dda05a474486bd1c6e1e84193830aa41f15441f18512a3c31c448f08d910baf458c0d08f4514120e4446785d6a3c31c242b38701171938167029199a03e29128a0c5bd21c91c0627188a88b8b171438687090e012cce8858443101e3da42c44a49919e0d32380c13f06423d140d08195063a1b648f1871106ee2e3455c862b16f21384288805b046e00d48f045c58e1a159e8f18bed118e159c2e28b9b172e286c53885ef04461c0436886c50d9e0c1417f8aab208245045978a49196e06842ce880f087e47dc40e8fcd0c9e19fc58d47018b8a286c2b38a7104462e5c2f78b9b118e478c3888b33149245045558883032a4a34875826b073e286c5388223172e1afc600834f046a30d409787010626466492b514185ea1ba4855c6bd0f420c2c1a889b89667286c1118b970bde23a45cd81a11666220c1c88f4514122cbc55588cf0bae32dc17a86e916d6483c40745c58b8a42ba40dc09508e9176e17a86e91035175e0d08391042a00d41c683a3221a13a42dd859d0aae3d4c22f45c5918e159c2e282f30d8a0bfc05985cf0e12088c55c904117ea32dc40c87a106160d444e345c58e22231c2b380b30b9e1c2411192851b22175c55c8883032a17145fa923921551716441819d23c608d42e245d7a50a36442b380b32282231a2e2d0411836176c2eb8c3b187e13242e252858ace44ae0d091c2966706841c88a09042a233c1c683a31e8a458c7a990410aae1b0c3bf88a892d30b4c1474567918e1b6438885cf215e17bc2b39041165e0fac3d39223088625a40ca8b3322551e9e17c81a119fa1e9c1c8456785f21c442e786d9118e1c249428b8d2082159c5a0528da0822cbc8959239a47232da945c675091541b617c901b20d94a2627585fd23394a1e1f58913196d4a1617c86d9034233f41c890410f4d4a0e27590f8a0db43ac1cf8377119e3004379906ca5033f3c25f4b338ffa1ffc4068b3292d30be45248b9707223d1413583210caa049c41087eb12d1472e1f58cb7239621c293fc7af0e55497607e82b11f0d1d2617a83550e91471617a835523893c46788912e89fb20fc40887e9225e497427e44bd8dda12f293ec37f1e69493692687fca4f748e48854ff39fe60c427c7cf8f196d49e626f84bd82b212f2936d26d173142de11190b6a4ef472c65b4ed5a2b6442a74ec3e700e63a7476a8f231a7512f625e8586a4eb13641f58559053d49ce27d9271a396442a391c723101d379e6f38cb6a4df032440285aa98030bfc6008d48a4db2dfc59889d716a1406e018901aa4d71c74407912ea4d304fc0df44ff82b213fa933c2f50dda206a932c6a90781498e0ca81bea45701cc9159168a4c3416c1e050f3a1e60594018925f860e282285bd0b713b5497609382190641159e2b389d6a4b70f8c3075259812a07027b8c6e91ee1495e2f78650a4ab088c148902106254946111829124a244ba892d125141122a60d090b90b3a035445452538446475c14892518f162062927c22322e5470e8e18a08897b12f4291524ba336193a921c501239646328a0c2f506a6450289ec1a1227948fe2218470a477088c9144bd787d204bc1a98bd6a457205c3e3843ca32f087c91549d788860fac43891970fda065441189d707212f5e1118bd68c57137c2d0862b1fa948e67b4880ea4570fac4389225a3961842911cb7f0e0e364289fc2f509b644fa910c1bf0382487e0288148a433435c0e0521381a6171a3d3c1a10746461c0698dfb0f4e3842908c57115e148362758f16a41712b4230520189d61b4a8ffc4a308c147f621f83e30909292e22f802314951bae17a821d0dd547ee46791f3866e0e2a872c39121ca0e328e1c0210062292a8a8c4ad08bd36561038d94a2572cbc5248b7d1e162e5a855d0ab21322d042218baaa157136c8954b4384d602541484af586c225bc1b88a2c94b3159c2b58b048edf15cc5a843998ede0e62525c149037d29265be84db169d25a62808b4e8adf15bc5268a710ac6297a2b7c969215615bc5244969949615a452c40d581aa25a2454c4ad0b8d221600c888490af3d441c54557804e085c13d80e68aa7155c2a9857311522d122abc8570aae454242bc8571685155e2ab856915e9458e047802d141138161b683651c094546582855516d541b6441839f033a058c1a140dd81ba09ec836511d8dc61b845185107948e0dc44be50db871a0e3c0488f50a1a7023c048838ea0db3d4401b901b833e28227aec5610aea2bd27a8c305060e00da737c08f20d938167028a8e9b2b0afc1404aa18dc21b8c5504ba387a2117a529c8cf128b0e7c17f894494a30874185496981c2079c7b0458b832a162a487c4df1cdd21061c5838d119e06740cf89448fef2e8c1f58b3e8eb343ac1cf88408ca70c2c3cc87f48c571ff43fb8f50897b1fdc3fe43ff8dba1b8c55b43df850243aa119c6b521a5017602e83ff0465017602e86d720d6138c2cc81951aa602bc14b901b14a645ac36b86fd0ce60f7c21f8223097a1c1c5898b3d07ce04a404b875908e912f65d58b3f012e04a41b6890f06250f7e5d18707174108ce05785ce81bf168c32940db844625a2057c0db07fe02cc06d862b08c212bc25180af1e1e1c42057c0db0c56118c1ef83dd004600d423084af01ca02bc06f8f3f00ba10fc119828114a244745f6871117ea) (ReplayFast.packedGroup 6 0x2c4c524812f14e22ad23f5c5230b7a07c42f788cb099a176e0f885d7203617942f4859f0a5a3f849108a49032a176c5098a6b154e2f5c57f45db89b6161c3fe87eb10e20fa458b8a930bb62932465c1f1099a232c0f885d722c617942db80d50cea3d6459786af077a02a48244a49a1d60e7c52448e98bae2e2426d81f10bca17a42cf85250a5a4494589819511d116f67d685bd16d327ac5a9c70b145516f62de8bcf0cea44b47de91eb04461e9c1f4881b962e1fd63858aba8f4f49c443845238db2410225ec52316d2206c5a987a716ea2cf45d58b8909b20fac2d384fb0fce3da42c38195110612f455a47a79bce1e9c8e18195196e275c1f58a1316ca1fd45354cb7964a2c8452a84c70b4e49342c347a7a0da38cc4eb83eb14262d9426c84fb0fda20543d38cb69c672c945908a990b4e12f26f3cb8d13ae2d025a9c52316a5206e2918b69168a2d845ae8b1d1bce06540d08b49098e169c2218f0b0ffe208c84e826b21d6206a6f3cb1d14162d147a2838d14120e440df888303820e8c0108035153a40fc74290d707fa05644d5821f1c6238d42348e3296d32f3c5a98fbd1f5a275c9024b538342282401081f103424864573c57b0bd122a61f38b328feb13641118de68a4707c457388a9099a19d42f280d50b92039425684b50962121424383df8cea410435f8f4d015a0fec324803507be2d4a06ac19d01a912f626c86ed02b212f429181950fea06fc3f4916695cf3eb40f88b690cea44b45738b2f012a3ef426391eb0e1627ac56682230b4e3b540ca85870ffa20348974ed5872209ac9284ae78cea07c40d08ae7004e282271bc6e70dd22a8a5b4ca2b16f22d8426c8675225a2a0c1118b1707d249ca597c675099a121c05784ad1f5d2b9e0d091f5071a0e447a985b30b6a43fa538c353232123a61f48f6b0b0d239606985c8915306841c683a10746458c0f881a114123d4c01380e7089e16cc708481b897a2a72281c4d90a051f561f48ae88f4f087c4d9465187ce45a22b3c2f507ce1c02267c3eb07d22b9a263c4db09be2d12193c4cf098e039a0f8c32723c6159c0f845f18be2194235ecb6906c228ca2e2c2071ee9159e38685668b7b068427485c50b7a28241c886f30db2449a2ddc0950389159e19391e317d90c9e2e785bb0ace1af419382ff05e642ac3838a1d155a45ac1118355166247c4380ced5061516ee2b385ef0d7a0c9c17f82f905e61b4450d88e911ca29c45558223144a1f543fe882117361c44374916b1c6e2cbc2dd8b7d09be110c5b5864f1f9a19fc37f87a70b1214440ca83e31036070a2ddc6bd0e220c9c17c8a710da2159c50d82f30bde088c512882111ca23a40d090b9115216742dd843f0e02193c7e6867f0f4d159e85585670d7a0c9c17f86c505e61c1c4638a1d155a41041118355245a2cc2855c32705f202ca744c2232436442a5b6ca4f2312295a58dcf5907811af638686bc9543193c8cd85888f4f1b1437e82ff060e0c14367813d006e104c58d83850eaf1aa41de46bd8ace0c9c17f82f90d791c0628881c308fe39da193c5cf0f4e1c443808757064e17bc7448707154213849118a1d06da45ac111862b16622084221865504d643ac55682f506161e7440a9189160d2a8674487070bde0c9c3d387110e022db45508a1c96db43ac441826b032a2db4911916b09be2cc422190c51e152a863ab82231d1217bc19387a70e221c04550870716da488c55684df23890ee61be83b89d1317bc3d387110e021d5c1938a1b16fa088c74484e1173645ac59784431faa18ac1b489b89fab1ff441086550c9e09ac37f91ef07213a263ab83271436088c3d387110e022df42f78b6b09be3a2455586ed1c6d3a2619387a70e221c045be8b6b09be43ac441826b032a2e6c7af916b0b0e2cbc3ff844323c938de17a90aa846708cc30548e18dde1b4c2fec5fd11c11e9e2e785670f4e15b446347a78ace1d5c184832723c61e9c383926d143a41041118e368e931b8c3a44e37846a15fc61e47a78e2217bc2b38757064e06842eb888311522a8426b87070e922ab23abc7570e0e1e9a380c5d70e0130067b7803696a306841c645bd8b7a17123d3c32717321e9c3ab832716a229cc2a88327027e430c2b08b6c96a317bc3d38757064e29cc193813f063a0c841a782190e2241b455686e3173e182a3d3c757064e2d4453987110db241043d3856d24d91d5e19391e3172e159c538813f064208647a2819503422df45cd871120da45ac5558b2f18023d7c3ab920f166530062708511128b016c1fc8035046d1d5e3748b6b1ebe49e2193c70d064d16f680d81a109d244341c68a090b3a16f42dd83a90042009c01a845f229a22ca2e2c1a122824432193c5c50ace478419384e10e221af41cf90eb0de63fb4600826b0bd60d3c38485670dae2a0c5d590b70c56208432a844320822fd235ec7090dae2ae45418bab14560bd41a985ef04460c2c3ce88152082183c3ab8b4086c70d8c572462b901a1e6c189830b024e1ae492d8510864f478480d8711064e43ac44188cf032a06744a286f10e122de45158ba91faa1ff44069131138d0c9e384871123c2171480d8327032a1af40ca8b791faa1ff471b862b156938de26f85ef24ce2ae235eca350c56298a193c5811e8a0e341c885bf16f22a0c5d58a2b15720e8c46785a109be)) (q (ReplayFast.packedGroup 6 0x29fc4ec8a63149a295454182ff11060f9c1ff819514d6169c4bd821f1665135e0f8913b0bd2178c26584d30d5603541e083bd069e0e8444280e6899f009c0f8812d097a45ac89d857721e629fc4ec888b14c628d45268a55150605641f380af14d6138c0d08d5323760ffc2d984ff230e070406a850b060a3d646fd8e7b1c62390c1428e40815f1bb426f84430b4e1c8425c4027804e02bc17f87d50e910dee2a590590a8902be01384bd025a1b5c82083ff0e922104383870f1f5a3ef456280af0886133c26b837b06da3bba057d20b015d21063a4812d0dae07c482080270aee1c1c3878fad159e2b1455e85ef06da20ce37087f7973e46223eac36d0e0e1c3c7d68a9109fa27b23d2c3e723ad1d2625e91ea89af1b5c0f8904122ae1384379813d09ae1432363c5ef23111956503918913f11626135874889ff06842ce44d787a60fe2013c12d0dae07c40138a48899f07c42f185e901aa132c2e443ff83e2138c0d08a09006a1f52013c4bd025a1b5c0f885772082009c8f584ff07fe06fc0d08fad032a1fda1ffc1f1025a1b5c8208027037e12f42bb81a11f5a47ac27f8195099e14441f187010d760ffa267cfad23d613fc26b83ff9f7a133c58b8b4107ce037693d8f0a804f1e9417f901b22c604b436b81f1208212f42bb813d0a0e142c0138195033a06840b18fad0bde47ac27f85890716210413588cf0d8e1bc41a1834f053e18ac3fe88210caa10fc06e85e50b3e0ffa06ec1f10996134c20e80e707c203722c4c4bd03e204b42bb86d720821e9417f802703423eb48f584ff033a065428383a90b121fde1b184cf9f7a1c2c2674589853e155c2f2859f23d613fc31587fd07ff3ef42c484cf0886480a013c50705fe07c436b90410aee0e3450483ab0752009c01a85570faa0ffc8c347d59aa6438c2ce47a5897a47a427f8fad1c0a45cc17a8a8f0e162ae227fc4ff04462d4a239c1c108e63d823a4c43f0ca9193e06880cf0759176e511822314f5175e111822112d516f6502822314a9155e26584d31165140e2f7864e89ff174c52244bd85f204b409f832103e2426c7a2819d03421b5c82084bc899f2b345618ae51576169c45444bd838a014c230c1c521ae02dc1ffc8e50bc90f7e2218b20853f006445a412d88c212f409682ff07bd04b625e829f025a0ffc3838a8114522adc11182f506aa389a25ec29f025a1b6482084bd1a961c1c5c58a29167e465c4e244bd853e04b4230906d0db2410417c81a10bae0e440df81c1024e3a14708859f1a961c1c55b87f709fe2dda25cc5a709790a7e0968707053e0bcc362830705f20bfc82084b90aae133c4f18aa9146e20cc54d44cf8bb6136c2de8502853f04b43838461053e41b41ef429f899e44ac2ab829f13c62aa451b82230f4e0fa454a429f8bb6136c2de829f07d2293a2edca1514da088c1aa82f50e020fa4580455794c22a7c9188a0c899f1b6482085570bb6133c55489d71535133e371874909b60d8426747498dc62c9c1f58361219613722edc1f10db241040d085d71412070401090d715cd155e54f8a0d135a1b8c1b0821f1e221be2281c4db0bde28dc3a48a5687bf406c0f8913b21d6220c1cf88cf033a0ef417382ef050208d401082150aae052426581c50bca02dc25684b5096219d41ef848488c304b428182f905fe176c28182ff05f21b14179812d0bde2f3c387904108c21e943ea84db0b7a277454288338446472a3eac9e5150e2afc111922e8f4b28fc5168a3b09b61d26371916488c31b1482084608a073eb4096870f025a140c38389ec8a0704b45e7850322561c1c7de91eb04461e9c1f48abc8a071c3c36c90410a061c1c7de89d71589140e0f88a710e0e2b3c2818ac48bbb0b0c1d645db8e1e290c4f48a8d04462f7417a8e908b7b17bc3a444fd85ea493a26ec83f0df1133e27e86f8897b137c7a7412d825a0bcc362830705f20bfc82084bd0972133c26e8a27167a2e2455a822307d621c43f887a1123113762f784dd09b616ec3d38833044628ac37489e08b770fac3ea44dd94262c94553822307d61c041a889b2899f295453f8a3514d62a0c1f585ef09b61ba441944bd94162d7458e8a5f044617bc25c8b4908862bc41f38e89247a049c2dd44b983424882239c0d1016d118617c83070da207c40d090b90b3a16cc525415189be1c72096c1f122c612f42de8461025a23e47d6815111d2232c36c8a7e825b11842de812d13ae281457483e908e61e9a096c4610b7a12f40f88a71165e458c46c812d02a3132c2698151238606747ac832f81ce09061d083bc82a3134c26586d90d56461c1de819d110104b625e85bd03e229c457f8461099e2c9446b88db11b2284c5978de70bde458c2f285e90bb6149429685b701aa1b648369125154e3d6458d86e9077a0d3c1ca83a1070e26cc459821f245601cc0749287053e432c25c8127025a1aec26e87a5038a0cbc19880ff0bba09040a84b2f83e229c46f38fbd13ae1c2c5614473843e2682230c4bd0b7a07c4538901b16ba2c745a4844308c212dc57883e708e611c2230cb1d16ba29c45a484430bca17a429585b71fc211841fa8af107ce3bcc7388e4d1df210a40b58d3b00fa3822538c5b12219292681385e88fd73f3c26145bd897a07c42de85230fd62d7453f84cd1197289c11181f1203617942f4852d1fc2) (ReplayFast.packedGroup 6 0xef276ac1e502cd32ee0c08de0956f32ec55b8cb893c3278404b8a989b6736cc0b98cb09bc31d1c6f04ecf80660fe274ec16b02ea35a2748c08905560a147c447b78f6e1cd249cc93d1272168c49b4e8d83ca3c6a745c20d058e093250dc11b14353a1602581489cf712ac1eb841e9ce308d480a8e4f85ee0ddc02b831c9c97425c2058e438022005c11e4ad99c862b640f789329c8707d40f689549c83109c8234e3787a2454271ac4a10d1938ce22b859c9c63044c0b24e2783c6059a708c13122b108ce35882328477016c11d4e05827e3de26fdc4ad08b92a1636c8a849bd313b42a54de786ee3de26dec37720c12df62f7881510462df43054da180b62772681c2ad1a0536761c686c5071e024437e866f0cfa3d826c9c0fd0981354e0de81a88e77017c39d4cfd8cba33f402e479581fa0b7426087e50f29352e2488519235d34b604882c701cd349e24b83c9081133e608781c90331336608d8f2a89f30f1421184f907d932ee0bf81731b7532de07a807497bb17ec5ae4bd78cba117a5bed257043209ac1504b6d8dae1b4c283832096bb19c485447a58c861e9205fc03f017d2d4e158907e948719ac5214b458162420a483c1e7120d211e0778846966703b47a54b2f806a443a593c629223e3ea412342e985d20b8c0734b0780b23d1c0a24af58af631ba572c8110c210bf617e831c957f023404984889577023c049859c957305742a588cb0a912ade0bf816b19a5228638588a0914f1c1c38788a6952b136c2804a8f838a070408a9100951b01640a445a59ebe16945be4a878de648024bfc37506c225fa542c2f721f12a06383870f0aea2af2162c693058a1aba0a6c5b1029929fe3a38cf91b7a32ea52cc5b10bc5292e272851094871a3c3314a3f8dde467a51dc08f01220e424eec09313b928de0f3838c945b28b47678da105123a4a516ca2d050a0a2c6ce4a2d9b260a1c74542f1894e171a06bc0cb01ae0bc2162c2bf058a198a50dc1dd02c528460708f9093e3010c7cb47ab8e0e1eaa1aec35d06d228d24f4c2f9063927961cf837c87bf2d941ef8b7493bb0f4401b47ab86da0dd44be41f383e637a466281731b8d1a2634487ad0f55275e17582a683e725940f98ce092cb05ac0b68d00928f220c1be491986fa473247cc97d0e0e25ea3f9c1010fe51d2627e87070e9123a61ee845c91cb0d241a281e302c522e636a88b90daa210490648d9819e239246bc2d10d35232e258841891730bdc8ca434b86960d0a45ac37106b6262a454cd2d1dae109476d488ba2a21672263c4c712ca2d22444c6f10faa1b4a267c4cf1a123a3474045738ae63d72442c3491103047c36948418de6467a41ec135006d20ce17d82fd006d1f5618087d48fe74694357472180aa3e7a2b1c9f71436158c50545358a6a14a4369435986c61c1c1ac44cf8e42133a3eac303006d1e96167824e8d671acc27d45a58b4a2d923b7c32306420bdc1bf474994b248445a7472184c6095468b46ed827e0c8a32ac6f309da0c0c36946539e0e00dc09b850e89fb13f426bc4d70edd159e058848686cf1b441a243638ace0d9c1b18a828acf2b941b68a4686cf0d9c88344fd962e2d842b18b9a89af15a42b28b06899f3ab47468d2686b3466480f8369131d0a7e14f835906de262214fca8f06ba263a00cc29f00321c1c45c4117822e046436944bd86060d1225cce0508c30db457a444d8742412a06ac0d50ad6156457c43ff804e15440f8832f899a17a20a8c4871f5e1134797412d8ada15d44f840d5968a157c5784027825a1b5c25e80270dfa118425c80d5107a054206ac1f10dae1bf489d84e10aee17a42f1850d0996134c35580d523a60cba0a8c3ff099e0db43838151167e2adc5148b1507ce0bd411184bb061505462f7815115362a944198a9482a317bc37182f509fa285432a8a1102a2203a267c1f10dae135c2bb84cf0e0e11ca267d11d0e0e2a042f78b9f16d90ffe0f886d70dfa44ec27181a11aa629c41ff85b309fe06fc8c381c101aa0bcc182830723be47dc444812709a603fc0b18b1b069e159c38384cf061a493c3ce8b3f162a20543d244cf940e251c26789f88acf1c1c5328a37149e295c0ac84cf87ce203225cd16b025911ce1b08a3688c307c409686d7004e133c8b5847305fe43ac441839f07fe09ac0ce83bd07760b4c17386ab069e0a042f48021006a15dc23083f908c6141c25c8a13140a27dc4b582211d3a110c51344b9844618ac3c2828e88e7009c0f8812d0dae133c8b5913b08e617a42f186ab01aa0f041de834f07420a7c84f447383e215dc3f987d50da20bcc23984b9144e2e2455a8bab16ea088c374865289731bb42b3872109721d22239c1f10fe615dc879913b0342354c8dd84ff230e07042ef813d0a1647dc07f8473072a2104111830b0f2e1e8c9278ab517563dc45ba4841941e28144fb83e7101a05644f0480d9c9e33642148e4a8fab0ffc3ea47f386a60da44c447d58faa289c5c48ab517562dd411186e905ea194a3eac5ef0dda159c3908749044612e417a8a9908860f9c307880d1fa91d265078a05015e278225cce3704460c2c380879707ce1fcc59084b915311c8657c8a93015e2ba22b3ca2b15722c5c2b38b408ddb2c945098aa715fe159e11185668ca7194c25c44cf83e204b436b8027097a45ac26b8577099e))) (q (q (ReplayFast.packedGroup 6 0x17b41cd4941805e305a304c6d50dae25744ab8951129218244a0456f92a604c45a745638db21b5c2b786d50ac6088c5aa8deb171d32c636a86d71f3532be4a4812f123d305e36a86d70df60074049848707f92f4e3858b7897a304bc53d44f9825e2932022c04509f10e6615c832b0732091a55bc6f106992a8655084431e261adc8e44aa188862a82521c27904fe08da51bc0a7054d28ce110835105ea45ca4f0c52b1e61277e01090109393014405d4937885e3b6249ac4b5095a422244ac1e1146d214e3b78380909f1b641c0484d80be01840328cda8ec707440e48ccc8ec317540fb474387620abc42747238dde1aae29490848c13136c2f783eb0c12110c391467ba2ae15dc310c0590a19120626f914a85b317ec52141b189020b640d88e5c81df0a2c0778f3c8b7b045408c85988b23133424245058d1e4222240c1b305b10d9e364836688fb0b341264441893e386a201c403182e06cc5e84403836206b45e9430d80463c8216ccd8b035a362216ac9bd12f6088c4b5426f843a087c53b421b843628cc10e89de8437088410f89c88303060410d817702ea34da10dc18119aa063c6704181831a062c0b98e48803741bc0c0801a8407391c669842b1c89065e01783f88303142c099c6a70bd1006e8d482030306006c2f485e31b7207ca00dc2032352006c0b582d522ae1b5c09985df1be6100c07683af0b96337c66d849103020724665819719ba11ac3f58328832f11f425685930ef5060601f80ed03ee1d843a6872d0136119c2358cdd095a1dec2c0859304de332a099c5050406060407691a9003600fc2e583af02d60b548ab80850dae179446a813319c6336c53f81cf00ca12740fb87610ebe1d3439687c90132065c665821b19a20e1c66b82af0d562ada10dc2b5050e335c1db8ab6832f338c0ca8cf922262252099d1570bca2354282820301da006c2e583af1436444c09981c903ee1d843a68196826703b48d491571436080c16a803f003602141d785cb0dae13d46788ce919d6073c03283c903ee1d8c3b087430e5a026414182d90e3204cc0fc821b0612339c11d86210df90b6650d810d1106059216ac17f0407455c00d820305aa0b642f285e91be6100c33d42d98dae03b48d4801b22ae080c2f485e51be60ebc2e58cc3197e12442018caf039607dc18682d88807286c4418ed4861b119c2358cc107a241548a842d985b21d9a16ac095038a3f6c49d4299895a1dea101d1a9012a07148ab801b04060a6418682d50392073c4268a1b1bb90b5607691a9003602540e28203053200e418685e322ae24d446a8505075e05cc02f80850b961b5c0fb87630ec21d7c393872d00ea026c04c8403143623ac88989370902386435584411bfe0b543e444818b4e24f2201cdc91b82127435587c905aa36ea186c1730bbe36e40c68dc6853327848ab85e3198e141446a8935197e14746578a1b196223ac8898dc5126d080e07691a9012a07148ab801b075e172c36b82031436164428285df053221340fb830d0ebe32bc6638803093a14742d7870712990c3614c8a1b061a05cc6e4849d19721202186c403061a120214cca1b11aa214c65f4203a2ae235407691a9012a071400d83af0b961b5c14c81c903ee1d7c4018203197e16f44758e151e32383c24c8cc88b7b177c0c68e1284070ebc076801b0b961b5c8d49157053207240fb875f100602540e282030b7a27862ef8db9198916f62e588eb198e3c6424e8cc91981080e2de83af01da006c2e586d72352455c14c81c903ee1d7c4018095038a080c4758f1902e627840e48dc91b8612746644203a2ae177c25381e7040533166628dcb82ee32ba6e2c583198136e68ab85df03ca143c27381629b6708348034cc98b06254438385ac853323540768085075e172c6588dd700be10ac6ed85df1bba073c24e81f70ebe1f246d989e1053237524f0c06903c6389c0b18339067e0cf41a083a50056007c0198885064e18541fc484d839e072c6e4430d943603b40b981df00be0ebc186859708f20f440f486ab1f2a36ec6db8263109a3a444f04cb983be286c02f80ed010a05cc6e4830d0b02165c2d5847903d2201435580c91b760aac4f0c2b11b7219746e5430d83520c3437e49b18b0206a23fbc7071361006e36b9027003516462f185910a1d16f636b84818d560ef214cc2af05720ad46e88dcd1b9e0a6437e430d8902007c01991d083d3128c5d1401b8dae0c3437e801b005319dc33a89f7012e2ba200dc6d7235217a428586fd0bca37cc0d981af035602546e9801b235217a42f28df30a161b5c2bb830d0dfa06bc0d98dd3143603b404283af03d200a433d8cbf198632bc03284910c3619d434e86a90b7a332465c809705623e722decb21166a05644f083770b7a08d465a467b82e637142148dc0861b1b5c37e87070bd2142c2bb81b3035e46a433d80290bd215dc1f187f70d621ad437186e1154a0ddc532830d0f3a205430d860916e11fde2f4855107c61fda5cfc01f1d9d1fde33b86750ce619ac5cf809713f2288451485ef0fed2e7e59f8b370bde2e7c304466d8066007c337866d07f1374e6eb8dd9085232c233dc34f24c900a60148de11436374a014c34f0316378450d8cb080370784047867b0cfa006c1fc802900663b6a00dc1e1011e006c00f8edb835216cc174810b089a) (ReplayFast.packedGroup 6 0x38660e78d5e9c2f14fc6bb4e1583ce1974709c59d0b91383e8058d669c1718f403b84189bff019c08280e69bb70cdc19f8dd99d3a356a6ebc429085635cc2ef8d749ba3073415787c89b931a8c0854dc781120ad47d54db5855a0acc6b390051ac92fee1e990fa8b832fec2e04db3838e072c0e48d5b1aba14bc08d81628b8303ec032848f0116402c6b38bfd0b821f847d581cf039607246bb8d5b1aba046c4d48fe11ae935fe0f281628b83123c07d806501162ff42e08d77039e3c722e0c7bd1a4e14542e081cb0392356c50d8d5c8b832ff4032808b091e03ec39c87cb0f921f743de85c101f6123c6ba8e41198f46a488445c1891e022c7da8d6119b235bc66385cb235240246b680cf01a610844698d270b02170266cd0f10c4a18f49034cc7891e1f748d48d6d2212108425f4bfd85520aac15682b11aca358c6d98d7897f710845f9d1a91ad901d607b807497b70a1412a82dc8a430224290473d84aa09746b08c9b17aa1cf46b94bd595ea3ed464d4af581fa0aec12e8429088107a623c81e8948b11e46b6493f8d0e119c325845e909f072c0e48d5b1aba071466c482b9aba20a60e48d5e80f3078c0b381610a5e007c6ba8427085635cc03c8c9a8e5f0af424a84170832145429f85330c4a35dc6ba870503b61a2c81e8805105118ce31991368c13182469f84291df5182621084251aa1161618d8f790a7b015c0a244c189822ecc0bc8c048983062c0ba8bb0836306c48b044b98a62149c36944038a6e14f47bd417d82fa340473681791c5105f60be817b032238920c3c17b030e06346da4363987630dc2378bd485db42bc38382e58e1a2872144c2e505120a146bf42e59af60a1c7164227959224c40988a4481d7137c2c24099a212382a026c04d1c2e11b46b9404d88de11a46b840498db20bac1c0804901d63082024c09905d6373c6e386d70db23a14175884f10561b6402484b9180e05ac5f94049844e01341758bdb109e20ac57a806b01321b5435f86c50db21b0c17682e50cee0a0c1a38bfb00420124027824f0c7a1cbc5fe82a5038a122c1c387a50b3e079c6ec84ad126a167426084030c121c1c1b1890d12423bf44ac44c197ee108426047a58dae17942bf404d809a1e92415cbdb0132371c17682eb0cee373c415893e95eb3ecc57a4bdb9b8e0bac57a86d70db23a145ed46438966190a3d2c6d50db2081411c46438f4a190c01a841e844f026417582271b9d32563228648844f089c6e382ed05d619dc415893f17b71b641c083591baa0624637493f8db23f8442783591f663df48d48dd51bfe31c42f28bdb18da071424581b308de175449f4bfd981a05ac5fc4af581320bac6e749a98922176421384c4844f1b641758381044d1cbe5fe816b181d089e04c8dc70d7e1b1436b86d905d60d2425c8dd1180e05ac7428bf281331b641758381013106166638c90813302646e386d70db20bac0758c21243e05fc6ea40eb8db20bac1ac4099830a03dc07586771bb600ec36b86d905d60a0c1c083591c1e089c04c872f0f7a1c9c03a8259188e1a944d4863d18e6189463584951bae103c28a856115e9089e0d58dc8830b1b64175838106b21ab463640eb8cee376c10c82a51b8e1b5436b82eb05061ab435286490c4a384c5f18c9501d63134035863d041a321c2128c7d07ea121c4ee805917fa1b640c240eb81d600ec36a86d70db209640fd91ad0eda1cb43b4882d013208941138467035604a41f383f5028e2fda709cdc70dae1b64175842f086610a41c083591bfe31bc6358a8d0af63754299816d180d37fe36c8dfe9c1f1b641c0835917b537fe1c0835918d106160c2838118d937ae36c838106b230ca6f0c05102950ff602a86d50dae0ff26eec05902950ff61e883fc9bb70bac6ed8dc705d61b646ee818b23b1377636b86d902fe44046ea4ddb8db20e041ac8c209bb31b5436c82ed0cee3ff48008dd3811a362c1524dc78db20bac1c086d905d60d646e98dc70226301c0b98c209b8f374c17586d91b8d375e36a86d9161626641108a4c9bab1b641c0835917e5374e00f82ed05d62fea6e8c6d906f212e45de4bfb9e42373a260cbf9179a2fac5fe8bfb09220104078846b013a3f3c26049a9a24226a41524dcf8db20e041ac8bbc9b9b0fd4266857e996301546584dc98dae1b640a38dc787020d64610817f17e532ee1c881df071529fe097812b124125c6367865b07211d1e4b885d3131905be3a38a7f197632cc0b78ccc9b8b00d41fd4dc3827e39ba6ddc08d012241326c5c01d005a08e22c2c4432496161223bc09708ed3626048808f209d328e6c48ca1050a328a6c4c2870512341a67cc093012240ca678c50b07f533ae048808f219933a601b81a721b5339e22785b30b2d338e6cd82a285d319f417182e9064e113c2434cdf84f222f415281010169337679a89e900ae290a66bc70716e133562148c3899a711443304cd18dae15ea664c707159d331e2148c8894df0bac11a4a1781ee03d463049d398761ab4618497992f229bc10f89d2936f016c81683fa81b7036c50b821d136d331623b91830c21330635c830a83131b640c481710306061c6108c0517660e041be833920160ef265fc1a1110532e613c90ea982f10c42198c7c971f0ab41224b4f802e09124a4c2bb01de46b23d8c7b90f610ff623f83fc8737)) (q (ReplayFast.packedGroup 6 0x30c6b1811b1aba047c05e810d0892384c6bb4341818e35e40618d630c521232063c11b023e04745e684a9018e25c436940c7857601fc08d811d024a35ac25484b91ae2100c015802501ce03a46ae80bd021a0d041c883ad075e3d646b382e10f1e1d348178d770a82031a25cc65d072112a615d81251ad6047c08e8bcd0c66235a246c4030056009403f82bb01ce03a40928d6b0186358c08d8d5d017a043424b84491aee20a403cc0871086392c19280788893018c04381d488070aec08f811d00662f3420188391add100e015802500fe0aec07381251ad6030c6b184031af21cf46b38dff1936097c6b48339076e193a201c0c31ac60aec08f811d179a18cc2018d650d361a94351865d1ace35cc6b8825d193617046af44038236047413583908577046c08e840305760e420eac1d501921d4481744038e6e35cc2018e491935100e6af80f91c1d0aee08d8d5d105212340618d6300c6046c6ae8087017a2f340648fc50ea2201c15d8d79080612ac6b786290892112e32586868893043401980310502066c2c08f0d08c5100e08d8d5d010e02f424680c31ac6018c0648751057635e47d587bd01a6043400f8d71205e35dc25884a71ade35cc3148ff11c510aee08684b5095e35dc8178d7085671664232424d823a046c250849f093635dc6b78d711e8639ea092c11b072a04741c640c3824a00c412640bd817a0aa4018824d017a030c6bc82bd1ad6376c6af41258606046c19f838c818702f41548031200d02f61548025005600c403f8d63055a0acc6b38d65017a030c7fe82808187358c1598d65057235ac1c380330056009400f8f51017a0aec6bc803100fe2f3432d80c31aee031c27691a10a820492063ce1509e21722061cd630566359415d8d790cba35c432582b91ad60e1c6ae80bd004a357c2018d73018e030c08685d50b0640bc3a987d11012112c22485ab0792442428a90951add03060c68d74817b358c15d8d79095e35c42598d6f079212d46bb8025080635cc1598d65055a359c15c8d6b018e030405e810d0066007c0158f51070e35742c1902f0e9e1d4c3e8844b11a6192c6b689931ac207ec38c803b2102326a201c2bb1af201fc2548db4842301fc0b1420f82c6356a106ca19179a100c6bb820f042212e46ba820d006a008420c8d791aca0adc044873701a612ac6b886690c9a38a42e6849500be10cc581907b162a2bf426285a90e35286601a841a8c83073c7ec463f860228647b745ad9ac618dc890430d84ba32da167c5150b0216aa0e3c73700c6357c8d48d6d038e10846bb886d1fb1071e6af85c11ae212b4049807f038e359c0828ffb0d4a358c3148d78838f18940e38fb51ac209546b190091e82034431f41c79abe36cc0e38bfd0c4a357c2e08d7109221cdc0328067059e0c346b285ad1af218a48908d628b5b19748d242cf895a024c248873700ca01fc07382cf1ac618a46bc9049059635ac6b283b11d210b3e03f8d2d059e35946bc8089050a4972186c089050a3e1a124cd5f01f236cc66c81c79f6a358203fc641038e39bc6b9807f1ade038c2178d6d0b8618d42d68d78838f39bc6b981c7091e35c42498d7700fe35bc12489e11ae909267378d73038e124c6bb81e51d3a356a0e3ce6f1ae61cdc1868249038e326a129c7e51069071e5258e6f1ae61cdc1298d63038e033c7d3900b1ac203346b34a4b9cde35cc39b807f1ade094c6b180e30116021c05e8d711aba0f5c0ee81df1ab635ac0068515082d09266af8249010e35740ee8e348493094c6b185ad1af2292c1568248949716b46bc8e6f1ae61cdc18682531ac6071c7ff825d04911cde07d8d5e861b189439b8c9b00fe35bc07180cf061a106239bc62500fe35bc7378d7304a6358c03181c701c6292c20c90df079e35c404591090e6d292e1298d630572292a03fce6f1ae6094c6b18063038e2d3c6ad81e303ba07946b58d5d1aee357c15c808701f601fc64d84291fb13b3e21090449d3b05dc6af4e6f9cde1902525ca4b1ad539be2d68e6d8d4635e2724c0f50d5a359a525c1e30e5f38d46af46ab81f2357a129c2530c8301fc64d42539496357c0708bcd0b5a21440c58d791ad20cec129872f0c821aaa525c07f149635e42d68c9a9497292c06780211e42357c64d8e3582e6356a5a7c07f0795292e07090068b5b16b4428cd750e4706346af45ad9abe03845e681730316356c6b485ad1ac60cec12987230e5d16b60718e4902e6356c7368d6f01e6071c02f81e31ad60af40ee8d5d010e03244028fc5100e3eac7d887bd03ca35dc38288511c6a192c52585150b59292e7d2841100e62d3a2d6cd771aba071c071857d0af6172c47585ad0b0635c423283d1149539b62999095082e15ec72ec3d90a212146312862910a235ba724c4a11c8e35dc0f291049c8f127c250849b1ade35dc4f08d709c8b147420740f781ee1cea716c1e302d11d163568d728e5f093401881648d17123c1e384468c7f008412742498d4a359a0adcd79092a03f431282a901ca14543978d5b00c2075c0068d63058e18fc6b29123100e1a1c345864d0e0a35c46bb90fd0a5638b2006c1d700c20cac0068fab0e8a3ec40098248801b0034007815a8e5f104c3974e2d8b62433c3a48d749c533c8464d496784c6259a440c11d11010f2e1e58c9a9c4b05cc70dc1611ab5) (q (ReplayFast.packedGroup 6 0x35c425590ff01ce35ac16580c902b63cc2064c0bd1ade022c6b884ab0b85018e0f48d65012201e46b980bd1ade01b4124807f00c6106487f80e7082e35ac165815a80c73ec403b8c9b00be092435580c504a2358c15680bd1ade12ac6b8808b0e721d3412e84b11aee446c3c682e1075e03940f48d6500fe03246b583ad064a0e1c1218d5d0026018c0cd40c9849209446b182ad0d5601dc64d805f017a35bc2558d7104ba12c46bb911b0f1a03220f4c0791ae6031405e8d6f049209446b182ad00ee326c12e86ab00be02240ff852122463eac312877d0e4e01d46b683cf21be469c6b88d790c9a09c203ac03d085e01d2062c0771936031488280bd1ade01b403f8e471af207a46bb8493093235cc6b88fa10d2e437a0f4ce471af202f46b781578a56031e31a9110818b02f46b7802500fe058c29f8d77092612847368d72817b009403f80c7018a02f2063c02500fe031c1928e1b01860aea063c2bb018e35cc03b8c9b04921aac1288d63055a097416386a31af21c542128d6d048e1dd43d68157164e35c422581e882af009403f851502ae083a15dc02500fe02f615d904301790b1e3148e6c817b02f424b849d1ae20b1c6bb40bd818e35cc12482511ac60ab435580bd1cd90b1e0638d73094e01dc64d82c7084a375c52284d4858f031c6b9824904a2358c15680771936097435584411cd90aee0638d731cda01dc64d824904a2358c6ad80c71ae60ab412e86ab00fe110424f80bd0856145428e8d751aee177c17840c784a2358c03b8c9b04922bd406342b3849a357a128c0771936009403f82b2838f0aac0e3424f9ad60cac70d42499ace2f3482d420d885201d20e3c28505b9063e1588faa80ef01dc6bc818f1ade23440118f40831f01dc6bc900b1ace2ff47d98d730e6e357c0c78d5b0396018424881771aea46a47da8d6d1ac210841068fab0f7a0b1c1668d6304aa071a106c08910da359412a85ac80ef402c6b380771ade3ecc6b9824f1ac61cf415d40779f6635cc24a867f2016359c5fe8737031e356c18680771ac60834044808b010e35946b88d5d1e62437c28a8625001a0e1c6b5420d9f6635cc24a900b1ace063c6ad820d1aee3a741248d74841b3ecc6b98737092a063c6ad80612016359c5fe8d5f03961d0440485d51fd6119c1068d711e620b3c2a6420d9f66331c6b940779f6635cc5e6863d1c1601dc691820d07b610745438250861b357c6ec818f831e3ecc6b9418f8422357c0c781cf1aee14fc6b785c1109e35c2108c0250421063e707802500fe2f341868d6f066a35a46af802500fe058c299818f1ae90cd6804865902c23d04069853b066a008c41c430d97e612440328bfd0e6e009403f8421078a3ed40b18d610a2a102418687bd1ad23eac130886c861b357c012807f02c605847c58515064a35ac20487bf0f524232166c49108423f9a127cd5f0b8235c4248900b201246a47a082c71ace03440698d6d0042008c3e087bd0562108412788070fc2364c312893e857735bc1588d5f0e6e0aec6b18bd50c5235848d68fb10f222d4c4188bdb075e0ecc6b58d651ad20e0c190838085770aec3c887bd058f124480491a91e8203446b6802108420f14127862508150aee6af8b5310620ebc1d98d6b1ad20cdc1bf42b39abe3894126c18b1ad20cec71a4007855a009403f87271f62001c882823d864a05820eac6ab0989059e1e788d0824b073c88d40c79af21a744ea40c38396357a012c01f004a3d0464d40bd8c521cf403dd0971c861042012c0250e5d01e65e69026800f09741868007048501c6295910480c712c42558d770b0635c2012c02500c635e4165811b05a201ea031c0c7004a046c6ae8087023e047405e8bcd00f2359c16080c300e2018c79b8d6e80c7358c031849f0e721cdc3a2407181861db401280791ace0b046b180630236357415f8d6503fe031c04380bd049a1ce40928d6f0a3e402c0388c9a824b009407280330831030e08d8d5d004a01e46b382bf1aca0b046b181ff018e039405e810d00661de43a682710336192c326858108ca35c203cc11b004a01e46b182cd058e01ee08e839280f30094068801f00f2097439e8c9b00f635ba03cc6ab00f235dc25080c700c6046c6ae8087017a3eac3de8fc51f1a01fc0618d6f0c52147c4218017064a104428a816681870094072811f023a00cc5e6883880f300cc03c8495093e35cc0618d6e80f3018c35580c7004a046c6ae8087023e047405e80331f8a1e4c7c680791ad603264188d5e80f303941648d6503fe147c03c8d6e818f046c4154079979a14fc79b841e804b357c03c8d6f018e35e40198025094212546bb8d73018714fc8154025823635740e482bb00f235bc01980250c4a1062012c0c31ac6018c08d8d5d010e02f4015802500fe0aec07380e901921d4403c8d6f03aa35c4201811f023a04340198bcd0a4235940cd858108ca197c36985430c72107a03cc1d51ae2031c6bc84030056009403f82bb01ce03a40928d6b0186358c031811b1aba021c08f80bd021a00cc314849f1abe07240648fc500f2425c11e8751100e35dc15980170c96104434685a7033507560638d79093600ac012807f0576039c07480c31ac6018c08d8d5d010e047405e810d068235bc2248f4303aa35da224c0c71af2126c21f802b004a01fc15d80e701d2) (ReplayFast.packedGroup 6 0x1c664e3870913711c562d885e48dbb047471646ab8dc61b7455246a18b4a2e3234fc49d1c891a6e07d89a88d2312546c943ff8c0e0ffa013c607004d125e24b91da8d1711a4345468d89223b3a343c67d2259171614d85c48b2319d42c8406b80d634b2282c66b0a0919ee270867a8ccf02344a0465f805e2cba32dc3031109147e18490b682e305c44b242c58cd60b1206ac51f01a90c061808f6e8cb30f3c72e464f9e622354243462b80ae3dda304c5931e5d0b2e165865d2145108e0ed87050e7d031606286090856109c2118d3c818b03143158431085a3512315cef5086634e2062c0c51ded18368b68eea8be319dc175823913ad173680783ba8b8319f4837458789b63dcc2c3812724c516b610f8ca08b530fac48e91330fd903160628f028acf0fd41fd8055090d03be12a80ee86971bbc2a54161869605822a1cacb026224ca290c22f0edd147e2ba85610ada2bb226ac05919e10ece1d982891af912e62f9919c86f7152c089837a895309fc10b449980b2142c7a38148891b39ac71d81731a2d11962f6924888970bdc45c444980860fb43db809a8883088c40887991982182a03dc07b0d9a38ca21cc3e3024e3a2220fc6810be11036271862a847308d411c86771fbd102e300903285a314bc50d4047896a079c0e082d1038a011c2058f57011e3d6436b86d9022a3a146e44047838a011c7ab42d183ce070425a81a10b920b4477886f300d20bfc0358349069e0062168c2d103ce07040d08cbd096a07141c3819f011e103446b909f20aa19ac83786d90d822a3433391e709161172206c40b1de212d40f381c10342172437981c5033e0bfc047840d0df610e420f86d2887317f4025869f0d42042a20fc1e70382068425a85c9197a102c2928f66881b0b440f381c1034232f420581c5033e023c37e909f0db21b5c74286a50215102e89c9048880704a4097892a87b734f42358d3a8683361c72642dd85ba0d044cf43cb80b2479c1fd43b3812a0a24715828b1c7d0e4e83484168707008401881448683265416e83e5132d0cd609d81350bf90c3602c903685bb24444ca42cf89461172163c49922050aee1f592428567404c46b838a84e30bdc5428c0084a319dc837424f822a06a205ac0510169093611090a484931c3459842478db220cc36942438b4a2e6a11ec60300f50846108823d19ee0964734423d84c6095467a42119cc633cc12e8e6081db010c07681af0e620662107c031003e08da105c67104f20a920c0c70d03021be20ffca6712ee27448988a6883d31a3c5ee41d58d261a420cdc8330641063e7278dbc8303060436e86b50d622dfc0ea8b83031e29b44da822106d645c20c7c6dd0dc62aa40c78dbd1f79063e36d86dd0dc22d9c3718aa90dbe2e1c0ea8b830db20bdc94182190d6226d40f4820b0c8a1004580857500e607fc1f4819b031d07fe0ff860c841726d410580731601082e5c182190bf62e2c89788170f8e082c3668b01170615d40c7843d1f7a12dc6f38f0f1ed907fe40b87c7087107a636e86df170e18c436e86e315521b7c5c3824b05ee1b6446f86e116ce23744208037045a39c47de41d58dba1b7c3238b86833713845a541818dba060436f8b870d1e2e2c32386dd14da2e0c0cd836b1369066e36e89b50d6a08848b9418f87c60fa45a585770a19060637186dd155206041bb8fbc83031b7436d86e315521b7c5c386970d2a0bdc0c7818111be417431b834883031b7446f88dd03023ef20c7c2f70c6e0d120c0c0cf163505f633e82a682b7233c55b40c98daa4372062c609085e351a003c06b000d030e0c0817c81830a34810830a817b158437c407f8ce209e4333407b88ae415a03cc22d02820c8203bc67d0acd01c624981db0f9101b608a8d5280c703e40c7402581f6417a007c4510cde4222001c0031ab601dc1e54007840a2fea001c00701d201dc64d805f004a01fc1088515000604246b98d5f001e1ee40318e25031606341268d691aea358c19c85331ad635bc0e682b908523482031c007000604246b982110922124c70b8d6e802f17542d7400f8fba357c03b8c9b0182001c0018d5f021235cc1088077193614cc2978d6f1aee10a441a40038422000c6b785331aea01dc3918c9a8007359c0318d63055a01dc64d825d0422145400187250f723e64007806d058e091400b840c80db084428a80030e4a1ee40078d6700c6358c1568077193609747cc802500fe35cc2488409002e08f4121400f80061c946b380631ac60ab4108851500ee326c214842b1ae635d4163852f001e35da001c0771936359c0318d63042214540018d770a5e2142001c2ad00ee326c12e849d1c32001c07480771936017c03d82c71ae610a4001406380ee326c012807f05660582001c7c300060832007c49d0f72001c07480771936017c20880111c321f22003c00f000e030c6ad40078422003c05e8d6f00ee326c0038d5b03b201c46bb400780f235cc06280bd1ade09446b1824900ee326c299853f1aea35dc21985cd000e1f840ea400f80f235cc06280bd1ade01b412482511ac60ab403b8c9b04ba1aac012807f03d235940318d6d007a10bc03a873b0e4a022c0078f991ae2090c255832521fe093a031c1e91aca024403c8d73018a02f46b7806d049209446b182ad00ee326c355805f00fe0f3c0318fab0116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c7b1433d867a1b72077c2ad01dd09361b5824c84e31b64138458585ee161215cc0f91ba100960e78024802f073c00b400d85720032534d0d314d125de3388cde8ec312447204399839e1d820ebc1d7073116264bb85891689340e3838d029ae30a7437e42fd9c620bf40b24d6f89223f2a6b6c6d909c2455c33d813911c1173622683bc83870f8c0e1459586fa173206fc0df0b29292e0d288570b361b4444a4857834a16720d1c033003e215c52582730346039a6b5c56d16ad35a60d3925e9acf0db41b0896e8acb2ab42b28a9e9acb0c6c191813b10652a4641e8833063922d645a899106be2a42211c4a10845358e02b80368a7b0c6c18e820f0a79358607082811abd2a2e17d8a8a9abf0e8c7574d5d8d6e183a1f9c70f0e0e2a421f8c3f307e200da6adc3951f8d354e8ab90870e5d0dee8ab872f08260dea6a3c5e90e4207126a2c7071a871c344dd4d3b8e0e262a696c1131afd348e08b81449a43014c02b81c490cf1e844334d0787e217cc1f98cd89a071c3c8d5916e957316d42f249a98de62ae2225c9a90bee112a39bc5f70e6d33de26884c901cd2246387889099eb0dd41b9898c96f700d401182368b2b16545bd4b3792b2288404b8b3699e31c3406d4ce9819e484a0adc2ff073e220c87591c702b5339636b84e30da5336636b899f1111332e1d483ab01cd331e33b82a68cbf008c32f4cc18e0e1c3c4c84bfd82822ff22e3c5c703c216721a3c2ff068e0e3265bc4cb01cd32be0248a108e5f19ec39746218c42143a397c3f90e5d32a62ba8afa97bb138c5ee4c9b83ce039a600c3771c092ff609c803697f70e7c1dd4bf394360d325eec6d71f7e40325edc11306912f5e32d88e489d713ac4704bd5822a05125e6c5770e5d06d62bb85e2803706d400d81b897231c1c7eb4b878e0e1c3c55e4b7f8e0e2c322e6d13b0b9a178a3c7c78f22a12d9e8e3834c96bb41a441c4b4f88da42723fcc2ef0ff12bd636b83650aa22bd25a5c6d720a92cbe0ac8d808f6f09443db4b2780b6267a3dbc6d70f6d2076407881d24ad2c6e18a8a7e89cf144446b84e709ca08b4114803690c3218423584691b452186772846f1b490f6e1ed886108d211bc6544b03a1ae17a257ec37d07812bde8ee913c93e715844f94af5827e23fc289850f00b6464a576cb0b0ac22bda552c88106991dd636686d10ee9077e0ef81be95170e0c19043718352093c10790c6803300641b8482b803220aa1adc01906b518ae00c862a8b9b00642e6440b8032102a0cdc019033517f600c85fc91c30064470433580320cd2123c019048d09c600c8270950f00647ad41d580320752542c0191f4129fe00c8bfa94eb00646d042e980320ba2444c019111129a600c8ce894cf006485a48578032215a4eec01913b9112e00c844a889b006422646538032194a419c01910650c9e00c83268aaf00642ab47d580321f5252fc0191635296600c8f509497006486d48e38032238a522c0192001197e00c865e9433006487f48b3803222ca4ebc0191ff9275600c909e93a3006482449b980323d624d4c0191e2d039e00c80e6806f006401b499f80323c1a1b2d06b20aa009a0fecd4306ca07f21a3ca1b068d265e786902307fd1b9636c90548b170ce471344dd8dca13720e1c0b1168a070c21f858a932b14143244993809241024bcc5510bd125de33e80b1054925c604b81b892cb006471981a7217a115c33583870816199482484d112970294243440784f2101c03f4941817645dc02885108b772bc42dd8b0a8c03180436947ad860e0be40a14601803218022adc55b0f5920f600c813b107924fe0898162910322040b143db87b63292499c4251d890fb61e283ec925719bc89648d791ae0c8248ec13f11ae42c247fc13f11fe42c2489c255176d1ede82a81f08edf23fc19044c182e605ac5d740698ada04ac3db4067884a39e200cc019069e1dbc034806709824982488c097052523fe368850e91d304fc28848dd8222237246fc491081123762c0819891af1b4428848cb816205f244ec13f0a221b4418e476f8ede227212dc25b1a0d228e33b912c913b227438388a29177098c68f48b989c63c22442c3890da521b602d907890ab034c05b47b18e0e29d206dc0db12f113c627884c2859b11bc0218421078a0b343d883ee8b1f163c25688e8824b17540924851893e103a355c6e10d55213e247846b097e13c67e7809c86e33c1c288435b89e213bc01b435786ae2abc4c3837115150d5e1ad89bd06ae2b6a1adc35f06b626321eec3dd15090d066c383411b0a11bc72c45178a2e1eea421c07f095e2d72420c4d30d5d074642081c903a2388a420ce5b1c3d1d8e3b18ce50396332a418c4af17ad20ae0488df89053021c79c4125891e03ec0928fe4900f10a468145958b2a2e423e8c05d21651cde39b8f288f87147c4be87c1843e08844ed47bf9efa07122adc5150ae6156c58247b9892e400c69347b787d6244c92447ad8ae62be42b88b6a8f53121c45d84848f1f421c73b4775872619120cbc01d032d1c9607887248edf1c2c38788fe8ea3097416e474f824e455a3a2c94b0ad224f239fca7f129604a4530473d8056050a39dc26b05b11cde46588548e63016c30f8f9a8e4b11ac392472f89c21432392c48f10951c8e657812b0252297a38dc57714b10ad615c82b51d55) (ReplayFast.packedGroup 6 0x142428586a911c6329c31d88ba81771b640fc8295018633ac0eb8649230203641bb90c7028217f417c916b0db2415483586fd204e1aa465382250afa141c5b6863b0c72085c10880ba805324ec57c89f70052056410f8d7a842f431c17c918119d6085c1c88bfd0bca3cac1f042118afa08446cd86ec842300d41f08a090b26179205dc0c3052a0ddc8b586d920d6415465390c7028202ec8c08165048e00d42318aeb04220d040b983da848f0be45048d61049d089617c850d11763a2c1c88d5f1171075e12385f681b3030c06c81d7114620cc8f1916b22ee15d450780730abe2c844a68b6f012e16b20ebc0d90186075c28590c683af036406182031146075a101d16b23c6277a0ebc0d90186460467583f101860a546758cdb22d603648bb8377230205941d786d90612192431290550c4244b4813850f006e1aa434e8317079e0f4c66f863b117624cc0fd8ad10eda3ec43b487911502367c1128a2d05020aa416482e10406075c76840d98db203640fcc5511492156a06cc8a30db203640618295218e07e48209055204e0bec12386490a0e17fc3128377230205948968b6d0c661aa436d863b0c7216143b183cd0b0a008405d834f0df220fc40882cd069e1b1a0fcc0d9048e228c0fc42478ce617e431141f981b20084061916b0176438414a803505f607e41bb918102ca0ebc36c86490c4a17fc82a912d204e118c35480c50c7a105c10b8ca511760ef425883870ae2091c6cf82ad1e76091206ccceb0186336c06c85510a19036636c906b052a030c67585f70c92336c8c083770db2235c0a083170bfa4104355906f0c92059435486a701b21b4c3b1863b0b0a0f364a489dd079a097421488a89293272c51e46aba0aa41bc05d834f0c921aac37c883f102217f431286a90d3a1a9c06c86d30c7616145b582cd859a27744a482590c212776571825513b92dae1a786ab0d8f1be441f88110d8d17de33986230d9e17dc6564ad1a35a09141568ee0859b161416683cd129209742148ed6859b16145688b6b04aa22a469482cd1a551b1e38389bf138a1b1c4d14cdb8da21394656cbfd064125262c28425085e36c41e688a91d4a2524782465794360d0a309c6130cad325634e8c949583343c68b480da2d625123b1c80d15821d8a51ecd3b131121ce354906e8ec721cc66d457199de33846a78cad1a7e355c68987631a02160c08880ec8ab715c42ad49dd9a5622a42108d28906715d451e4573906627722b8c5730ae12bae91a8aea9a2734fc656846f1aa106460c88ebd02f638ea0c8c19102f238f2688cfb51a21030e37280c28caf3bb432b8d369a1f3adc2148eba8187030c6878d1180fa431a687c8a301862a2c6de82950af6035417c90c7141204540a2805108fa34341de88bb070e28b47c24d0d85ce0edc140838a88fb3f2423e83bc917722ec8e08d1104ba3a4a45dceb111763a1a66fcd111d5210a475349379f2609642178ea08c2f01641fd4295878205be354912c81873ed4061411f8db2409a061c16f01aa15ec061811f077a162c0f94247926e3b7a08fcceb0186379c175857b01aa047c00f816503e5047e06a857b03e6059408f8033041e191c30b86f5048d05be061829502dd030e18c82950af6030a655cb91161132966528d1e994f266c3838998994b3b1c2178ecc9267347c76584291d9916164998584994300cc011814485fb18e41c9429585fa0bdc40f4267852a365206cc63920d203641c9425f84ce099412f8e7e96d734346898ca11a0a343c685862905992b8e6868d0f0842342a2c2cae31a39045e08b858496a745f48974ae39a32108468d4933926610bc2148ec2926724cc7644ad1994a32ac2108ca6958f34a42108d2a958310bc2128e548647016402d8322950335446978b531ab1283e2af8a0e947b157c4d74a39894e178a51bc07d1f6a46a446b461b8c3644b24b8cb6f1702169c5d2460d8c1a25c472b8d348ae315c42af8b6a8c27184c69a84271a65184e215861293bb2ff418e49cb82b226ba4c6c07305b925c68dc84211a61207e18d831d00ae3c92281c811103e46348fe8502925f138c37683d10b39222687c85fd1111227635b850083873dcc43881270385222e33b80911ba521b66dd89d7146e039a0cdc22903351f361c88cbb049d1d562ae8ea28ddb138c44588ea8b1315b45e744f789ee46321abca810e1e0d5c5714461844248a21abc35707e5100e18586b50df10d5e8f1837f080611841ab86ed0b121b8c37c883f0eaa0be479a89e90a463d1409381950e1e24bc4f3897115811bb638786ec8f331f344ee80768ddb1b8c23083570df220fc3f4840306fe16243768ac724fa0be44f48f45024e06847b98ad08ddb1bb409f886d11391626451840288c3100c371837f06c21be441f8811225e086479a44038e1e1b8c23086f9107e1e64408858919be26342018a3d231e28e24c6c6e30df220fc408879904a22632201c40322b1162623088910dc61be441f88110f32263433b881f0bde44bc8c6821907c6162483782dd04422e1c8c78a3c931b272c4c689e70dd629024e5d12f0ba7174c3a3821f139535ce0948312958b1c1c562437b8dde13842bb837a99bf290436e892e8e6f09dc8da41a38056068a2f9c5f30e6d1fe633a87f8802f124c00b476181f61d821ccc0fb07312d163d88bec8dbb)) (q (ReplayFast.packedGroup 6 0x20fc2c388190f420c2c35a88338c761be2359ca0d07d61acc308481d8ada1b1a2c3c6110b0e0fac4d6480d8e7e0c4a2c3c58722d1202e4be8a6113b6295c1f591690d67205c3f7856d07d61acc26e41d7a3c62d148f1862d0e0e202c40680d90de21b5c82a81d6901b36f453c862196ae35ac310480ba3c62d148f1862d1b7a1c1c4058b3712b2288453c89bf043a1aac094831300061e743c38293052201f41698ca300e62c32355d17719da272405c90c90d55202e4ac8a7916ae35ac36341d78dae0bfc8758883033e06740eb8a528c5b006431691e30e0e25b44df898b12fa1b8c220883f0df215d44cd462d803218b41be887307811a861f389f88c5b00648f187070c5a1f041be83c11866416a316ca79156228845ab86a10ad22c322c3c3eb07ce2bca108c6c714f10816102821083ff1fec3f488110e0e18b42c381ff1706110450a47f585fe2fcc1c640f181e2213a3baca390bd115763838b770aba2c523b7c56119511db63838fb68ed31c1c565472fa3d62f3c363916e8e3315d45c8471585fe0e7c87588cf0b411aae2f285e90aee2362310c12f0d5512f627090c30c4212f2377d1570cf613842bb84bda10e26a40a14343897a35fc1a146ed873e3fa2363c1310d57462c8de86f88d431b8c42486ea8cd30d7c517437586ea359a239ca7306aa2ab21b6c36d08e513c607884f08cc744848f946578fa61aba31dc5750ada2bca1b9c37306ea2642034c0690ada1ac426e436186ea0d844c5462d96b62d5c31689ac8c671c2c4e3462da2622832240cb6f17022e842408b34816f0f4c05b46239082039a138c35b04e1186e3188d22809b013459a432185ee0c82302c37312fd17f686f91a70cc917e648589a1012e25aa105c20b218d17de59a8b8108862e822f9c81d225d02de799907280a702dc4ce80528b9319dc436405380a624722ddc443247916e63868b2a8ae701e418d82290ae516de3878a8882ab22a40aa8ac68b5b0c9c24344eb859a16ea1c1c38309d51696307910b0bda2e9a2d1c9df07a61812105c97700a2082a106c03b0419168632b838c8b2307543314571805e0fec55f445b8ae233e2205c03708b6102a2b8c6cd157514b6337906e89cf2f345e74295852a139c0fa895289d7282423e824e89cf0a5449844b5915a019e405842f00cd11f607082811975118e5898ae908862bfa1f8cedd21ca0f960f1838c87c3428c1edc38b19760eb21ead0df1fea19821e6c4b50b910dee73a8e7d085e34021a0cca10c2d0c5e56f870b17510bee38387f4859b0b3417d8b54862b1c2c5d242fb87ca0fa459a42cd87ce0fa458e429583de07b456b42499fa62e0a123c4b3095619a2121cbf50e0e0922118c709172508ae2d282430d4216845bc40199a220062112cd65045208b45484211969a0f94594420587ce0fa458c41d78aee2f341e9872e82df269c2d189a48267351438c40a18c3e1922014c4251d4900660b780190781006e3868a968033148c0b791e3026600a41fa8019003615dc3db4029826600a400c81d70afe0ef436c811f0bca149429685b720aa41ac0998ceb00321b6417c844d224a042c0cf80a111c219220ebc4e111d100a608f8649042204cc2f48028832f16e42db89b8826705bc2918133032e18748964197826600640eb83bd062a33ac36c8649044a08a41168677040a1abc3168196844b00640eb86d902660ef46759237204e042c22682178b6e1792102c4d3099611320ebd1e302660c641de82050afe1d24451820f03ad081600c86490dde04cc18a8ceb0db208145cf89df14fd081600c84e102660c642884197947e13ac01b40998ec602640b6819704090266456816b01310136026834082ab10bc2148ed281330554661404d87b605b402680991c1108166f184251bc9065e0bf81731b7e10946e04133a3c6081454581970266085c19086cb0d9e1b648138377003211f48968c950a56179210bc1970c9200641028a8b062e0ef41d083a30aae08444518715048d0846335868f0d5d04b609682108267065c099912c842315ac5054205832e00642bb832f032e00641bb837b0c91080e01983fa832f148c0cb90c683af3e2c0f9419783ae065c2bf41d7877a0ddc0cb8a8b08fa1d245838fdd0032075c2f981f98ce6188a0ebc8bb05ba394469f81731ce9065e0a091810032138418b8ceb0db2238406cd1e30c91006e1fa819713be04fc47f8b270a1d006606c801b003215ec09f81c523c601548b583f9079e478c36c81d720d625120ebd1e3027e071402a83f907aa379c4ef847d21621b2c64a906e81b3006c06c8f31003215ec2be8dc3027e247432c859109ce07146908855082d036600d80190af6478c6e1813f123a144427386c90d9a348489690151929030e5bf8b0a8053228c0f8401b8db2415400c88a3204e17a40f84019818628dc14a8ceb0186006c18c8019005102ee8b583f8803308ac30f8231003100a645180c300362034061829500360c641bb86d90a22144c89690270052081423e40298d3a15f436686c90c9232543ba84b10bc9006e06c80bb03ae478c0618551052a156c3b78317024e1b6482a837723020594576916b0dfa41ac1019177194e28240ca801b00522a4a00dc3e313e645a440b875b0e0e006c49e41d78176186c05d80d90186460467586d90c920be486386fd0282) (ReplayFast.packedGroup 6 0xee600c81ff86ea07fc8b5840685d3135c31541ff8036101c0ff80b103820bac7f4838722f107fe0ff801b05d207c2193cc21180e05cc5de42ef88ae13fa174c40700360b963378f4d19f20ba41d182ef01a60b92177c3a319f219bc22681d519a50ba682a86c507720e34177819d0cde3d3467c81d519a62a1a171c56119110b260a88ce305c60c9a119c0b10382078433e913b05d2164c8bc83bd059216b20ffc01b080e181c266832f065a154427b845d046607fc41f42338e0e1be4371823313c513de0588fe9008e3c3a22ec01b080e0cbc2a890ed0df220fc30381ff804e0cbc2a886751e9a0cb42669023058a1b1444a859f22760df422e83bb14be0bbc328893503fd135e01a91d488e73f7446281be880f24643038361846a075a00dc70706c2006c36c840709ae0d5a00dc40700360d5c296840708e6101c5c34473979e15a439744078032006c8b5840708e6140c46387070aca13dc44d45038ba2101e281840708e61c1c54f8a331359140e20384730e0e140c35a89268a071c1c27b8668880f1c1c530801b0e0e11cc87684070aba211443a44078ada133433a86210df229b441f84070cfe140a27bc2f50dc617bc70886c70f3a1e5c40a84f70e391ad6519890c88e7006c8b584730e261ad43838b5f103a257a1d3c67d206a0e9c37e4565924e15943638a9e8e2711cc14b86b58036190689a9055074f1b1436083a68be3181c324447388e645ac00d4233844608ca26bd023003511ce2f885d10e0e135c23945f18be21c1c3208917103a2832320c707088220fc32086690dc620ca334c81d153d1906220883f124e1b8c3a286f88be3006c2668707052e43b42f88a6d12f2188653086f9107e1fa439f8f728be341043619155099a2ae46738965150d16e634786488abb19f417584cd0ab911d63d78fe4880f133455c91550cea1fe435787a9089e26e21f9c45700fe101c3668964874f09e4853884321ee113200dc60700350db63ad81b88037006c23a801b06ae19ac83783f30dc61c1c45a870f179e13742b48abc859f0be413c90c1074e32ec01981a884eb27a466e82f90f99006e00c82750c420db4034821900360bd41aa91bf0b720b3c386917316590b3e16c82790469006e13a836d003509d61b6847506da19a413a862106da01a410c864105ea1c1c8b98b3e84eb01a433586b505b2141434782350b8a0bac78782750be221045428023059e3fa437e85b5070e1c4a35ac36d0cd218841b680690432190417a91bf0e0e2cea320c707153518861b6870714ad0db6383836d0e0e190403486210d67094411a423b93be08ea310c069043208d43108a9f135a0bd451991bf16be07a45ad46418e0e01a411a825121da298426e8a4f0ad22982254c305095101a632091e300d22242075c5a701d50dce383837280d31c1c034864106e513ce1f5850080d301a432084758e1e2b12034c64109e61b64034870f0e0e45bc3598cc108ea3eb48c688170eb6431c83581271392340c4f689290372087c22181951b1e24bc7de4543843e0a4223ac6411982478c35987070e1e228c68189ed22d2205c3ec8475087e2652034c64122de01a45e744f38c821c1c27986d71c3a1c3c8b7906b13da1acc094851a89e71c1c3208e1d0e1e2f3c2a183eb1322088427946b387ce2e1a334c66906d60d544c144738e1a383446384730d8d190632081d71b7a1eaa350c5771aa519a633489728ca31bf455c85e50d8a16cc459464183ae0d3c79a837483fb04bc0fe44a98c0612a20cdc021033511861a884608b0f09742c3462d8a462bd22e7c4ad0f1d108e15e842281f703ec32045878922201a076c1c901d9081638682048ac3109463f43a58e0e1cfa172c37d14bd0aee097917a83af0aec2b0870705ca075c6a191e30f621c342e78a330dda2ab215dc2bb05ca0c241d242bb83ae09442c385610e0e0b9431689a3121a26b44e2813123f20aec43388188c5b18b44a18b1f167e04c42f7824c8c5b0884184862116be17bc39f824c8c430c241f5861110321e8440645878e0e0b940eb91e304a218822b0c1d705d622f222ec3bd13ca0f021d3c07f10861172172c01901660b941d2d1e303ae19dc17591cd1fd20df41d283a70b92192434a84cb0d5d1576787851f8cfe2df2172c70714ae478c0eb8a79124201a41288a6084d31b5c85d41d78c5a36f40eb87070b0e1acc28f8269140e110441f870d16620b9440c87a106160c4c35a81270df2455c2b08b2285cb44bc5a58b3e84d31c1c0eb862d1b7a161c13487b70d66075c316870704d20b943868d4312aa025c2ae88190f1627bc6aa455d8ca22e42134c70703ae1acc28f862d1b7a161c2ae8269088220fc35088190f420c2c18986b5024e1be42a88d470a251a86308860b07c61ac45e6876f0df109a628f896d0d4220643bb839f077a0b4c134807313f115763168dbd03ae1c1c2c386b30a3e202c220883f0aba20643d0830b06261ad409386f922ae1dba2aed12f0c22182c1f186b1179a1be45a5855c9017147c48b86a110321e846b946a18d421842359c62d1b7a02cc383862d1b7a295c4ed897d03ae161c3598815108a293c1f385750df248ac37084b714ca1f062bb85e88d6725f43e086d7225e415414b45879016147c2c38b1f0d6620643d0812f06251ace91386108b0f202c28f86b30882))) (q (q (ReplayFast.packedGroup 6 0x2e721d3c19501b90c2e00c8a7a83c3270410e830b0dd601fc0f042ef8a5a0e9c093892b14f619e45ce85db0a5a2d6410882ef15662e1417a83110f3e1fbc54a83e9161d168653d83bb069e0ef416981c521d2025451185610a5a19e45ac8b9d0bb60a4c3c2879b0acb2f4418945618cf20ffc5ce453d910e01dc39145398032206a272c019170d133e30f83f4895b04c4195436b86d628c2251c35106be298a1aac9af06aa25d222cc5931bf511461e3846d058e49fc04d440f894e326a1d2c50b1519011e4838046873b2744046804685b71a0c22342d5842207c213ed045081e3ba43148eb48423220c875827d05fe28ec65c839f00fe19ac00c91e3046a139432e82db05aa11441de89b903ba11640eb916b065a0e74460870704210e760a3823509460e741d28dee8947399c71c816b1be9116616a90eb04fa220c1cf866b09ca197417f845105b632e400c91e3046a09bc22c839d20de051c3918df488b330d437e439d8c960c941ce923288a328ec44a88771372188a1cec2bd09420e74382868885ab0b6c87584e50cba32e400c91e3046a19ac441839f00fe034c07184ad08a2116412781d7238e06a400f84cf1e420b5216dd0eb09ca197465c801923c608d433582ff1476220c1cf807f033a2a1c25684510946075c2f2826f0dfa306c61d8c3518820b6c61f44e58cd63d343358661073e3d5216ac23520de41040a381d70e4609bc6db8ddf02e632d2137c2d5098e09bc2eb89d884231f0c27e821116ad133e36a82350dae1c8c5f5885b0f86131e4de826f143d0da603f836906a626021f8c1e714310f76922831087b7137c2d390648727006417d436f86de2bea1bfc2ff0cc61fd21b7c70715f10d1e3b78bcd0c750b6e38285d5173504863698f33024229d2100cb0f162e1a0458941ed855a095410040f981f20a2c80c81ed05b50cd61be801906fd0a7e03f8605053d0ba68308a8c81df07ec0778255171d0b960e281c1022a3a1213ac3db0e8e290410e89e682cb14cc0b2418b8316133a12bcb4b03061bc409b413d8602092c39b41378c0e18b4128916b1696060c03f8607046a075c1c081370dae1c3c1ed90270f7e2e1c74b8d090866009a09bc2570a121b5c5a5818300fe04fc303916b026e0e0413a813d0a16409c1fc83cf0c262e1a13ac13d1e8104de09b813f0dae09d212bc13f22d62d2c0c1807f0c0e0b9412b86b303ad095e28684e509c21b4409e813f0dae0e0412b824b1476194a172c6d71696060c09e81370a0e0b266c483f084eb01fc0eb8d8b05d1060e1dc835681bf060c06f8b708467478c1194271883218e441c8537072508ce69088ec83c309c4119916b112e19f405881c1065a07841d382c8846709c4119832c84e319e455789970db20b941ff42498d8a0e420f9c22320a5061e2478469106d060e06f824882e307cc0c3827102e2060c6664271830e372c6594203803e080a130c6d91635097e00f8303206d096e84381430faa2f6a12bc6c90ac908b675b849d1d7d01fe13091e300fd089600c871082f326fc38389bc80ff01fc67a89bd06de2b6a08bc117134104ee1d28722826b33dc243411786d2295203fc25f0c0e01fc016801d069e0dcc8308237120644d4450407f8b42097c17b86d90c0e0d3c2f8807f022e04d49418224826b3de419a813b026a418417b86d916f640548d186f10c5614d429c85e2822f097c1a7811704a241841168f7905ee2f5436c8d710721045e03f85f10b42097c17b8607069e14f417b8d6c80ff17c437885a104be0dcc303834f00fe045c70290611ef204d409d8179043208a40938271098e095c12d862104ea13341a3427587ba194212dc9af138626ac4d9855904b61e9a08bc5f1022e15841a7825f05ee1bc47bc9061045a09d422a456184be045c1a782f70be23de436c865f0ae5045e12f82f70c0e0d3c08b853c87bb158432742758db2186a08bc5f104be0bdc303834f1ef2418422a8141202901fe2f886f104be0bdc36c8607069e17ec5eb824b022e3de40bc883d07ba01fa08bc5f1069e097c36c82f70de217ec3038275022e3de213ac5fb069e339413a465186de2b22319c633131d193e1b78ac28c430dbc57045a184c21c4222ac6f108a90cae90b861084cb2d64098895a84c30d3c5fd425f869e2fec1ac425b87d2266212bc2ff065643ac1cf86f1224216820bcc2f720c23de409d8135202a23920bac17519e605e4710416f82de26b20c5c25704b505d60ba818b199d096e12f825b1a09095e130825704ca34522e9d0870cb116b609489148adb1d6437987148ad302cc09788c68acb1b343688bd68ac349dc279455589b21554729455d97a62b32281cf310c9e122227bcb4107d62d82245ce9b1d3e10a4571423184622ea21b9c37300321eaa22ec109196d054626986750152054222ad1a3022623921f8c2ff11110f6e30385d2875b041c2454347826a1e62195c39f068d0b1600e8570815b0e7c6a4407780360b1403b80b10d5a232c34385c1151d01de1dc82c500360d5c303899300ee115404980b10cde232c19580ad04710cae1bf8224858b0b141dc84cd0e210b161dc83570cde181c203912d06f208d437e86c50d8237ac16283f107b6301c7458c47075a319c195821b12de088c4b143ad875a22542f24407877247b2056c0ad1dfd0bbe3378f1505dd) (ReplayFast.packedGroup 6 0x1d40ef8eaa80eb015408080ff013a3aec03a820d053623d2106cd17031608347404011802201d639487e500e9004604e8ebb092602fc0748011098901d605f809d1d76124c17740119cd603fc032809d1d76124c05f80e90fc21f743de8075004a20a4008848d1cbe102428a8a1a80eb040475680ff1a2e027475d80d305620aac7608eab0cba01d422f83c3105e1894159407582023ab41558eab05623b0407f8d17013a01d475d40f1813a3aec75f849307ba03c475c83d704ca366407f81011a2e3ab415882ab06163b0475587e110621c9c03ac0ab08fe0b2c75a818b00e9099675f809d1d76124c13287350fca0c2a132cebf07ba03c475c83d70196099468b81051d5a39ac15882ab1d823aac418865d08ce3cfc42383291d0237dc2de82071ac50996735826502fe37da205c1af1cbd0996735806f019e102a078c09d1d76124c06782650fbe1f2c39680f11d5a04040828d991cd6345c23583291bee102e0c6848d1d7a14cc49f40f1813a3aec15782b105563acc7608eab01e2234c2c183f7870e397a132c0bf013a3aec07484bf08d611a46cc8eb502023ab4158826487bb027475d8ebf0926002c6cc80ff0616345c02f8e6b013a3aec24980e90fba20a40c6848d1cbe3c0475e430b817e027475d82ef81d21312005c09d1d763afc24980bf01d2034c042800b1c7601840ec87c90e821f7440484bf08ce11bc2358eb51d7215342c085ab0a2a4252005c00b1cd509960b38ec081e3059c75a400b810a027475d8ebf092602fc06882650a2a0bbc3d7802500be00040058d17020a3ab47988eb908d603c4223828305160a1c3258e8121463aaa177c0bf013a3aec07487dd097e11ac7988eb884cb3afc0e78085013a3aec24980bf01d20bbc3e4926f0fba160425f846708d60992177c0bf013a22ac45785330bcd02fe04e8ebb01a6311c05f8ebd086610b42138d171d6a3adc08280ff079e059c7568d991cd6105c76085d90a2a0ac41ee8ebf0616073c41c82ef0a76018471d43dd813a3aec05f8ebd084e3adc2168eb51cd641dc1bfc1771c750d6e6fb81071d710c2e04e8ebb017e3af42168eb50866345c02784271d6e0f3c0658a5885df027475d8493010a03a47f5926f08ce11ac2c082658a9a3ae205fc2ef013a3aec06980bf02ce031c31a8eb50a6614ac13290df1c763afc08280ff1d72218442c80611d5a366473581090e561ebc012868b0556192c8098eaa817f0bbc0698ec106163afc1ad8eb5212a14cc71d806103b2123404e8ebb092a03a408280ff1d5a366473582b1010a1dcc05f435b86163afc04e8ebb092a03a42178d17020a03fc7568d991cd611bc08485d50fd50c2e04e8ebb092a0bbc07480d3019e37cc4f0852b1d6a3ae420b842f011611a40198d17020a03fc8d88e6b1d5a366471d8109056201840e5877285df027475d8ac11d6e10848d48eb485a30f44418845f07f23aac325861f21ea3a0205fc04f0212119c2358eb907a202fc1fb850b1bed04264238fb51d0102fe18580bf0c3e3a02083c1ab035e397c08a886e81f324fc71d409d813a1a8c760409d820e345c73580f91d7a027475f8103891a05fc2978d2d1bed027607c8ebd013a0424756867f020e345c02f81031b3239ac06784a1039e423c3de827d22ea041c06980cf091a14cc81c427d9a2e39ac246817f1bee24fc28a853304fa3ada07cc1071cd6063468b409d820e345c735829305de3adc24f81091d5a0ac40838d1700be040c6cc80851cd603a416887390e5a027407c4317927e37da04ec05b0072187c1858b7b0506027459984671bee142c26740f9810a345c02f87c90f1a1ce43968ead031603e474042d19cd6073c0e481cb1d7e397c1688e3a86170fe426a8467065237da177c10711aa0bbc299848c85df041c68b8e6b0527063475e42659a2e3aec560842f0b863ad2118ce6b1a2e12340bf87711bed07fe03f81ff0d7908562ce91b506b502b62a8836481530c5c05482eb042a02b457e4215914602a20f0c1a7081502a611880a9015a2acc00c8a7b05ea478c5ce85db03c22e9c10a826507b908568b582148513455c21c8bcc842b478c5ce81e1174e17bc00c85db144602a44ad8b39012e08545c28443180648f210aca230152256c59c809723c62e740f08ba70bde00642ed80ad156629ec17a871b09c62dcc4a08a250f0a1bd47e882930fa22f741698ed502b20a220f0c01923c62e742ed80ad156629ec0f08b392046270411a835106fa30ca0f0c01923c62e742ed80ad156629ec17a80a91696119c5ac826512120c4490b879f0c1e1fbc44e41df855603ea054c30b0462288c47b8309042a19e45ce81e10f3a1e1c2b082ef0cde07147a68095015235542d0826b03be16420f0c0ad15660bd40f04215a3c608545b98309173a02b455982f514460d4c91d87970f46356c8a342158612478c5ce85db144608c41bf82150f3a20542d28b391446478c5ce83090bb608c41bf852d16b2085427d9054842b02b410a8ab289f71e743cf88150fde183c35b84f3031213ea296c231015a0c242bb859486ff0f8c5e68908842b1bac4e040ad873e02b435f87570df903261bb8dbd04ce0efa056d0eb04d6084417f839f00fe270489080ad06ee0dfc53d80c91fd20ef451182d31a1a0a3c10a878516c61e6c2b28b58819308741108a230192)) (q (ReplayFast.packedGroup 6 0x21c75582b503a6371c7e2801500261ef43be826d08120a0c560872122e9001617f82308003032c06780050d9639ac0008d9901fe345c00881ab02fe08c46fb82f700a2096a000c0091d7e39ac04e8ebb0baa124c05f80e9010a005c25f87df0fba1f8c396876500160e6404d8001008200e40128e811a2e3c8c75682d7013d002e01e8df71cd6002c06781ab035e011200bc09d1d7611bc00b8eb4807b027475d80091d7e39ac2ea8493017e03a401f81b3008e3ad400b92810135005e005809d1d76034c233846b0ef63ae2005c009000a1b442cc8005019e0bfc0058d9901fe08c2005c005070a3acc1c482b51d56002475f81db013a3aec24980e9002e3ab40828e6b1a2e175402f800b1b8e00f475b4017800a00440d583891d5602241c28eb3056a002475f81db05a60a1c0218d17002e39aa021c09d1d76002475f8493000a1b3c36586d1017e03a4623806f00be00e407b87251096062c75c846f02423ad2008ce6b000a033c0218eb3002238ec0b58df700fa1232023c46f250227c2021c0091d7e027475d85d5000a033c021839907623ab40828d17091a063408e81631d7a14cc03a8eb68087002475f809d1d7602fc12987668023047488c400980860044735800501fe36640048017836637dc02587ac8013005c75a809d1d7603fc6cc8005001239ac07689f10e561d2c023833d070a236471d88dd1cbd011e0828ead002200140048e6b0d9e1b2c0678c471d660efc1d8892d11020d0c71d815912450046008804301fe0702008c0430356005c75a8e6b017e027475d80e9020a03fc7568d9908de27c400887330e6a1e4c3f286911d82011c75983b105bd005e027801681db07340e58eb3067a38ea027ce6b0012001436786cb019e311c0bb88811c75010e00480050d9e1b2c0678c4711021232008c0050d9e1b2c3688c47050e013a004c0111cd6002475b852b0a7e0dfc75e400980123ad407f8d990086027475d846f0a2a1a343dd87cb0e5a03b2008c0091d6a027475d8d1701f23adc246852f1d7a1ecc0088d9881f314ac29f8190809f221475540179d7a46a407d40099cd600248d48d16802303fc68b8e6b0013040c14940059cd6002468b8005052500260028ebd002202fc04e8ebb01d2033c07f8d991cd6176400b8eb508de00240d581b3035e37dc72f8107049e3ae42c0848f08ea234a004c0ff1b32027475d80171d6a11bc0048eb7000a3af473581051d5a004405f89f10e6a1f943488ec102ee031c29f8e3a802f002475b801101a6311c1e78270801303fc6cc8e6b000a3af4008809d1d76032c62380171d6a013c004846708d63ae41e8858f1c6e0a6422c85811cbe06bc0e480f90332043408886011c7615046bf40f98ea61f9434d4009813a3aec2488e6b01fe36640028ebd002202fc06787610fc21f7c3de87cb0e5a0ca46fb80ed0012102428a851901f103b607f8d991cd60ca46fb80e9019e026c0c381ab035e1604022c24f1cbd005e73580ff1b3202fc04e8ebb01d211bc02187610fc21f7c3de87b50e5a352c1f68045013638ec27a8df703562412002c011002e3adc0928d9903be074475a809d1d7611bc0828ead017e001476086910fbe1cb4084400580ca027475d849108de03b475980bf01d2001465e88d90b96145425f8f1f0d1903b673581051d5a021415c872b0211001604e8ebb08de0f142488065017e16040768e5f0b263ae43dc8515000903b6021809d1d7611bc73581051d5a02fc07481af107603b422482af021a043c27a8eb31bee011c025814483a346a40ef40059cd6027475d8491017e03a40678ce911b2172c2c084bf0fbe1d343e5872d030e125c19480051d7237dc2c981071a5a397c0e8819883bf03ec008418781d2033c194809b092e0d6a092c01101fe03ea081c52f02e638ea07dce6b0206345a00bc01101a6311c29582fd21dd004600b801081e314c42938b5c802f027475d8ebf0baa39aa008cebf01e23adc0088d991cd6005c0428065013a3aec24980bf01d2034c0e780fb004a3eac39c87dd007a1de425f8d1708ce11ac23781051d723ad4756804f05a103ee00b809d1d76124c03a8d17020a3ab415782ab1d663aac18587df0f961cb407d8eb9079211ac16383f681f7027475d80e901a2197407d88471d02428c14183870816027a07dc46708de20c41e88eb480eb027475d8493017e03a401e87e1098900f603780bf013a3aec06780cb188e1ef40c6848d02fe08c475e8df7022624fc28a86f30a521a3446f8eb50786142c31582e8802f019404e8ebb092602fc0748ec1007a3ab40828e6b1a2e005c75c83c908d612fc09287e10fbe03ec3e582da802f3b0401e8ead020a345c7358065017e027475d80cf00ea20d43f087dd01f6200c3428017091a05fc28a831681f702fc06787bd10a21a7c28a8e3b02fe0c5a03acd171cd6073c042809d1d76124c05f80e9019e00947d587dd0f7a063425f817f1d7a119c6fb827d00b2142c86a403d810a019404e8ebb017e0ac407d8e6a802303c475b80651d7e02fc04e8ebb02023ab473580111d72022c01e8ec1056203ea01eceb9079239ac0808ead01fe345c032809d1d763afc05f867f007a01d475a403d892600f40c384691ff21f843ef812504c61ed43e582ab07de17cc34540759d72022c73581011d5a019404e8ebb017e) (ReplayFast.packedGroup 6 0x88c8df870d0e220bd416a80fe834b47b400c8707080e01fc2e88223088220fc27e819883371c4400c870d0e0e26ec0d5819b173217bc141860710be08d41268069026245ac463419b81261c420ccc07f0df2100c358915c83231b5c2bf874918dd007600e873c831719d47e14161879e46ca080c16106f610b4080416182c233ea0c3c1270a1d052e37986d70b463fb2014c48b15c610bc01441438296050a0bec4130c91059607a82ad1e7a07b20b0c37b086604020adcad90e0e0a520a5c03323c6185c26a86d702ba1bcc6f48139097a13b41818f36829316b44ec4135a4921adc279412587ea0fec02a817c82433e2c1de411d8c3e22fa055c11d0d7602aa08ec3eb244a13ca088c5d3082d043e17f8d0d01710436383876e821333741334107845e0c6a081cfb500fa0c7a080c37b19fe10c473940ff95560ee42db40fba25e0a5a07cc07f06d62a8a07bc5ed08c208848ae40ed84422b92074c56b118d02e6108856c80a7014c05c40d184221d62067c1ff06b100b6016819a801f1a6400740cb847e24da05fc21102b502ee6758b9f04c102d67be900923520eb2055c2210c22456c18740a587ce088425d8460813f1c8c00d8886813b1e7c0ca836c813701fc1dc829e812b30041dc409384220ee2048c6ad0bc901ee8a3836e80eb3eb490284431f7901be1e68ff70d5d01b61d183bc808f00c46b44045808a19d4896804723c608d2035c6d50971011e8f1804680bb086c4b789630446261a028c7c3137e288410e8a78808f011c03a80510cea44b402e84530c12246a028c04700de014403584d101c20694036840f0b3501be33a806e80d7014467b804700ea19d489680450dfa414403d83a106b20de41ab826f1865014633a8487090a0154023804500ea01443d481010d5e01ac31b8215034e18940b380e90ed644b437e8091118209bc049916b0295024e0498c6118ae2f14626828504ba3e0a049c09317e2307c0bf8bba8127024c6218c4b176e0a142148966812709540fd82ad048a3ec43c882e1038e30745dc8c5318aa07ac38f409198762ed46188c390b0e30b203dc6fd0d8a0e2a03ac67508ae116c03d823d0cca07840d2869303aa33dc4a5406f803a45242b8406d834a490442b406b8cea121c3f987a880a3068448d404f87020d12023d16b0cea44b40238457008a013c37e86c5141209ec7e08895012233dc2278051029a2b9a028c6c5112a0244388894714bd013e2c986fd0db20172023c6750dfa011433a86c30db21b5c42b859d09fe165c0d38047090e122426684c909a23774035882b05e21b0436c8649228a14ac005804b97d6062461e40478d8616741c381a70b2e13fc42b86d70db2378402384cd099213440358a4510560bc41de86c10d7e1b1436b86d906b219248a2853f069a14f46ea40478d8613fc02286750f52121406880a5132a1b5c6e28280808b19d402380451496478c34386fd1116012402582a7054202ac139882b19ee1aba025c0450cea1bf48f186871116292c023804b04e60a6c09a404b80921b14445867505460e2c05589d10d5e1334264844d0e21011602386750b26113c02586fd0d8a012444a838d0722286405584d10089012e0238453089e164c04986750062007c1838a69112a0e4450c89d701560a9c8f186871a49011e8af80470cea3c542cb404787e61a1c02e40458cea0a8c153928b04ee29d2021c0951989010601e8019053d00fe1518387038100f603f837506ba01fc1ba897b06a6262201ccf7d05c9009626d81c2802f02ec4e740159c5e34240b98e64801733c413740098b8e16fa002c4a51071000673580051a2e0004804400580de05fc0c6848d1bee3af40898005001214cc0b2816308aa038c20e4009800a01bc246800b07ca002c037818d1d7a03ec002817f1bee12340898c4702c614a429a80091b32023402888e10027299c32440098226058c72f80f3035e496403780130012207c75f850b179a45d449c40099d6e3afc08983a50012050c0a38eb500ae13d41e284491276119c034401391d6207c0a3400b80de063475e80fb045a001475f81cf02fe37dc246811301e6017c000808f03ba3b7450d81610a2a00446cc8085001606ac0f791c7070e16046658eab24de16ac15b88051d821f8c7dd84af1d762b0475c846b097d004604781bd00da332c3bf80b48017286c29485151dba3adc089806f0072002c75c8011074a002475a8d2708da4242008c5150de6023c75b8c4706363ccc02b844b14fe407475a91750506145c822400b943614a476e86f3011e044c623903b0c560c6c0428a1b0a2a0774089805f00020e940048eb5208a1eec3de872d1f5627c41548a851d75001617f80048013044c1d28eb5007201bc8ba842f0a663cc475d902b14363ae48438e5f03561142002c0051b3201bc0c68ebd01f63afc0e7817f1bee123408980f31f023b7471881651cbe145475b822d035e002400591748013002475a800b80b2142c17c81488013397c7598039010a3afc02f8451208a3ae43de8dc71f563aac15e8cfd1d810016037818d1d7a03ec75f81cf02fe37dc246811301e6017c028800503c6077472f82ff1c6205943d6822d1d6e14540438eb300a2023462381ab0012084c01b83c3001610243de8fab055e0af475690711d81002e6238ac122ea41ac39040099d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x46378800500fe001c41f8707149e0664086863b068e04dc8ab867b0285001e40880fb225e11046fe89f5025e09445774005800a006440d84e5000b047c36c86fd0022001c00280130632478c32486d92082005c17b80190d3a18fc00f8069123a15ec94488a71079007e0038005003e004400983190d52055411291e30c921bc436c90410052005c17b85e5096a00ac283814102720b22015c03f0c4a15ec16685250a5e1b4c3b1863102e6072c2c28d391ade34f2009c6d90dfa004c0028007044a007c30e86d9204e19dc10780170bca3f8404c40138026004200fc0110032007a00bc0110032005c00fcfb500fa214a00bc007000a047c06240138032214a008c00700fe0014081811f0c19001e8f180d90de2001c17b86d90022004c18f805902260c342848ceb1111004e06c801105ee1bc436c83d3225a006433a91b310a5004637882f70db20f4c02d8016800f0364008800700260bdc85886f10db2191c18640138026191c1a0401380b21b6409c8509059100461908007800e1bc405040078142016c17b86d90c3e40dc30f8005000e016c36c9015046e17fc7ab8644800f001c30f82290b8202ea003c2f70022468c675831b04961bc417b86d9000e047417b8d070055004617b80a10635001600280110026180c016827f048d004e0088ceb079e2c4400c86d9005e007c336801307aa195466c9095001e4092009c66d003e0f3c2fd85f50bfa080c521918080230f3c58882f700321b640088013005e11f45048047024604540cf86d3063a214c30c837080270f3c36c8021002600dc20d8b630e2d004e018802119d617fc00940378c8e41044ef402d80420f3c36c8419082e0c04270889880230f3c58886d90022034c20c8417005a08a409e402d84a20bdc00c86d9005e0134035825e80230f3c58880190022038c1d59117034609dc0174011879e33ac58882f70032014c008831d10a61484016805b04c2080c2e083f880230bdc1c88eaf079e33ac36c8059022a19dc01b8229027a0a94008841a80a733ac13980e7079e2c4436c82f719d609dc00c802f009a1b4c0298bfd107a18541a04053803e0f3c00c86d9063a214c29085c5031e02dc1fc84150a05013667582f700321b6403c81190a42097a017cceb05ee1b6401b8a7f064601644294005800a0f640118033005e0bdc36c888901b1001668880a305ee1b6400280d301e100160518005034e0ce400c8ceb023e2c4417b86d90756332c25581af083615ec3178f370c8e14145b6825122d6141c7a28053117218b4448804c81e303c420b40a3834e0eac00281a706722c4417b86d9037a028c8948548814706f400281a7014600644298fb5020d028e29b811f0bc2001418c86cd03f2069c1d48005063201f427684e909c2047c19b801919d60bdc32484151996028c254883d02b60402051c0a30b9207c2051c1450706028c4eb8cc6837b047c00c90310bc21c420d3cb1105ee1b640d384170836038c31e862f1549069e0d381af882a03620d3c41905ee1b6479b853b0c7a2ada0b1ccc10c65041e19c8170800b041c002863d20cd0016833902b0db20bdc8d1853b0009041e58882f70db2058c46882f70032192420c81070ce6195a0b1cf370c5e18f432d83672346078c29d816281570fac11080410155066e00c803c81db01cc21e80ed0f8901e603c899e83032c040cd89b5171a069c0c0883f1022478c5c181af14da08848978b8b01263ef20d7cb8d00321c3c56a41a7971a26d403f835f1551069609791b6833715d45c6418f853a23b2084c9b300fe2a9c1a88a6a81f303e4251835481f301fc07c898481ff2d545c08a77227e2aba070c0e10746067403681bf0382367488a838e8183478c27580c1004e2d5459a85f7170221c43f687e70fae3da42389063096e151a060c55101aa0304064d13b0bd2178c3ba819709a61732060c81b0ad62f3a053c66b226202a416c868f04d625a43574089846630da042ca55123e025c4ec403f807e1c3c0424087866647ea042c0a7010a00fc383889310f6478c0448221010e024c47e40a780320212044c089007d022e8758883031e0ddc47681090b8a0a7467140898e0e23ca043d12f21b24282042c03f0e0e229201fc03f113e1c2c4804083a3fe3d242778598807f0304042803f11f64284412808320de2332042c0c110f200fc47d90a1104e1e2c042867710f9021604280890a8500fe335803f10fa1bf404280890db21bec36b86d5111a233447780830f12355201fc03f10c6021404482690ce223343208279010e1bf436c824917b222340d38de102622fba043c8c310c6021c045808511b64264400875d215a2234167820b0bd617d410c88ef07d648f2041c03f10c6021c042875b215a44b4446403f81fe020c06483a3074241ac33b82eb0d8a00fc2ab80a70bca0e7435740ff833623ec43e80ff018202140448d4c833721e443e91e311de020c10f808701121b9482a8235185e0e1c60c4083810603fe00c888c8183478c47740839fd203241dd834f077a0b4c041808701160214044887d10f2087414680c10f021aec1798f69071a0e2c5a8819d057e236c22e85470b190326480870911cd00ae01580330ae6083a04dc21121d60e7c06440958336383404d80950e0e06943868257172902560d280ff012a1c4207fc5d10506) (ReplayFast.packedGroup 6 0x1e54030862701ae16a44d540618daa1b5c36c80cf0dc21be441f88110e0e26b423289be802301840ec851d0021033625990288023002c6438c5f1782312c0658493055a097400840bd80161bec35786d50db2033406980bd0c6e448432182a1011230fc28e8c3881a7034c03840d78daa05e2069c00b0df61abc36a868f000e05e436b80d3135615544e140d38dae1c1c4d687551389033600586fb0d5e01c431b80bd0fee26ba065c00b142e03f45dd40c58aa21784061c6d70e9102f605e80c3176a097461640c384c6244a05ec00b177630c412c8c448177335461d40b7854e0222056c6d70afe15ec2ef854e8143002c62f8c77184a1d0c5f040998dae14cc2bd404980162eec2188c5c8077001c2ba8562802715ec5e3400b8092402c36a86d9046a02b4356801300763cc436a86d70df61b6432480490a0a08d404c850307ea002c04483628017002c00380130daa1b5c4fd8a0513fe280c3aa89fc8077002c00380130daa1b5c36c86ad016e321c0c9843307ea3224233857900921a942e58235191a30e40508495007613c205bc6ad000e1b5436c8429009208d40448c3a80171b5436c8283046a002a056c0891769028600380130daa1b5c37d809917c610a42178be117be140c1fa40998daa192400986d70df6026461d80a11e6218f46588485189a31f412c82dc8143001c00986d7190e10ac2bd8c908133001c00986d7085210bc21980990af6322204cc0130dae32c42bd8c7e80171ab404c828300261b5436b86d90bd2154c0058c3c8133004c668407982e63042033cc2902fe2ffa02ec6d50456101c06f40138026013e36c803c802701c4360801300ce026400980710d8201e4050804f00ba004c033815f00e21b5436b86d9082a14fc00382eb0bc608d435689b90e9230f443588690cce032c62740a180ce1b5c05080ad0a7e402c2f18749178d02b600980710d8201e2050c067002601c436080998a6601e6352914480cf004c02e804f00e21afc3628349076e2ada009c04f075e01c436186370c7a01e41a5900b109a0c9c1db8099002630140b68be90daa1b5c36c800707961ab403340138dae1b64079817f02e62f9c6068c151812051c24f82bd039a06ac009875f1f4607da04cc0710d860d2c805854f009e1b5c36c8bb1176613040a3914f032e15fa03cc05d009e1b5436c833b00f229bc619407980ba0cec02780710c6e1b5436c821905d60644137806b00f20cba02ec6d906fa1b5436c8049046a0262027c04f009232bc36c837906b21b5411a8c3304ea01742ee8051072e319a027ccaf0d7e1b1436c80a105860b0402740a180fe01243e990d101ae37fc36a86d9046a0e046e78deb1842028413a40a384de2faa050c173031a07d46038c6f01b614bc2f2409998660226029826e80f731b42148c6a80f301fc36a86d906760cfc2978c3318e6319c638870500a101c636a8648800f478c0618071000e0ee45c34007a3c601c40618007172101c645b807910360e7c4418071033a2c241de807b05ce26e450d845d042d01c603c881b110601c48e3807b80f2206c875826b04222c4c653839f000a293417f91e3007e030c55b8221040217ca03ccb1700f20e4c5264079a3c6030c653822115260bd403c8677162e1ba40388aff20de2bc426d88b1015207a458985ef24d501e658b82fb23c6030c4fb8a93162e1ba40388aff0032293417a822300f22c4c2f7807b15d2118c1ed836f01122bc41448caa811317bc26d8f8e80f7478c06189f700f22c4c2f78019149a088c54982f5162e1ba40388aff22d60ffc578893b09b604c47f940798cd6478c0618019149a088c54982f5162e01c457f8ca706d2294407b879d0f2e02a440a87871ed21a3c28280a7087e1ab48b4860b0d6e45fc582906f031613aa038c07900e227dc03d91e30186088c65581a1008a29c404c84eb07ea02840448248814303541b24099808a1b5c0568af680f7478c58b82fb127601ec03f807113ee030c1118045042243ac5748b1304d6025c6a0829115e210343c2407b80e227dc061822315260114574809706d248a43ce87970f0e1e8c7e88cab04d60bd45008195071e05341ca807a80e301c403cc539149901c68f180c306120114574867720de2bc465384f9015501ae067836080c7273c092405b938e087c5d240598ed22b22029c70700a1011e8fd87f4806f1c3c03f8707008e1c4402986d720d6016401b8ace80b327b436b91e315ba01fc37984e122ae19ec5e68127203a0f8c28d8a470a4604fc034405380fe011c02985890df1014e38780470e0e478c56e86f7000a47ac90a8198809b04bc8c5404785fe28ec44190eb073e08443838047021a1bcc38c91e3007e0d341a3863b02361b5c270867b22d623840a540478e1a01fc38386f90db61b7c0238b9517f60ddc42f804d04a2231c2b4918a809b1c3450e80950c8e2d12023c2ff110643ac1cf8211007e0d3450d8bfb06ee478c1cf807f02ba3fa4028823506c213348208c3d1fc2179201fcfe9119d00de37080bc805f00fc211402d807e0ae2015c03f00c500a601f8070803f00fc0664017807e1d02009c03f0f91004601f8f86800f00140038707149e08846534007800a01fc3838a4f000e2bcc31d81a5107e0662003cb4b000a1c1c5278b8700fe001c008883f0332154408680c90ddd)) (q (ReplayFast.packedGroup 6 0x19040c5851f1711005e1f58d5d09e5004e00591e300222a9c5c080170025007e34080a8802f2e044d9826914662e22009caa7001a284c1118d91021226cc914879d102a1e1c0038223014a454c5928b89099a029a008c00d001629aa006c0191f79002e383818080030034000800b0daa1b5c37d86d91f6a3df401c82a70e460134051400d80021b5c37d86d91f6a00e405a80688013479c0df400180021b5436c800700120044218800d0962005c00f81e50a7e41dc20b8fef009200d401980231892422c086816904ba30dc4bd89bd064a088c0b2400d801a00240038011085610c42198013099a321a00fc009000e004421886d50dae003400b84cd07ea05ec605401780161bec3578167182d0046004801100522ec2008c00902ee2eca006c0c3001300245e380010dae00345e0800700222efc2108017178900460048bc700021b5436b820300223f845d8401180e21b5436b80090db200444db800b0daa1bec36c80b71769004631286d50dae0fd40058bbb0df61b64241805507fa1abc5e283fb178618dc065848f09ae2edc5da801f03962eca004c0010daa1b5c0088009001a31fc1e790770c2e30440b68bfe801b000400586fb0a5600b42ef80c70d5d002600880070002002c36b842f00560024631852b0bbe15e2004c011000e10bc015800100161b5436c8025099a00b4004853f001a437c23d86250c7a2f9462780ef187a08e402b8170801b00040088007085e00ac01284cd005a002429f8c110a2a1a8c64c82b109a2119c07a86d5191e0f1c324849b000212c4312863d0f9e313c326800d18b20fc463c40098002133425886c31e620022016c6d70a5615e2015c00100161bec3578157192100960008011004a00bc614853f00f1009625886c313c214ac2ef80088023001c00086d50dae00441fa803b002610bc21282cd190e177c1024013800e1b5436b83f5002600ea008c00700021b5c008803b004a10bc2128017190d0096003803b0dae004e00080170049004600086d70022322400980178bbe15fa009c6d70afe002c37d86af18be1b5c36a82c5000e00046128013190a0f441fe8617139e042c5f08bf9017627440d982630141004e0008c250b96321c00586fb0d5e317c07a86d50dae080c162846700be167c36c843f091e3c9c2b387df0fba0f0c3e5802d088a111c63b85810c9627440f3806f02a214bc6ee907c80231b5436b8203000e000421480110026133461381731fc2303a009c6d7000e10a42bf801180021afc3618c91094e133423c80090a96011474640018daa1afc36b86c30022004c003802b002e00042a2803b07c60fd423c848308ce13342cb85531912323c5f2849d0792017406f822b012a00dc416883f0e5620443d7918d088d00ee1718431085631ea000c0170bc60002017c6d50dae0fd463f8fef0ea2313a000c011094a013c00b802b000e000400986d50dae1b0c01d86a3005e0f5c2cb80c318fe012c7f780df189e0fa412e816e8097013c0088013002e1a8c000802b094a00bc36a817c805f1afc36b86c3082e10642a486250e9203d402f8c99005e31e419c83348077005c009800b0daa1b5c1e78617139e018c025803b00cd013e00b80070026004425b800b0daa1b5c631842b0092317c1fa83cf0e62274c26680630075005e36b86d5002e37340084017802200040158013002e054c00386d50dae13344c640178dae15fc61185cb002e02640b98c0a802f308c0e7800b18ba03d402f8c7b0d46127464182b1002e20240568c23039e1b5436b86d90af614542d7870518ea3f7419c8473013e2fda015c0070026004436a86d7009e304c0308c97013215fc0158c8a80c3001c00980110daa1b5c21880611901013e0b98c2a809b1b5c36c81468003013c0058c5b009a004c00886d50dae001c0328191099a0fd4634842518d614cc7f787510001019602785e3032101861fa84cd01d1013602783268057109426683f51901004e35f86c3005601345e385490025013636b857b0aa200ac00884b70daa1b5c36c854f0802001c0a984cd07ea013c5df8bbd09d60df401b8405087500ae5e480110dae00a45e3857b0a2a14cc2bf8bc1093a01940058bbb0daa1b5c26683f517662efc0e783c50d462f2c01587bd00ee1042014c00b17761b5c37d86d903122ebc089921f22022eb41538bb5051604b400340138dae0352008c0c500221e945e3401180260044062800b0df61abc36a86bf0dae1b0c02f8a17009a013c0588007085210bc03083f50406059c233854500f6322c62f857f1f16124c2e58c770052130a058c7a5192101de312864880c331fc2998024809b303c2a7800702ce10bc60540298fba0abc0144013818a002c37d86af0dae031c00980070dae15ec0c2402598f631f42148bbe8023053c00586fb0d5e1b54008854f0c6a1922008c0c500161bec357867f0daa1b6405e8219046a349400880250b721b545b7800b0d8a1bec3618b7516a617cc21f826b049232ec2cb82a3035202c41ef40258db203e436a8cd70cfe009438386d70db22d1c532804d09b9009636b86d90e0e29945918077006e2d1c363894f00161bec361883f108a1fa43fd8b7d16ee42f401281808023002c37d86af0db21b5405e84d7019a08d41419017018a1b5c0088c93179231946458c51055a10a4248825d0b0e) (ReplayFast.packedGroup 6 0x1248ad81f281d3491c8f1802b003d029e00f881311f20224053400381d2424c00880030bca12dc4098e0123c6133426584d300ae007c923808519da00ac23b87db0eba06ec0db81270276065403d9157007e01dc2d3844d1b5102068f1801e800717948f1801f00220cb4042924700ae132c67684d30056000c1fa8dad0dfe1a8c6d74003803e491c0158e01036a178c01e8077022203b424c8081000606b40bf816b193e286c64e40ed9b4e368c6d68dab0b1614746c140e9875e47aa003c421000d039e212800681c710a400340df885e001a005c5990015036e2cd800a81af167400540d588ae002a069c5b30015033e2da800a819b16c400540cb8342002a063c4e90015031637383da802b05d400a40c38422043a060c011230d02fe10c8dbd011102f63ba84d3089a2a1a051d2470146456205dc075003d02be01e837d0afa156c74c40ad844649140244075815a1c4405d8029006e442c40b87d9017a002c060808b00ea48fc25b80af0f822f3a057c0bb015a442c40b87d9247e12dc05f880f1ed21c440579062818300a401b80bd001602fc1978710817f02ec05687110aa215dc3d38bce817b00a4009871120f610fc2d880bb015a00dc88588170fb2022c23884b70bc902ee388800707c60fa427340b7a42e2a5405ac60f0fe21ae47f140ad815a02c60088098815f167c2f040ad843e058a00dc709003502a60148037806e3eb200dc01b0add007e00d801e80b7006c02d408580360212053c01b014d029600d81488147006c08b4075803601d2050c01b0151027e00d85f8813b006c27b409980362da204ac01b0ab9024e00d84ea8117006c902407f8036089a03dc01b111d01e600d886480ef006c531407380362c72038c01b153101be00d890a80d7006c51a406980362a72033c01b1415019600d89ea80c7006c5154061803621fa02fc01b1681017600d8b6080af006c5414055803624c2029c01b12c1014600d894c809f006c4924037802200648f1801b006e2574027801f052e289c0098b3d012e001c00d80a507ce2ad4021c9ef24a500de00d804f046a007c14b8037172e01340138b3d0aa2010c2f4404f8036270a026c01b07fe19e400f403780361c245d5402f89c6002a00dd1e30026006c008802f11220dcc0eb808b06c100d6864800a80370044383804d003600d40498a28806b00d404a801b0772013403f8037107e11043c188110c0e01441b0829721ce18442668a7d07c64a2c5a182d8809b006c1dc8037107e2044303912f043236f402940458b2e002a01fc8eb0015006e3b68035003600fc03f84411c3900fe00d81830cd60a7c8968e1d08821db200dc83f006e006a016c3090079007e01f8b450022011453b802d12ae007c18a8adb143e004c59a804d155e1b743ce8787009e0b4c2638910809f011453b802d12ae04a450f831515b6004c59a8097003e013455786dd0f3e1d6c0dd87970f460bd45d286e9008223c41de806d072a0e84198817701fe06d44ea87c0809b2fec108888305fe0e7c37991fb16cd00b65a2804f003f00a40228a77007e25c40088ba1062a2b6c5d28013090217dc3fe87ff0f36208c90e80a9003e255c05f86dd155d007e5a28b6f007e0c5456d8ba500262cd40058ba1003e00b45578551015d011618a801915b500fe18a8adb00aa00a400c801109c600fc0228a1f12ae2cd404b804114ee1f44263804d0b9e0c4c04e859c80ab0c5456d803f002201144ab8b550256006427583f5028e131c11a8df0809b013401fcba514b600645f683af00222b6c53b8a1f007a007c55782f5137a131c1be86eb07820eec3ce879705a60e543c387a3051e451c1358b6f0b62381a00fcadb197e2b6c005802900262e945d08b35009e220c1cf90eb05fe25c450d819504d600fc5508ab7003d013e52e80290026004453880c90aee0302026c12912ad010e020800704420f9c30888190096205c3e384b7087a154423380430f421f643038649009a0fd402a855f009d01561da90ce809f12dc0058f19247e14140868b74809b3ecc685404b80e6001a021c221000e0f9c30888170f8e181c0258fb3000e08841f384b7009a1a9c3568043054d012e23384b7000e10043248437086a154402583f502c2430a025c6ad0c7a012c747404d8442001c1f383090c0e08d402680731a1501363038221061208d400384670be21ab425b804107ea2e7c270804d069601cc6848121070101361f3855101d9012e12e8e828093088c1894035800a00d201dccc9159900060009126807300048134035a3c600be017801b800e006c2ba803380020d92017c89100320044011867500d5008e00086fc80230004835400d8002265a005c00b000241ac6c8802314d6478c5c08a1304460044592800d16920fac097832a801b0004006802314d6478c5c08a1304460044592905506ca2e2401e800707ce157c8bd874f16c900b62f185e901c23fda015c3e7000d00a6000905480470604385801915a5004e00090408023000400689970cf22e02006cfbd001600343768010801b25440068a6b002201fc5098013015208448758b8904d606044d9841f043a20843cd8d72802702fc008d1e30022004c0058b811b2225445a480231426088c256802587d2001a011c95102622a9c006867705d60424708879d0f3e20543f78135164a))) (q (q (ReplayFast.packedGroup 5 0x90a016c01900e9009e8f180ba804700c41828209040e32ec4d8402180820c4a00ecee71a6a039c7754015a1d6084406182410501002e8f180098012004401481f08013008c00e800b00520022005c023003a005400f801100160be402d805f005200dc01385510042013426f855900ba00ac1d392688017008c00e801f00ae00b400a822300be00a401980370aa2002c02e809d0575002e0148037005645ec380812701de1aec93180dc8013007c00880270aa20124065803f00421b4417c800b01ae00248a84021819628240108b030381012600f8011004e1544024808b0096013600f8011004e15440248075012901262f180c901c20122025c0370886007c00880270aa217bc28a80c5121e0bcc3ff8823228609ac65d85e300931dd483a403f805e00fc06b850d01a62e8a00ec0110cde013200ac011013200340708023002201843398029003e009c2a880bd0bd1003600882ec8007000c006806d019e0242001c003008200e404d8211110643ac01b80cb04d601bc7dc8e01043a0c4c009879d217e1e1c41191e30522007c5a7917a801b000c020803900320df48f1801f046a02246f687711c5e007400680cb0782005408280c0803b013c0a3815900a203340da40038152010401c80030136220c0ca801323c6007c05f912f0356205c40c875b0f4206e418980848007004c0d5801d000600640424003803a000c00c806a8007007432581ab008200e4025801906fa015c0248edd000606d43558b2f00ed000e020814700061c0c701404b8b3e033476a8019035601041be80771eca056446486ab1b0100760d5830906fa012c06980cf003a297a025c30906fa02441e0404981b6020c2f240478056146a01ec22322ba012200ec03d011e023403c801d036100e600c8039008e04ea01cc03923c617a42a88033003d011e09391e3003e011c05c80ea808f011c020801100261aac8f1801f003203c404482350056363474a809f2352012c684404781b2478c00c8011046a022419a801f002603c401580a500f6184440b88190fb21e2c10891e3003e00ac00880130d5600dc0238097230a0a443268d9681e3491c09490be81d7144c2f485e31efe36e40b8407b824e478c00f915700f607147be81bf143605c405cc551006501ee093868f0d2a1a5c00c807b0252011a03dc67f22d60044409805722ae01dc03d91e3003e00dc2f792470d5639dc075802f01ae01140678511143626e411d89df05020ef41cf83b302b201aa023c0191c0200447dc91e3003e00dc020812722ae088c8b590bf00561c0417982f5009e1bc405c839f008d014e02b812900a503be017818681db) (ReplayFast.packedGroup 4 0x8600b8001016500761768e0d012e090a000d1e30012004c8f180170002004411a80890072024c1fa81471be1006e12180ab0101005e00c8001803601640088001007613640328017212600748f1801f0012088c03f9217016a140200ec01b00b2478c012801e80372f3c008801723d6005c8f18089004e07f404a4017979e00a401b91e3003e148c045802724ea025200ac0a10e7600da003c01d000e34c40718ee2800f001c06f8d328003002c0098027002a478c00f8001005a0c2401880390006005c03880730146136c3ce8797102a0e6c01980a0802f00e48f1801f0062005c03380ab1f09005e01c801f0062088c00b82f500d20fac05b4017803e088c01c83090062005c188885d0f3a1e1c48882d315f9005e1f58311242e1e7c3f78016802b004c018802d0612231c8f1801f01120054010879d0f3e20543f780170485005600d873e80031bcc17f80270422220c87580d1073e021c1a6815d02be26c406380010029008e17c8f45004611f44d8402d805a00c44098e01119247ac05991e30072004c001924701d22a543f688150f0e1f5c23b9185096e110c05380368067191c00f8089004a1842016d1e3005a007a018d1e3003e00b4009825123c6002402091e3003e00cc7068031025202ca019d1e30d4100c617680b3008e)) (q (ReplayFast.packedGroup 3 0x15c03180530159002e00680170016007c001829f001202842f6803d0252482200bc00323d5003e09480ac801b000c04c400b899a000400180310d1e1414007818b01aa284400d4003802200340018011001a002c8f1801f0032204c000803922d600a44e680370112066c00b400b8002003401c801923c6007c005916b005200dc2f780890336007407480850b76491a00ed1e3015a007a00dd0750bc9005e015917a801b00048b5800b0486478c00f80190002094400b800d005602cc00e8042802f478c00082510032022411a8031015d004e0178044800300044638021025e005c00080b30002231c09980130035) (q (ReplayFast.packedGroup 2 0x2dec107802307c200d401780e500fa3cb428691cf082e004c2ef8006801b005c00f800f000600240059209001a022a007c0030161003604b802b0446000c14f812924aa03b48bd80148017000c38880110a46000c04c800b006e000c14f8009003e003402a800f21250036385800b006e000c14f8009003e) (ReplayFast.packedGroup 1 0x23c6000c38880010016000c01880110012003400282f924fa01048968029128a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29336 : (runProg 6 (evenMask 217) (s29336,get4 s29336 0) p29336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h100 h110 h116 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z5263,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z7132,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4250 u127 127),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1072,(R Z5414 u127 127),Z1072,Z1072⟩,⟨Z1962,Z6618,Z1962,Z1962⟩,⟨Z2836,Z7491,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4731 u124 124) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5686 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6789 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z7814,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5090 u84 84) u100 100),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5826 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2295,Z6907,Z2295,Z2295⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z5302 u127 127),Z879,Z879⟩,⟨Z1819,(R Z6310 u80 80),Z1819,Z1819⟩,⟨Z2605,(R Z7188 u80 80),Z2605,Z2605⟩⟩,⟨⟨Z284,(R Z4464 u124 124),Z284,Z284⟩,⟨(R Z1124 u94 94),Z5474,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2908 120),Z7542,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4951 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),(R Z5723 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,Z6818,Z2210,Z2210⟩,Z3333⟩,⟨⟨(R u93 Z635 93),(R (R Z5146 u84 84) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),(R Z5858 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2402,Z6988,Z2402,Z2402⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z919,Z5346,Z919,Z919⟩,⟨Z1873,Z6398,Z1873,Z1873⟩,⟨Z2657,Z7230,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),(R Z4546 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),Z5602,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),Z6742,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2951 121),Z7596,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R Z5010 u124 124),Z486,Z486⟩,⟨Z1386,(R (R Z5752 u124 124) u127 127),Z1386,Z1386⟩,⟨Z2234,Z6860,Z2234,Z2234⟩,Z3390⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5185 u84 84) u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6002,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2449,Z7046,Z2449,Z2449⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4114 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,(R Z5381 u127 127),Z981,Z981⟩,⟨Z1921,Z6514,Z1921,Z1921⟩,⟨(R Z2766 u125 125),(R Z7398 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4650,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R Z5648 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2112 121),Z6760,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z7729,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5056 u124 124) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u12 Z1404 12),(R (R Z5788 u124 124) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2252 12),Z6887,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3470⟩,⟨⟨(R u71 Z746 71),(R Z5220 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z6074,Z1706,Z1706⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7072 u80 80),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z5273,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6198,Z1787,Z1787⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7146,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4292,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5436,Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z6638,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2849 u56 56),Z7498,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4915 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R Z5694 u100 100),Z1288,Z1288⟩,⟨Z2171,Z6796,Z2171,Z2171⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u12 Z562 12),(R (R Z5100 u84 84) u124 124),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u93 Z1490 93),(R Z5833 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6922,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R Z5309 u127 127),Z895,Z895⟩,⟨Z1825,(R Z6334 u80 80),Z1825,Z1825⟩,⟨Z2632,(R Z7198 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z288,(R Z4470 u100 100),Z288,Z288⟩,⟨Z1129,(R Z5487 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z6725,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7557,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u12 Z452 12),Z4980,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1355,Z5732,Z1355,Z1355⟩,⟨Z2219,Z6831,Z2219,Z2219⟩,Z3359⟩,⟨⟨Z647,(R Z5151 u84 84),Z647,Z647⟩,⟨(R u93 Z1590 93),(R (R Z5868 u124 124) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2417,Z7006,Z2417,Z2417⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5353 u100 100),Z943,Z943⟩,⟨Z1895,Z6418,Z1895,Z1895⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z7253,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),Z4574,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5615 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),Z6747,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2956 121),Z7613,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5019 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1391,(R Z5766 u124 124),Z1391,Z1391⟩,⟨Z2238,Z6866,Z2238,Z2238⟩,Z3434⟩,⟨⟨(R u7 Z707 7),Z5193,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6018,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),Z7050,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z996 u52 52),Z5392,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1925,Z6538,Z1925,Z1925⟩,⟨(R Z2771 u125 125),(R Z7412 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R Z4668 u124 124),Z334,Z334⟩,⟨Z1222,(R (R Z5661 u100 100) u124 124),Z1222,Z1222⟩,⟨(R u121 Z2121 121),Z6772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z7747,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z545,(R Z5066 u84 84),Z545,Z545⟩,⟨(R u12 Z1408 12),Z5796,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2256,Z6891,Z2256,Z2256⟩,Z3489⟩,⟨⟨(R u12 Z759 12),Z5243,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1726,(R Z6110 u80 80),Z1726,Z1726⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z7078 u80 80),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5284 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6218,Z1791,Z1791⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7153,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5442 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2854 120),Z7515,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5701 u100 100) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z6802,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u12 Z566 12),(R (R Z5126 u84 84) u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5842 u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2334,Z6954,Z2334,Z2334⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z5318,Z910,Z910⟩,⟨Z1833,Z6358,Z1833,Z1833⟩,⟨(R u116 Z2643 116),Z7207,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z293,(R Z4486 u100 100),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5498 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z6732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z7584,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z4989 u124 124),Z459,Z459⟩,⟨Z1364,(R Z5737 u127 127),Z1364,Z1364⟩,⟨Z2223,Z6840,Z2223,Z2223⟩,Z3376⟩,⟨⟨Z657,(R (R Z5164 u84 84) u127 127),Z657,Z657⟩,⟨Z1614,Z5962,Z1614,Z1614⟩,⟨Z2428,Z7017,Z2428,Z2428⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z5363,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,Z6438,Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),Z7268,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4602,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5626,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),Z6752,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2963 121),Z7701,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z5034 u124 124),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1396,(R Z5773 u127 127),Z1396,Z1396⟩,⟨Z2242,Z6874,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R u7 Z716 7),Z5200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6038,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z7057,Z2461,Z2461⟩,Z3670⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4154 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1049 u29 29),(R Z5401 u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6558,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z7462 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4688 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R (R Z5670 u100 100) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z6776,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7759,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5075 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1412,(R Z5806 u127 127),Z1412,Z1412⟩,⟨(R u12 Z2260 12),Z6895,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3503⟩,⟨⟨Z774,(R Z5248 u100 100),Z774,Z774⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z7087,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5293,Z864,Z864⟩,⟨(R Z1814 u100 100),Z6238,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2596,Z7160,Z2596,Z2596⟩⟩,⟨⟨Z268,(R Z4366 u127 127),Z268,Z268⟩,⟨Z1106,(R Z5462 u124 124),Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z6698,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7527,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),Z4941,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5710,Z1328,Z1328⟩,⟨Z2198,Z6810,Z2198,Z2198⟩,Z3321⟩,⟨⟨Z621,(R (R (R Z5136 u84 84) u100 100) u124 124),Z621,Z621⟩,⟨(R Z1574 u29 29),(R Z5849 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6961,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z914 u84 84),(R Z5340 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u52 52),Z6374,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2647 116),Z7214,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z297,(R (R Z4510 u100 100) u127 127),Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z5508 u124 124) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2031,Z6737,Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z7591,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,(R Z4995 u100 100),Z476,Z476⟩,⟨Z1373,(R Z5745 u124 124),Z1373,Z1373⟩,⟨Z2228,Z6856,Z2228,Z2228⟩,Z3384⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5176 u84 84) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5982,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2434,Z7041,Z2434,Z2434⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,Z5375,Z973,Z973⟩,⟨Z1911,Z6478,Z1911,Z1911⟩,⟨Z2755,Z7278,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z326 71),(R Z4642 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,(R Z5637 u127 127),Z1194,Z1194⟩,⟨(R u57 Z2086 57),Z6756,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7708,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5046 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1400 12),(R Z5781 u124 124),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2246 12),Z6880,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3455⟩,⟨⟨(R u7 Z723 7),(R Z5206 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6054,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z7063,Z2472,Z2472⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4183 u84 84) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u93 Z1058 93),(R Z5407 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1951,Z6586,Z1951,Z1951⟩,⟨(R u126 Z2815 126),(R Z7469 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4714 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5678 u100 100) u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2151,(R Z6783 u80 80),Z2151,Z2151⟩,⟨(R (R Z3095 u52 52) u58 58),Z7803,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5081 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5816 u124 124) u127 127),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6900,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3519⟩,⟨⟨Z811,(R (R Z5257 u100 100) u127 127),Z811,Z811⟩,⟨(R Z1761 u100 100),Z6142,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2542 121),Z7100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),Z5264,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,Z6166,Z1770,Z1770⟩,⟨(R u121 Z2551 121),Z7134,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z194,(R Z4251 u127 127),Z194,Z194⟩,⟨Z1076,(R (R Z5417 u124 124) u127 127),Z1076,Z1076⟩,⟨Z1963,Z6626,Z1963,Z1963⟩,⟨Z2838,Z7493,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4732 u124 124) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5689 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6790 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z7823,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5091 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u93 Z1484 93),(R Z5827 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2310,Z6909,Z2310,Z2310⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z5305 u124 124),Z882,Z882⟩,⟨Z1820,(R Z6318 u80 80),Z1820,Z1820⟩,⟨Z2611,(R Z7189 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z285,(R Z4466 u127 127),Z285,Z285⟩,⟨(R Z1126 u94 94),(R Z5479 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),Z6720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7543,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4953,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u94 94),(R Z5724 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2212,Z6821,Z2212,Z2212⟩,Z3341⟩,⟨⟨(R u93 Z637 93),(R (R Z5147 u84 84) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1582 93),(R Z5859 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2404,Z6993,Z2404,Z2404⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5348,Z938,Z938⟩,⟨Z1879,Z6402,Z1879,Z1879⟩,⟨Z2658,Z7240,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4547 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5606 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u56 56),Z6743,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2952 121),Z7605,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5011 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1388,Z5754,Z1388,Z1388⟩,⟨Z2235,Z6862,Z2235,Z2235⟩,Z3415⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5188 u84 84) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R Z2450 u127 127),Z7047,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4115 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5388 u124 124),Z982,Z982⟩,⟨Z1922,Z6518,Z1922,Z1922⟩,⟨(R Z2767 u125 125),(R Z7400 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5649 u127 127),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z6761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z7741,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z5058 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1405,Z5790,Z1405,Z1405⟩,⟨Z2253,Z6888,Z2253,Z2253⟩,Z3471⟩,⟨⟨(R u71 Z748 71),(R Z5221 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z7074 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5275 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7147,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5437,Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z6642,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2850 u56 56),Z7508,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4919 u84 84) u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5696 u100 100) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u12 Z563 12),(R (R Z5101 u84 84) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5834 u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6936 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,(R (R Z5312 u124 124) u127 127),Z899,Z899⟩,⟨Z1827,(R Z6338 u80 80),Z1827,Z1827⟩,⟨(R Z2634 u52 52),Z7203,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z289,(R Z4477 u100 100),Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5492 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2920 120),Z7568,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u12 Z453 12),Z4981,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,Z5733,Z1358,Z1358⟩,⟨Z2220,Z6832,Z2220,Z2220⟩,Z3372⟩,⟨⟨Z652,(R (R Z5155 u84 84) u124 124),Z652,Z652⟩,⟨(R u93 Z1591 93),(R (R Z5871 u124 124) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2423,Z7009,Z2423,Z2423⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z5356 u100 100),Z958,Z958⟩,⟨Z1897,Z6422,Z1897,Z1897⟩,⟨Z2719,Z7265,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4582 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5616 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2064 120),Z6748,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2957 121),Z7614,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R Z5020 u127 127),Z491,Z491⟩,⟨Z1392,(R Z5767 u127 127),Z1392,Z1392⟩,⟨Z2239,Z6868,Z2239,Z2239⟩,Z3441⟩,⟨⟨(R u7 Z710 7),Z5195,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),Z6026,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z7052,Z2454,Z2454⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4128 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5395 u124 124),Z1023,Z1023⟩,⟨Z1928,Z6542,Z1928,Z1928⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7413 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4670 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R (R Z5662 u100 100) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2123 121),Z6773,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z7749,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5071 u84 84) u124 124),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1409,(R Z5800 u124 124),Z1409,Z1409⟩,⟨(R u12 Z2257 12),Z6892,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3498⟩,⟨⟨Z761,(R Z5245 u124 124),Z761,Z761⟩,⟨Z1729,Z6114,Z1729,Z1729⟩,⟨Z2507,(R Z7079 u80 80),Z2507,Z2507⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5290 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z6222,Z1805,Z1805⟩,⟨(R u116 Z2587 116),Z7154,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5452 u100 100) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6678,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2855 120),Z7518,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4932,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5703 u100 100) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2188 u110 110),Z6805,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨(R u12 Z572 12),(R (R Z5127 u84 84) u100 100),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5845 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2336,Z6955,Z2336,Z2336⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z911 u84 84),Z5321,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1836,Z6362,Z1836,Z1836⟩,⟨(R u116 Z2644 116),Z7209,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z294,(R Z4490 u100 100),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5501 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6733 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7588,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z465,(R Z4990 u127 127),Z465,Z465⟩,⟨Z1369,Z5739,Z1369,Z1369⟩,⟨Z2224,Z6841,Z2224,Z2224⟩,Z3378⟩,⟨⟨Z663,(R (R Z5170 u84 84) u124 124),Z663,Z663⟩,⟨Z1623,(R Z5970 u80 80),Z1623,Z1623⟩,⟨Z2429,Z7037,Z2429,Z2429⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),Z5369,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,Z6466,Z1902,Z1902⟩,⟨(R (R Z2743 u54 54) u61 61),Z7269,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4614 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5630 u124 124),Z1182,Z1182⟩,⟨(R u120 Z2076 120),Z6753,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7705,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5040 u124 124),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u12 Z1397 12),Z5775,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2243,Z6875,Z2243,Z2243⟩,Z3449⟩,⟨⟨(R u7 Z719 7),Z5201,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z6042 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2462 64),Z7058,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4162 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1051 93),(R Z5402 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6566,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7463 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4691 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5671 u100 100) u127 127),Z1235,Z1235⟩,⟨Z2131,(R Z6779 u80 80),Z2131,Z2131⟩,⟨(R u121 Z3060 121),Z7797,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5077 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1413 12),(R Z5809 u124 124),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2261 12),Z6896,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3505⟩,⟨⟨(R u12 Z776 12),(R Z5249 u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1758,Z6130,Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z7090,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R Z5296 u124 124),Z869,Z869⟩,⟨(R Z1815 u100 100),(R Z6294 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2598 116),Z7163,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z269,Z4430,Z269,Z269⟩,⟨Z1108,(R Z5463 u127 127),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u127 127),Z7539,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4942,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),Z5713,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2204,Z6811,Z2204,Z2204⟩,Z3326⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1576 u29 29),(R (R Z5852 u124 124) u127 127),(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6965,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,Z5341,Z915,Z915⟩,⟨(R Z1843 u52 52),Z6382,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2648 116),Z7217,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z298,Z4514,Z298,Z298⟩,⟨(R u7 Z1148 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,Z6738,Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z7592,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,(R (R Z5000 u100 100) u124 124),Z483,Z483⟩,⟨Z1375,(R Z5746 u127 127),Z1375,Z1375⟩,⟨Z2230,Z6857,Z2230,Z2230⟩,Z3385⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5177 u84 84) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5986,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2438,Z7042,Z2438,Z2438⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z975,Z5376,Z975,Z975⟩,⟨Z1914,Z6494,Z1914,Z1914⟩,⟨Z2758,(R Z7294 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R Z4643 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,(R Z5641 u124 124),Z1203,Z1203⟩,⟨(R u57 Z2089 57),Z6757,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7713,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z5049 u124 124),Z519,Z519⟩,⟨Z1401,(R Z5782 u127 127),Z1401,Z1401⟩,⟨(R u12 Z2249 12),Z6884,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3456⟩,⟨⟨(R u7 Z725 7),(R Z5207 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6062,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2474 64),Z7064,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4187 u84 84) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1060 93),(R Z5410 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1954,Z6602,Z1954,Z1954⟩,⟨(R u126 Z2816 126),(R Z7470 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4715 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R Z5679 u100 100) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6785 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7808,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5086 u84 84) u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5817,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6903,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3521⟩,⟨⟨(R u1 Z814 1),Z5258,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),Z6146,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2544 121),Z7102,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5266 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z6174 u80 80),Z1771,Z1771⟩,⟨Z2556,Z7137,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5432,Z1077,Z1077⟩,⟨(R Z1971 u110 110),Z6630,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2843,Z7494,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),(R Z4904 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5691 u100 100) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2164,Z6793,Z2164,Z2164⟩,⟨Z3231,Z7826,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z560 12),(R Z5093 u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u93 Z1485 93),(R Z5830 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6911,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R Z5306 u127 127),Z885,Z885⟩,⟨Z1822,(R Z6322 u80 80),Z1822,Z1822⟩,⟨Z2613,(R Z7192 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z286,(R Z4467 u127 127),Z286,Z286⟩,⟨(R Z1127 u94 94),(R Z5480 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),Z6723,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7547,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z436,(R Z4964 u124 124),Z436,Z436⟩,⟨Z1341,(R Z5730 u124 124),Z1341,Z1341⟩,⟨Z2216,Z6824,Z2216,Z2216⟩,Z3351⟩,⟨⟨(R u93 Z641 93),(R Z5149 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1584,(R (R Z5862 u124 124) u127 127),Z1584,Z1584⟩,⟨Z2407,Z6995,Z2407,Z2407⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R Z5350 u124 124),Z940,Z940⟩,⟨Z1893,Z6406,Z1893,Z1893⟩,⟨Z2665,Z7241,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4550 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5607 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u56 56),Z6744,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2953 121),Z7607,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),Z5015,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,(R Z5759 u124 124),Z1389,Z1389⟩,⟨Z2236,Z6864,Z2236,Z2236⟩,Z3425⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5189 u84 84) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),Z7048,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4116 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,(R Z5389 u127 127),Z984,Z984⟩,⟨Z1923,Z6522,Z1923,Z1923⟩,⟨(R Z2769 u125 125),(R Z7401 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4666 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R (R Z5652 u124 124) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),(R Z6764 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z7742,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z5060 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u12 Z1406 12),(R Z5794 u124 124),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2254,Z6889,Z2254,Z2254⟩,Z3472⟩,⟨⟨(R u71 Z749 71),Z5239,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6086,Z1723,Z1723⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z7075 u80 80),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5276 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨(R (R Z2584 u52 52) u58 58),Z7149,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4307 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),Z5439,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,Z6650,Z1977,Z1977⟩,⟨Z2851,Z7512,Z2851,Z2851⟩⟩,⟨⟨Z387,(R (R Z4920 u84 84) u127 127),Z387,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5697 u100 100) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2183 u110 110),Z6799,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u12 Z564 12),(R Z5121 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5837 u124 124) u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z6949,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,Z5314,Z907,Z907⟩,⟨Z1829,Z6350,Z1829,Z1829⟩,⟨(R u116 Z2640 116),Z7204,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z291,(R Z4478 u100 100),Z291,Z291⟩,⟨(R u7 Z1135 7),(R Z5493 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7578,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u12 Z455 12),Z4982,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1361,Z5734,Z1361,Z1361⟩,⟨Z2221,Z6834,Z2221,Z2221⟩,Z3373⟩,⟨⟨Z653,(R (R Z5156 u84 84) u127 127),Z653,Z653⟩,⟨(R Z1604 u127 127),Z5954,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2425,Z7013,Z2425,Z2425⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5361 u100 100) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1898,Z6430,Z1898,Z1898⟩,⟨Z2735,Z7266,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4583 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5623 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2070 120),(R Z6749 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2961 121),Z7623,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5027 u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1393,Z5768,Z1393,Z1393⟩,⟨Z2240,Z6869,Z2240,Z2240⟩,Z3443⟩,⟨⟨(R u7 Z713 7),Z5197,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),Z6030,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z7055,Z2459,Z2459⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4143 u84 84) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5396 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1931,Z6550,Z1931,Z1931⟩,⟨(R u126 Z2803 126),(R Z7449 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4686 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R Z5663 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),Z6774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z7750,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5072 u84 84) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1410 12),(R Z5801 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2258 12),Z6893,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3500⟩,⟨⟨(R u12 Z770 12),(R Z5246 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1734,Z6118,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z7085,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5291 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z6230,Z1808,Z1808⟩,⟨(R u116 Z2589 116),Z7155,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,(R Z4362 u124 124),Z247,Z247⟩,⟨Z1103,(R (R Z5453 u100 100) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6686,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2857 120),Z7523,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4935 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5704 u100 100) u127 127),Z1316,Z1316⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,Z3318⟩,⟨⟨Z599,(R (R Z5128 u84 84) u100 100),Z599,Z599⟩,⟨Z1553,(R Z5846 u127 127),Z1553,Z1553⟩,⟨Z2339,Z6956,Z2339,Z2339⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z912 u84 84),(R Z5325 u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1839 u52 52),Z6366,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2645 116),Z7210,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z295,(R (R Z4506 u100 100) u124 124),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5504 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6734,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7589,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,(R Z4993 u100 100),Z472,Z472⟩,⟨Z1370,(R Z5741 u124 124),Z1370,Z1370⟩,⟨Z2225,Z6843,Z2225,Z2225⟩,Z3380⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5171 u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1625 64),Z5974,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2431,(R Z7038 u80 80),Z2431,Z2431⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5371 u124 124),Z971,Z971⟩,⟨Z1903,Z6470,Z1903,Z1903⟩,⟨(R (R Z2744 u54 54) u61 61),Z7273,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4618 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,(R Z5631 u127 127),Z1183,Z1183⟩,⟨(R Z2078 u100 100),Z6754,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7706,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5041 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1398,(R Z5777 u124 124),Z1398,Z1398⟩,⟨Z2244,Z6877,Z2244,Z2244⟩,Z3452⟩,⟨⟨(R u7 Z720 7),Z5202,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6046,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z7059,Z2463,Z2463⟩,Z3674⟩⟩,⟨⟨⟨Z164,(R Z4168 u84 84),Z164,Z164⟩,⟨Z1053,Z5404,Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z6570,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7464 u80 80),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4702 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5673 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z6780 u80 80),Z2136,Z2136⟩,⟨(R (R Z3069 u124 124) u127 127),Z7798,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5079 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1414 12),(R Z5812 u124 124),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2262 12),Z6897,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3506⟩,⟨⟨(R u12 Z777 12),(R Z5254 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1759 u100 100),Z6134,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2538 121),Z7094,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R Z5297 u127 127),Z875,Z875⟩,⟨(R Z1816 u100 100),(R Z6302 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2599 116),Z7164,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z270,(R Z4462 u124 124),Z270,Z270⟩,⟨Z1109,(R Z5471 u124 124),Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z6714,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7540,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4946,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u94 94),(R Z5715 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,Z6813,Z2207,Z2207⟩,Z3327⟩,⟨⟨(R u93 Z628 93),(R Z5138 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1579 u29 29),(R Z5855 u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6978,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z916 u84 84),Z5342,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1844 u52 52),Z6386,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2649 116),Z7223,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4518,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z6740,Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7593,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,(R (R Z5001 u100 100) u127 127),Z484,Z484⟩,⟨Z1379,(R Z5748 u124 124),Z1379,Z1379⟩,⟨Z2232,Z6858,Z2232,Z2232⟩,Z3386⟩,⟨⟨Z683,(R (R Z5181 u84 84) u124 124),Z683,Z683⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5990,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2440,Z7043,Z2440,Z2440⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨Z976,Z5378,Z976,Z976⟩,⟨Z1919,Z6502,Z1919,Z1919⟩,⟨Z2761,(R Z7297 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R Z4646 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R Z5642 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2091 57),Z6758,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),Z7714,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,(R Z5052 u124 124),Z535,Z535⟩,⟨(R u12 Z1402 12),(R Z5784 u124 124),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2250,Z6885,Z2250,Z2250⟩,Z3458⟩,⟨⟨(R u71 Z742 71),Z5209,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6066,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2476 u46 46),Z7065,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4247 u124 124),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1064 93),(R Z5411 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1956,Z6610,Z1956,Z1956⟩,⟨(R u126 Z2818 126),(R Z7479 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4719 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R Z5683 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6786 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7809,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5087 u84 84) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5821 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6905,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),Z5259,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z6150,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z7121,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5267 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6194,Z1773,Z1773⟩,⟨Z2560,Z7145,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4274,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5435,Z1079,Z1079⟩,⟨(R Z1974 u110 110),Z6634,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2848 u56 56),Z7497,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4905 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5692 u100 100) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2166,Z6795,Z2166,Z2166⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u12 Z561 12),(R Z5096 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1487 93),(R Z5831 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6912,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z5308 u124 124),Z887,Z887⟩,⟨Z1823,(R Z6330 u80 80),Z1823,Z1823⟩,⟨Z2629,(R Z7195 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z287,(R Z4468 u127 127),Z287,Z287⟩,⟨(R Z1128 u94 94),(R Z5486 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7548,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z440,(R Z4965 u127 127),Z440,Z440⟩,⟨Z1349,(R Z5731 u127 127),Z1349,Z1349⟩,⟨Z2217,Z6829,Z2217,Z2217⟩,Z3353⟩,⟨⟨(R u93 Z644 93),(R Z5150 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,(R Z5864 u124 124),Z1585,Z1585⟩,⟨Z2413,Z7001,Z2413,Z2413⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R Z5351 u127 127),Z942,Z942⟩,⟨Z1894,Z6410,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7244,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4566,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5611,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z6745,Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z7608,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z489 u76 76),Z5017,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1390,(R Z5760 u127 127),Z1390,Z1390⟩,⟨Z2237,Z6865,Z2237,Z2237⟩,Z3427⟩,⟨⟨Z705,(R (R (R Z5192 u84 84) u124 124) u127 127),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6014,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),Z7049,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4118 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,Z5391,Z987,Z987⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨(R Z2770 u125 125),(R Z7410 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4667 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1217 120),(R Z5655 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2119 121),Z6765,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z7743,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5061 u84 84) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1407,(R Z5795 u127 127),Z1407,Z1407⟩,⟨(R u12 Z2255 12),Z6890,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3475⟩,⟨⟨(R u71 Z751 71),Z5241,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6102,Z1724,Z1724⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7077 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5283 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6214,Z1790,Z1790⟩,⟨(R (R Z2585 u54 54) u58 58),Z7152,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4308 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5441 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6658,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2852 120),Z7514,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4921,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u58 58),(R (R Z5700 u100 100) u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2185 u110 110),Z6801,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u12 Z565 12),(R (R Z5125 u84 84) u124 124),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5841 u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2332,Z6951,Z2332,Z2332⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z5316,Z908,Z908⟩,⟨Z1831,Z6354,Z1831,Z1831⟩,⟨(R u116 Z2642 116),Z7205,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z292,(R Z4485 u100 100),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5497 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6731,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7581,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z4985,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1363,(R Z5736 u124 124),Z1363,Z1363⟩,⟨Z2222,Z6835,Z2222,Z2222⟩,Z3375⟩,⟨⟨Z654,(R (R Z5163 u84 84) u124 124),Z654,Z654⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨Z2426,Z7015,Z2426,Z2426⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5362 u100 100) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z6434,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),Z7267,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4594,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5624 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6750,Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z7639,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z5028 u127 127),Z493,Z493⟩,⟨Z1394,(R Z5772 u124 124),Z1394,Z1394⟩,⟨Z2241,Z6870,Z2241,Z2241⟩,Z3445⟩,⟨⟨(R u7 Z714 7),Z5198,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6034,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2460 64),Z7056,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R Z4146 u84 84),Z141,Z141⟩,⟨Z1046,Z5397,Z1046,Z1046⟩,⟨Z1937,Z6554,Z1937,Z1937⟩,⟨(R u126 Z2806 126),(R Z7461 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4687 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),(R Z5668 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2126 121),Z6775,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z7755,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z549 12),(R Z5073 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1411 12),(R Z5805 u124 124),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2259,Z6894,Z2259,Z2259⟩,Z3501⟩,⟨⟨(R u12 Z771 12),(R Z5247 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1735,Z6122,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z7086,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5292,Z859,Z859⟩,⟨(R Z1813 u100 100),(R Z6234 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2590 116),Z7158,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z267,(R Z4364 u124 124),Z267,Z267⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6690,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2858 120),Z7526,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4936 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1317,Z1317⟩,⟨Z2196,Z6808,Z2196,Z2196⟩,Z3319⟩,⟨⟨(R Z620 u29 29),(R (R Z5132 u84 84) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1560,(R Z5848 u124 124),Z1560,Z1560⟩,⟨(R (R Z2342 u110 110) u125 125),Z6958,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5326 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1841 u52 52),Z6370,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u116 Z2646 116),Z7212,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z296,(R (R Z4508 u100 100) u124 124),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5505 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6735,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7590,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R Z4994 u100 100),Z473,Z473⟩,⟨Z1372,(R Z5742 u127 127),Z1372,Z1372⟩,⟨Z2226,Z6844,Z2226,Z2226⟩,Z3382⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5172 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,Z5978,Z1637,Z1637⟩,⟨Z2432,Z7039,Z2432,Z2432⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R Z5372 u127 127),Z972,Z972⟩,⟨Z1905,Z6474,Z1905,Z1905⟩,⟨Z2748,Z7274,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z325 71),(R Z4641 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R Z5636 u124 124),Z1184,Z1184⟩,⟨Z2083,Z6755,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7707,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z5045 u124 124),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1399,(R Z5778 u127 127),Z1399,Z1399⟩,⟨Z2245,Z6878,Z2245,Z2245⟩,Z3454⟩,⟨⟨(R u7 Z722 7),Z5204,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6050,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2464 64),Z7061,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4182 u84 84) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1054 93),(R Z5406 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6574,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7465 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4704 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R Z5674 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2138,(R Z6782 u80 80),Z2138,Z2138⟩,⟨(R u64 Z3077 64),Z7799,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5080 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1421,(R Z5813 u127 127),Z1421,Z1421⟩,⟨Z2269,Z6898,Z2269,Z2269⟩,Z3515⟩,⟨⟨Z782,(R (R Z5256 u100 100) u124 124),Z782,Z782⟩,⟨(R Z1760 u100 100),Z6138,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2541 121),Z7097,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z5301 u124 124),Z877,Z877⟩,⟨Z1817,(R Z6306 u80 80),Z1817,Z1817⟩,⟨(R u116 Z2602 116),Z7175,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z271,(R Z4463 u124 124),Z271,Z271⟩,⟨Z1121,(R Z5472 u127 127),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2907 120),Z7541,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5716 u127 127),Z1338,Z1338⟩,⟨Z2209,Z6814,Z2209,Z2209⟩,Z3328⟩,⟨⟨(R u93 Z631 93),(R Z5142 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),(R Z5856 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2401,Z6987,Z2401,Z2401⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5344,Z917,Z917⟩,⟨Z1871,Z6390,Z1871,Z1871⟩,⟨Z2655,Z7227,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),Z4530,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5600,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z6741,Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z7594,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,Z5005,Z485,Z485⟩,⟨Z1384,(R Z5749 u127 127),Z1384,Z1384⟩,⟨Z2233,Z6859,Z2233,Z2233⟩,Z3388⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5182 u84 84) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5998,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2448 u127 127),Z7045,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,(R Z5380 u124 124),Z978,Z978⟩,⟨Z1920,Z6506,Z1920,Z1920⟩,⟨Z2764,Z7322,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),(R Z4648 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R Z5645 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z6759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,(R Z5053 u127 127),Z538,Z538⟩,⟨Z1403,(R Z5785 u127 127),Z1403,Z1403⟩,⟨(R u12 Z2251 12),(R Z6886 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),Z5216,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6070,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,(R Z7068 u80 80),Z2485,Z2485⟩,Z3690⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4248 u124 124),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1067 93),(R Z5413 u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1957,Z6614,Z1957,Z1957⟩,⟨Z2825,Z7490,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4730 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5685 u100 100) u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2160 u58 58),(R Z6788 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u64 Z3219 64),Z7812,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5089 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5822 u127 127),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6906,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3525⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),Z6154,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2548 121),Z7125,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29336 ok29336)
