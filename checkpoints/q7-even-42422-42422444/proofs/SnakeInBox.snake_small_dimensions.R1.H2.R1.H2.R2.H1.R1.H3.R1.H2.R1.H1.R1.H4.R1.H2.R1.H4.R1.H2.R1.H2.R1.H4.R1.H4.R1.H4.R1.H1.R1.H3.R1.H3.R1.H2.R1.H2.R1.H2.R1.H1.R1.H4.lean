import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s41941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 131956429127724) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1103483072902791176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 7453178237092054122508) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 42334217805837) (lf 16644104264) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 963870381587365942) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1130500273828397082) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7305649324896429572116) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 8633886960198017777692) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 981896874993221704) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 1130525564609478712) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 891813885987192864) (lf 3162395) (lf 3162395))) (node (node (lf 981886983818403986) (lf 126450682888232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235326147) (lf 136354475966548) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 7305604282303086018568) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 7453376419664914595896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597573) (lf 123155771523083) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 963869282075738164) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996997) (lf 1130485979237498892) (lf 5167996997) (lf 5167996997)) (node (lf 132507192090855) (lf 8781388846397831544844) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 918828892453707908) (lf 1035945571099918422) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686383) (lf 1008926175512969270) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 138003608223776) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 8781532965983954173972) (lf 2007277) (lf 2007277))) (node (node (lf 117110136348821) (lf 8412634117704157593628) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405154423445291048) (lf 136354072313928) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 122610245066907) (lf 1130522267014070342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 7453277329477995986980) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 123159932780584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 1117021364810498134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 8781560015069509140550) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 918828887084204043) (lf 4630683653) (lf 4630683653)) (node (lf 15772115119) (lf 8412670159695316156468) (lf 15772115119) (lf 15772115119)) (node (lf 1062970472097415308) (lf 1130488178797658132) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 8191237151226128269324) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837191354318982) (lf 16644833291) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282388643) (lf 1026922976333332538) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 1130525563267301412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 7305793441184017317910) (lf 3260675) (lf 3260675))) (node (node (lf 12416376981) (lf 8486529180390187106332) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629402) (lf 1008922878454431820) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 6493884492663606050824) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 8781541981979301953572) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 810742495758942252) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 1035953273654001764) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 7453367386077380771848) (lf 16040911015) (lf 16040911015)) (lf 3227993))) (node (node (node (lf 1122439) (lf 123157517230134) (lf 1122439) (lf 1122439)) (node (lf 11879686285) (lf 1053965470187470900) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 1103472078725873686) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 7453178241490100633620) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 837755296490520604) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1117010367815008314) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 1130504673351368752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 7305739400187512029210) (lf 3293453) (lf 3293453))) (node (node (lf 50029725442067) (lf 1035926877187244072) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819292335) (lf 8634103159368411021388) (lf 12819292335) (lf 12819292335)) (node (lf 1008928926708973726) (lf 7969660047360073564168) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3309881) (lf 7969885243834116915238) (lf 3309881) (lf 3309881))) (node (node (lf 55528894341157) (lf 131952938647596) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1117021365884239974) (lf 5973286983) (lf 5973286983)) (node (lf 16108011748) (lf 6789068428839538032652) (lf 16108011748) (lf 16108011748)) (lf 3539301)))) (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1117018063456993324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 1130511267736879112) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 747674506507845644) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136398098442) (lf 1035940071326973963) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1958063) (lf 1053942375476953142) (lf 1958063) (lf 1958063)) (node (lf 8043744303020015894674) (lf 1130512368456482842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 6789149498030877360148) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645083369476) (lf 1116992773615435804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 1053954470104891464) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570708) (lf 1130514569895690302) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326235) (lf 909835981346619424) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 954875276826345512) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1117021364676280404) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 882780298318970888) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 8781560007372927746104) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 1053941275965325364) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849541) (lf 1130493675819008012) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 7453232280287582666764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647215) (lf 123159932780555) (lf 647215) (lf 647215)) (node (lf 16174686353) (lf 1117012566569861174) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 1103478676735262756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974943) (lf 738672804677025814) (lf 974943) (lf 974943))) (node (node (lf 1252047976952643590) (lf 1080980469271134236) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416639157) (lf 16107962440) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 1130534361642156102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 7305739405685070168100) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 136354072313896) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1053965472737607770) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8191102041038283653128) (lf 1892455) (lf 1892455)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 131952938418187) (lf 13221568645) (lf 13221568645)) (node (lf 128655344124076) (lf 1008923976355463220) (lf 128655344124076) (lf 128655344124076)) (node (lf 778319) (lf 1130494775867523092) (lf 778319) (lf 778319)) (node (lf 679987) (lf 8191264172823892541452) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 136354743771236) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 8043699252721969889338) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 1130500274633703462) (lf 135804653084887) (lf 135804653084887)) (node (lf 3449251) (lf 828746997589868570) (lf 3449251) (lf 3449251))) (node (node (lf 14564139159) (lf 1117019161894895644) (lf 14564139159) (lf 14564139159)) (node (lf 12819325107) (lf 1117010369022967884) (lf 12819325107) (lf 12819325107)) (node (lf 6376087639) (lf 7453115184498247565320) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 7305703377987562766374) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 8043591158634331406380) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768226848774) (lf 1053968771675144294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 7453376393276635529224) (lf 131407143526599) (lf 131407143526599)) (lf 3473755))) (node (node (node (lf 1122313) (lf 136351656099851) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 8634103146174271488052) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513252360850833424) (lf 1130504671606538262) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1728691) (lf 738671705165398036) (lf 1728691) (lf 1728691))) (node (node (lf 3422740499) (lf 1026906483658653724) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930775) (lf 1080983769819332666) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 1130514568956166192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 8781650062872800903194) (lf 3244303) (lf 3244303))) (node (node (lf 10404368996933625331722) (lf 123157516566568) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12752191664) (lf 136355549642828) (lf 12752191664) (lf 12752191664)) (node (lf 123710025212121) (lf 6124994647185017716744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473723) (lf 8191327237512327004198) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 8486421102795223040044) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899512329) (lf 1103463281693196296) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 1008906384169156660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1130514566271811592) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676941) (lf 972854491231813644) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 136353132675083) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1008918478931460150) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 134701180551200) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130777) (lf 7305703368091958116372) (lf 16712130777) (lf 16712130777))) (node (node (lf 99516339626131) (lf 918820090991411228) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 136353669611592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 1103490773510832196) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 7231871364596804927524) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 136353132675112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 42336097181763) (lf 1117012568717344854) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 8191246185913173721150) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 117656804573224) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 8043699249423435006004) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 1103489670241091596) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 7231952416195958210572) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433745) (lf 125359358771211) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 131956429209654) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1103486373316771876) (lf 52232775721031) (lf 52232775721031)) (node (lf 7449862207) (lf 6789140491931134230550) (lf 7449862207) (lf 7449862207))) (node (node (lf 12282159251) (lf 1117010365801742364) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 131956696973384) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1130534362850115672) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 7305766427282834440228) (lf 3440941) (lf 3440941))) (node (node (lf 999903581552459926) (lf 16107962408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 8634103167064992415834) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 7453277314084833198088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1026919677798285323) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1008926175378751540) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1103486372243030036) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 7231799298206673846292) (lf 2007267) (lf 2007267))) (node (node (lf 139273) (lf 136354877718535) (lf 139273) (lf 139273)) (node (lf 1387139475112869908) (lf 1117004870256787514) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 1130511269750145062) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 6125057707475405668378) (lf 3227913) (lf 3227913))) (node (node (lf 14564139145) (lf 954857684640038952) (lf 14564139145) (lf 14564139145)) (node (lf 1126004372998078618) (lf 1080983771027292236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195727) (lf 6051198663690790535176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 7305739406784581795878) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 8633886968994110799916) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 136355147153514) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143297191) (lf 7969903241739952013320) (lf 131407143297191) (lf 131407143297191)) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 112155286896647) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1080992565509832756) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 891794094777696276) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 8412490002516081475612) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1053965470590124090) (lf 65424633159703) (lf 65424633159703)) (node (lf 189121973370952) (lf 1130525564072607792) (lf 189121973370952) (lf 189121973370952)) (node (lf 3195157) (lf 972867685371379744) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 123157785034792) (lf 102814874558611) (lf 102814874558611)) (node (lf 1507504) (lf 1008926177526235220) (lf 1507504) (lf 1507504)) (node (lf 15101313240) (lf 7305586267904576503816) (lf 15101313240) (lf 15101313240)) (node (lf 3244351) (lf 7305793455477668479024) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565637) (lf 8412679162496524402732) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1130488177992351752) (lf 1663051) (lf 1663051)) (node (lf 199018786078794) (lf 675616912067182604) (lf 199018786078794) (lf 199018786078794)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060024331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 8633913994989921583156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398221003) (lf 1130525561388253192) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 136353670029396) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369121227842846736) (lf 1117009268034928694) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510599237843) (lf 138001057775648) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056411) (lf 7231979442191768993812) (lf 2056411) (lf 2056411))) (node (node (lf 12147925125) (lf 1026906483658915868) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 1053959967663112264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 1130534361507938372) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 8191102056431446442020) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 136353669611560) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 131956429471830) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 7969732104954111623176) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 8191246189211708604484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 16106455051) (lf 4630585349) (lf 4630585349)) (node (lf 15772016813) (lf 8633995059783214399540) (lf 15772016813) (lf 15772016813)) (node (lf 990904631520952460) (lf 1103500665357533196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1076488969238724782) (lf 8781478918390379118604) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 16107962503) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 1117021362663014454) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130512369127571492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7305703369191469744150) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1035951070067343388) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 136354877718600) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 5682227753418909384712) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 8781532974780047196196) (lf 3178801) (lf 3178801))) (node (node (lf 158331889221648) (lf 136354877718568) (lf 158331889221648) (lf 158331889221648)) (node (lf 1026937276495052932) (lf 1117019166055645274) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007367) (lf 7969822176946659196936) (lf 15504007367) (lf 15504007367)) (lf 3424599))) (node (node (node (lf 73735) (lf 136351521865735) (lf 73735) (lf 73735)) (node (lf 164929965760524) (lf 1080983769416679476) (lf 164929965760524) (lf 164929965760524)) (node (lf 13893198023) (lf 1103500665894404116) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 6493947549655459119124) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 16644964487) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1080980471284400186) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1130522264866586662) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 6789149501329412243482) (lf 3178765) (lf 3178765))) (node (node (lf 972878684649324680) (lf 98960878764072) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1432179320012849198) (lf 1053965471798083660) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610245099727) (lf 7010429355525432049672) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178809) (lf 8781478932684030279718) (lf 3178809) (lf 3178809))) (node (node (lf 1351717) (lf 1116994973712465964) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1080992568731058276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999717) (lf 666609712812425228) (lf 16711999717) (lf 16711999717)) (lf 3375461))) (node (node (node (lf 106507) (lf 15032975371) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1008908583326662710) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 137999044313114) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 6125057704176870785044) (lf 974935) (lf 974935))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1080990366889197626) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 1103490772705525816) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 909818389160312864) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 116553870278696) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1026943874570682452) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 6051225685288554807304) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7453367412465659838520) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 1117012565898772524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 136354475638828) (lf 30239321546787) (lf 30239321546787)) (node (lf 113813212455107) (lf 1130504670667014152) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177963) (lf 7969687071156861091852) (lf 16175177963) (lf 16175177963))) (node (node (lf 80999653353768227677749252) (lf 16643588107) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 123157516714038) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1130504671874973722) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7969732111551181389844) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 1116991674103791644) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841255) (lf 123158993141832) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 1130511271360757822) (lf 15101272277) (lf 15101272277)) (node (lf 3195163) (lf 999900278654697504) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952621714) (lf 128649974579240) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13624729795) (lf 8486529211176512684116) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 738665108095631368) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7969885253729721565240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 1035913683047514123) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 123157382496308) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996941) (lf 1130488178260787212) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090831) (lf 6789149493632830849036) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385041) (lf 1035945568885194763) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 8412697182392592056374) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 138004682096672) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 7453376399873705295892) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957683957892) (lf 8633995046589074866204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171527639580724) (lf 125359358771272) (lf 171527639580724) (lf 171527639580724)) (node (lf 122610245001371) (lf 1103503967784779846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 7969786163542802956324) (lf 3162407) (lf 3162407))) (node (node (lf 120956816359564) (lf 1026940568519524392) (lf 120956816359564) (lf 120956816359564)) (node (lf 97926681115943860034904068) (lf 136355549724758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676901) (lf 7231871349203642138632) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 8191327255104513048646) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 123156845395979) (lf 9463472261) (lf 9463472261)) (node (lf 15772115107) (lf 8634031088580233429044) (lf 15772115107) (lf 15772115107)) (node (lf 1695823) (lf 137998641659924) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 7453376395475658784780) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187857) (lf 1035953265466703883) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1035930175722291258) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1103512761596231716) (lf 122610110882003) (lf 122610110882003)) (node (lf 3285391) (lf 7969885235038023893014) (lf 3285391) (lf 3285391))) (node (node (lf 14563860629) (lf 8634103132980131954716) (lf 14563860629) (lf 14563860629)) (node (lf 172627486793754) (lf 1117009269511323724) (lf 172627486793754) (lf 172627486793754)) (node (lf 14832738461) (lf 6789032397843495747592) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 8191264186018032074788) (lf 3326257) (lf 3326257))) (node (node (lf 6644080675) (lf 7527082324569524437036) (lf 6644080675) (lf 6644080675)) (node (lf 56630687899719) (lf 1053967672163516516) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 7969876220142187741192) (lf 16577781959) (lf 16577781959)) (lf 3277145))) (node (node (node (lf 1237127) (lf 123157516566539) (lf 1237127) (lf 1237127)) (node (lf 15906250925) (lf 131956429193268) (lf 15906250925) (lf 15906250925)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 7969687075554907602964) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 918820090991149084) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 1008926175781404730) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 1130507971886301232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 8191183115727181119514) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 1053941275965161512) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 1117018065604477004) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926708908190) (lf 8191020976244990836744) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 8191246172719034187814) (lf 3359035) (lf 3359035))) (node (node (lf 88253503491431971867082756) (lf 136350985158700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528713) (lf 136355549855846) (lf 4899528713) (lf 4899528713)) (node (lf 16644882660) (lf 7010429357724455305228) (lf 16644882660) (lf 16644882660)) (lf 3359079)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1117019162968637484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 1103490769484300296) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177957) (lf 828739301008474124) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 1053954470104891403) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 131953609736246) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 1008908581581832220) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 136353132675144) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 1130522266477199422) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 972886377069330464) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 981896874993221672) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 136355549708372) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 891787497707929608) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 8191327247407931654200) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 98959536488459) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 131953475518516) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 1130494775330652172) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411994831) (lf 8191102043237306908684) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9961593105863934033926) (lf 1035947767908483083) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1080961229026328720) (lf 1026943872557416502) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 1130500274499485732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 909407) (lf 891795194289324054) (lf 909407) (lf 909407))) (node (node (lf 10256777044238822162438) (lf 1117009266290098204) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 16644833352) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 1130525565817438282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 7453313358275015016484) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 125359358771240) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 131956429504602) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 6789194527430081380360) (lf 56631493189671) (lf 56631493189671)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 136350985674796) (lf 10000375941) (lf 10000375941)) (node (lf 128655344107682) (lf 8412679166894570913844) (lf 128655344107682) (lf 128655344107682)) (node (lf 909391) (lf 1103478675661520916) (lf 909391) (lf 909391)) (node (lf 1666396739890462770) (lf 8781559983183671934988) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139277) (lf 136354743484427) (lf 139277) (lf 139277)) (node (lf 1482805) (lf 1008918479199895610) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1103483074916057126) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 882790193923620890) (lf 3383707) (lf 3383707))) (node (node (lf 12416360585) (lf 1117021360918183964) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276699) (lf 1008926176989364300) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 5534689829625983565832) (lf 6376054863) (lf 6376054863)) (node (lf 3473717) (lf 7453277330577507614758) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 1008905284120641580) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 131956832206950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 7969885227341442498568) (lf 131407143526567) (lf 131407143526567)) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 1053944576446644282) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 1117018063993864244) (lf 130303739076749) (lf 130303739076749)) (node (lf 184723188580368) (lf 1130507970141470742) (lf 184723188580368) (lf 184723188580368)) (node (lf 9224480056518695862450) (lf 747678904554356756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 131951864643612) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1117012566838296634) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1103500667773452336) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 747687700647411744) (lf 3260687) (lf 3260687))) (node (node (lf 10404369013426299748362) (lf 131953609588776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1556664) (lf 1008923978502946900) (lf 1556664) (lf 1556664)) (node (lf 123709958095064) (lf 6493929528659879837704) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506491) (lf 7231952435987167510576) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 1117004869317263404) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1130484879457419272) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 7969660049559096819724) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 8633895980591412068404) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1103500665089097736) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 6125057699778824273932) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 123159530496084) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215841098488869093392) (lf 8412634131997808754742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544182333624451366932) (lf 137999715434528) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16711884985) (lf 7231952420594004721684) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537312389) (lf 954848888547246108) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 123159664312392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 1130512371275055172) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 123159530078248) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 1026943874704900182) (lf 46734143692867) (lf 46734143692867)) (node (lf 195719848542276) (lf 7231862342004387381256) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 8781650082664010203198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 15033491496) (lf 872488965) (lf 872488965)) (node (lf 10920724715757726105608) (lf 1008918478797242420) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121509793800333) (lf 1103490769752735756) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855513644349823500462) (lf 7305739392490930634764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 126458870685798) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 136354475720758) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720439936224313406) (lf 7231862349700968775702) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12282224791) (lf 1008926173768138780) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 136354743484488) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 1130534363252768862) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 7305793448880598712356) (lf 3457325) (lf 3457325))) (node (node (lf 158331889221648) (lf 16644833320) (lf 158331889221648) (lf 158331889221648)) (node (lf 1026937276964839618) (lf 1080989269525037146) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400238163494748198) (lf 7231952413996934955016) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 1035926877187244043) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510409228) (lf 8412697181293080428596) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 1130507970007253012) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7305586274501646270484) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 136354877718539) (lf 3288604689) (lf 3288604689)) (node (lf 11363446580124630417428) (lf 8043735281518988918842) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 1103490771497566246) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 6789140494130157486106) (lf 3260681) (lf 3260681))) (node (node (lf 101165137297544) (lf 981879282806915112) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564735) (lf 1117012568046256204) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 6124985639985762959368) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 7453313359374526644262) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 1116991675177533484) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 16644964576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 8191327221019652587528) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 9740205152083120300038) (lf 117653516124167) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228259887) (lf 1117021362528796724) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1130514567211335702) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 972858889278324756) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 8486276978811053899804) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 131956429242426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189121973354568) (lf 1130534360165761072) (lf 189121973354568) (lf 189121973354568)) (node (lf 3227925) (lf 828753594659684384) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 131953878057000) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8412697198885266473044) (lf 1597507) (lf 1597507)) (node (lf 15101296856) (lf 7969669054559328321544) (lf 15101296856) (lf 15101296856)) (node (lf 3277119) (lf 7453376415266868084784) (lf 3277119) (lf 3277119))) (node (node (lf 125906229436549) (lf 1117010366875484204) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 137997836353544) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098570) (lf 6051207673089068548108) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539)))) (node (node (node (node (lf 1106053) (lf 15033491467) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1116994974249336884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173263995074) (lf 1130534357481406472) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7449960551) (lf 7305649320498383061004) (lf 7449960551) (lf 7449960551))) (node (node (lf 918820095555379332) (lf 136353669611531) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1369121227708629008) (lf 1008923976489680950) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 117112149942421) (lf 138001460477984) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 7305766418486741418004) (lf 2056379) (lf 2056379))) (node (node (lf 14295408773) (lf 136349911416860) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 131955757334600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 1103492972668338246) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293473) (lf 8781397866791225835556) (lf 3293473) (lf 3293473))) (node (node (lf 86321998758028) (lf 123159664312360) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 136354475982934) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848296484) (lf 8191093033839028895752) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457357) (lf 8781541999571487998020) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 16644104232) (lf 1409392645) (lf 1409392645)) (node (lf 12550774947) (lf 1117004869854134324) (lf 12550774947) (lf 12550774947)) (node (lf 1062962225558880396) (lf 1130525561656688652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 7305766414088694906892) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433759) (lf 16107962379) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 136355549462582) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 1130514568150859812) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 7231952421693516349462) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 1053965468576858140) (lf 118209782210711) (lf 118209782210711)) (node (lf 2039993) (lf 131957099675720) (lf 2039993) (lf 2039993)) (node (lf 15101305037) (lf 630578716770140168) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 7453376408669798318116) (lf 3211569) (lf 3211569))) (node (node (lf 19327623184) (lf 131957099675688) (lf 19327623184) (lf 19327623184)) (node (lf 8412670172895966150788) (lf 1080992568059969626) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 8191183105831576469512) (lf 15504007335) (lf 15504007335)) (lf 3490135))) (node (node (node (lf 188423) (lf 136351522545716) (lf 188423) (lf 188423)) (node (lf 164929764360204) (lf 1117012566435643444) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966972619) (lf 1103503964429336596) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 6789095454835348815892) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 16644964363) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 1117009268303364154) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 1103503965637296166) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 118759605059720) (lf 963869282075574312) (lf 118759605059720) (lf 118759605059720)) (node (lf 12819325111) (lf 131956429389900) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099679) (lf 7231790284410349322248) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211577) (lf 8191210143922015158310) (lf 3211577) (lf 3211577))) (node (node (lf 29140078370853) (lf 918828887084433452) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 1117021365750022244) (lf 4899528773) (lf 4899528773)) (node (lf 16712081639) (lf 6051198665889813790732) (lf 16712081639) (lf 16712081639)) (lf 3424613))) (node (node (node (lf 221195) (lf 126450682888203) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8633913996089433210934) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1103472078994309146) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 6493992585651732906004) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1008905283046899740) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1117019163908161594) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 1130512370469748792) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 999890383049900064) (lf 3277079) (lf 3277079))) (node (node (lf 837756402579759250) (lf 117653516124200) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13356277955) (lf 1035951073825439828) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 6125012661583527231496) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 7969876246530466807864) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682161262724) (lf 1026943871886327852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 1130494775062216712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943843) (lf 6789095450437302304780) (lf 16040943843) (lf 16040943843)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 8486529189186280128556) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1130507969201946632) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 8781343810401557757964) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000833945388945089052676) (lf 123158993141771) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433767) (lf 1026920777310076982) (lf 1433767) (lf 1433767)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 8191093040436098662420) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 7527091322972686172188) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 1026932871938015304) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 1103490773108179006) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 891817184522125344) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 16106717224) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1117018066141347924) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 747672307484590088) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 8191246182614638837816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 136349911932956) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 1026919677798449204) (lf 31339370061863) (lf 31339370061863)) (node (lf 5167947789) (lf 137998104789004) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090799) (lf 7231871351402665394188) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385035) (lf 136353804247126) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 8634058111277509328950) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 1103473179177041956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 7969885233938512265236) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 1117004868243521564) (lf 1237015) (lf 1237015)) (node (lf 171527639580712) (lf 126458870415432) (lf 171527639580712) (lf 171527639580712)) (node (lf 120410684874907) (lf 1130525565549002822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7010591500505180471332) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 1035947767908483112) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1026943874973335642) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 7305658325498614562824) (lf 15369543845) (lf 15369543845)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 10000343173) (lf 10000343173)) (node (lf 102266259734690) (lf 1117009267900710964) (lf 102266259734690) (lf 102266259734690)) (node (lf 647243) (lf 1103472078591655956) (lf 647243) (lf 647243)) (node (lf 811091) (lf 7969885229540465754124) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1053967664244621323) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 131953878171706) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1130534359360454692) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 738675003700281370) (lf 3318163) (lf 3318163))) (node (node (lf 12416376969) (lf 1117018062383251484) (lf 12416376969) (lf 12416376969)) (node (lf 172627285393434) (lf 8043744298613848326220) (lf 172627285393434) (lf 172627285393434)) (node (lf 8265136760400524181660) (lf 7231754255613330292744) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375413) (lf 8191327236412815376420) (lf 3375413) (lf 3375413))) (node (node (lf 6644097059) (lf 7822230229749414133804) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 131956697989220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 8191237149027105013768) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 11611185293) (lf 136354475704372) (lf 11611185293) (lf 11611185293)) (node (lf 1071978770998051014) (lf 1130494776001740822) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 8191048004439824875540) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 981870486713860124) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8412697184591615311930) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1103490772168654896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 7305793443383040573466) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 136351521865768) (lf 50031738707987) (lf 50031738707987)) (node (lf 860289795624386718) (lf 1117019165116121164) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926440472734) (lf 675614713043927048) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 8781541983078813581350) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 1008918478260371500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 136355549888618) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644964582) (lf 7231790286609372577804) (lf 16644964582) (lf 16644964582)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1117021361991925804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 1130512367248523272) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 882782497342226444) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 131955086163979) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 136351656247350) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1130525562596212762) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7305658332095684329492) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 8633913981795782049820) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 123159530078280) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130525565012131902) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 1026932871938015272) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1008926177660452950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 6125057697579801018376) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 8781623057767711047736) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 100059182333963) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 136351522029620) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1130504670935449612) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994799) (lf 7305703363693911605260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187975) (lf 136354072313867) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1035951071812173878) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1103483074781839396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 909375) (lf 6125057705276382412822) (lf 909375) (lf 909375))) (node (node (lf 1252047979033059334) (lf 1008923974744850460) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 136901614297269) (lf 1035953265466703944) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224362949183415074970) (lf 1130534361910591562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457321) (lf 7969822192339821985828) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 126458870415400) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 136354476015706) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 7231916385199915925512) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 136350984929291) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124066) (lf 8634040095779488186420) (lf 128655344124066) (lf 128655344124066)) (node (lf 5302214727) (lf 1130500273425743892) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 8781650055176219508748) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 1053968763756265483) (lf 2214731785) (lf 2214731785)) (node (lf 31339638464533) (lf 8486421110491804434490) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1130504672680280102) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 891797393312579610) (lf 3178761) (lf 3178761))) (node (node (lf 14563844233) (lf 136355549249564) (lf 14563844233) (lf 14563844233)) (node (lf 12819325083) (lf 8412697194487219961932) (lf 12819325083) (lf 12819325083)) (node (lf 1576312102422495310) (lf 5682263782215928414216) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3506485) (lf 7010591501604692099110) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 8412526040109193527340) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 136354878718054) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631)) (lf 3539291))) (node (node (node (lf 9740061023700435124228) (lf 136351925198906) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693858444) (lf 8634112153373526245428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 184723188547600) (lf 1103489670912180246) (lf 184723188547600) (lf 184723188547600)) (node (lf 2040053) (lf 828743699054985236) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 136349911154716) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1026943872825851962) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 1130522265537675312) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 828752495148040224) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 136351656099880) (lf 102815008792731) (lf 102815008792731)) (node (lf 1556656) (lf 8412679184486756958292) (lf 1556656) (lf 1556656)) (node (lf 123709958095064) (lf 6789077433839769534472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522875) (lf 8781478938181588418608) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436579) (lf 1008922876306948140) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286921) (lf 1103464381204840456) (lf 5973286921) (lf 5973286921)) (node (lf 199018987479138) (lf 8191020978444014092300) (lf 199018987479138) (lf 199018987479138)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 1116992775226048564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300482) (lf 1130522262853320712) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 6493992581253686394892) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1035944469373550603) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 1117004869988352054) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531270608053633044) (lf 137999849668640) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 7305739396888977145876) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12147990677) (lf 981870486714122268) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 1026938369496236104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 1103500669115629636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 7453232293481722200100) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230805) (lf 1026937269984591912) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 1035951073959657558) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542244) (lf 7305649318299359805448) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342667) (lf 7453376426261984362564) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 125351036780555) (lf 1409359877) (lf 1409359877)) (node (lf 11745468579) (lf 8412634130898297126964) (lf 11745468579) (lf 11745468579)) (node (lf 130305886822541) (lf 1130512367516958732) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913600174) (lf 7453313345080875483148) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1302663) (lf 126458870415371) (lf 1302663) (lf 1302663)) (node (lf 3691405347) (lf 1117018064128081974) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1103489671851704356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 6789149499130388987926) (lf 3162371) (lf 3162371))) (node (node (lf 14429708439) (lf 1117012564825030684) (lf 14429708439) (lf 14429708439)) (node (lf 1515701) (lf 1053968763756265544) (lf 1515701) (lf 1515701)) (node (lf 14832853197) (lf 5460866824533992112136) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 7453367401470543560740) (lf 3506477) (lf 3506477))) (node (node (lf 158331889221648) (lf 136354743484456) (lf 158331889221648) (lf 158331889221648)) (node (lf 954875284410613892) (lf 1117018066544001114) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012120989734) (lf 7305739390291907379208) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 1053941275965161483) (lf 13221798021) (lf 13221798021)) (node (lf 164929965760548) (lf 8486484157588052852788) (lf 164929965760548) (lf 164929965760548)) (node (lf 7449731143) (lf 1103489670777962516) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 6051225691885624573972) (lf 2007219) (lf 2007219))) (node (node (lf 270353) (lf 131957099675659) (lf 270353) (lf 270353)) (node (lf 1387137825643986964) (lf 1008922877246472250) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449))) (node (node (lf 118757323341960) (lf 123156845396008) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576148527) (lf 1026943874033811532) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162959) (lf 6493920521460625080328) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 7969822193439333613606) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 1008906383632285740) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 8634112179761805312100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 5534689831825006821388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 9731907717) (lf 15032975367) (lf 9731907717) (lf 9731907717)) (node (lf 7449485359) (lf 136355549446196) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1130525562327777302) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 999880487445200916) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 8633850931400998748188) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 136354475753530) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1130507972423172152) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 882796790993436704) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 136351924568104) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 1080983771564163156) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7969903263730184568880) (lf 3309887) (lf 3309887))) (node (node (lf 810742502000967812) (lf 1008926174841880620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829040083011) (lf 1103472077786349576) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726115) (lf 7305586270103599759372) (lf 15906726115) (lf 15906726115)) (lf 3539307)))) (node (node (node (node (lf 1204357) (lf 16644104203) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 918833285130944564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 1103463281961631756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960495) (lf 7453223273088327909388) (lf 7449960495) (lf 7449960495))) (node (node (lf 918828891648401540) (lf 123159664713814) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 8634040096878999814198) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 134703462531104) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 7305793440084505690132) (lf 2056429) (lf 2056429))) (node (node (lf 14295670933) (lf 7896125283639350624284) (lf 14295670933) (lf 14295670933)) (node (lf 1515577) (lf 136353803845704) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1130514570432561222) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326241) (lf 6789194542823244169252) (lf 3326241) (lf 3326241))) (node (node (lf 120956816408724) (lf 131955757334568) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926090784102505085681668) (lf 1117018066275565654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789637) (lf 8781388844198808289288) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 7969903274725300846660) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 16643325963) (lf 2483134469) (lf 2483134469)) (node (lf 15772115117) (lf 8043735278220454035508) (lf 15772115117) (lf 15772115117)) (node (lf 1062970472097464460) (lf 1130534357749841932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107185) (lf 7305793435686459179020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695903) (lf 16644833287) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 963872580610621498) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1103500666968145956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 7305739397988488773654) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 131956428996636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 136355146186824) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 6051162634893771505672) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 7969885242734605287460) (lf 3244337) (lf 3244337))) (node (node (lf 158331889221648) (lf 136355146186792) (lf 158331889221648) (lf 158331889221648)) (node (lf 1026937276964839556) (lf 1117021365078933594) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 7231979435594699227144) (lf 16577847527) (lf 16577847527)) (lf 3178841))) (node (node (node (lf 319495) (lf 136351521865739) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 1026943872423198772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 1130488178931875862) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7231817312605183361044) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 774704900767809564) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319140) (lf 8043744288718243676218) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 1130525563401519142) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 8191102050933888303130) (lf 3244301) (lf 3244301))) (node (node (lf 118759605043336) (lf 981883680853491752) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819325103) (lf 136354475901004) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708973774) (lf 7305577260705321746440) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227961) (lf 7305793449980110340134) (lf 3227961) (lf 3227961))) (node (node (lf 55528357437477) (lf 963864884029227052) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 136355549839460) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 6124985642184786214924) (lf 16712081637) (lf 16712081637)) (lf 3457381))) (node (node (node (lf 614411) (lf 128649974579211) (lf 614411) (lf 614411)) (node (lf 1450159) (lf 1116994974383554614) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 1130493676758532122) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 6789140490831622602772) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 8412526031313100505116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1117021362931449914) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 1130514569493037112) (lf 15101272279) (lf 15101272279)) (node (lf 3293463) (lf 891809487940616224) (lf 3293463) (lf 3293463))) (node (node (lf 981871590655615122) (lf 15032975400) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13624713411) (lf 1053965472334954580) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 6789095448238279049224) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 8191237175415384080440) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113556504708) (lf 1035951071141085228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 7231817308207136849932) (lf 16040943819) (lf 16040943819)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 8634103141776224976940) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 1103489669972656136) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 738667307118886924) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 1026932871938015243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564847) (lf 1035927976699035702) (lf 1564847) (lf 1564847)) (node (lf 14698569875) (lf 1103490770692259866) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 6494001592850987663380) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 1008906382558543900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 1035940071326974024) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 1130512370872401982) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 891820483057057824) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 16643588136) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1117019165652992084) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 828737101985218568) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 8781541992974418231352) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 136349911056395) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1035926877187407924) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 1103472078054785036) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 7305658327697637818380) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385031) (lf 123159933149274) (lf 385031) (lf 385031)) (node (lf 132503030833297) (lf 1080983769550897206) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 1130494776941264932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 137455329968348) (lf 6051225692985136201750) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1252030384766599174) (lf 1008922875233206300) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 171527639564328) (lf 128657893703752) (lf 171527639564328) (lf 171527639564328)) (node (lf 9224371956933029675210) (lf 1103512763877933126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 7231952429390097743908) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 131956025802792) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1035951074228093018) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 7453232278088559411208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260753))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 11074084997) (lf 11074084997)) (node (lf 128654538801314) (lf 8043744285419708792884) (lf 128654538801314) (lf 128654538801314)) (node (lf 647239) (lf 1130493676355878932) (lf 647239) (lf 647239)) (node (lf 811059) (lf 8191246158425383026700) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 131956696973323) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 136351924682810) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1103478676869480486) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 747682203089240090) (lf 3350935) (lf 3350935))) (node (node (lf 14563860617) (lf 8634112140179386712092) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629402) (lf 8412679180088710447180) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 6789194543922755797030) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 136354744500324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 8781532959386884407304) (lf 15503777959) (lf 15503777959)) (lf 3440987))) (node (node (node (lf 1630343) (lf 136351656763446) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8486529193584326639668) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513252360850833424) (lf 1130500273559961622) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1859763) (lf 8781343814799604269076) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 123155771621404) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 8486484160886587736122) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 1130512369932877872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 8191246166121964421146) (lf 3211535) (lf 3211535))) (node (node (lf 10404224881745549475850) (lf 100060390408232) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12819308721) (lf 1117021364139409484) (lf 12819308721) (lf 12819308721)) (node (lf 1004422578034032798) (lf 6051207670890045292552) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440955) (lf 7969903258232626429990) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 8412634126500250615852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1130480481410842632) (lf 5973286981) (lf 5973286981)) (node (lf 16644964580) (lf 7305577262904345001996) (lf 16644964580) (lf 16644964580)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 136355549380652) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509461699) (lf 1103492968507588616) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177901) (lf 891789696731185164) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 136353133158476) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 7896125297933001785398) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1130534358689366042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1117028512710705334) (lf 7453232284685629177876) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295408787) (lf 1116994972638724124) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 1026937269984591944) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 1130534361105285182) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 6789149506826970382372) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 131955086164008) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 8412697199984778100822) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 6493992579054663139336) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 7305793463174249873470) (lf 3457353) (lf 3457353)))) (node (node (node (lf 873787397950718084) (lf 9060286504) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 7822338320538517733428) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793849485) (lf 1130507969470382092) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317913796814) (lf 7453277316283856453644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1302673) (lf 125359359058020) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 1053965470321688630) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130504672546062372) (lf 1761367) (lf 1761367)) (node (lf 778303) (lf 6493992586751244533782) (lf 778303) (lf 778303))) (node (node (lf 10256777044238822162438) (lf 8412679153700431380508) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515703) (lf 1053967664244621384) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 1130525566756962392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375405) (lf 8191183121224739258404) (lf 3375405) (lf 3375405))) (node (node (lf 14966841503) (lf 128657893703720) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 8486529214475047567450) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219142) (lf 7305703361494888349704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 123157383012404) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1117010367412355124) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1130504671472320532) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 6051207677487115059220) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 131956831207435) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869924) (lf 8633995063081749282874) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441649815) (lf 1130507971215212582) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 972862187813208090) (lf 3211529) (lf 3211529))) (node (node (lf 14564139157) (lf 94562832187432) (lf 14564139157) (lf 14564139157)) (node (lf 12550824091) (lf 8486484170782192386124) (lf 12550824091) (lf 12550824091)) (node (lf 123710025195735) (lf 666607513789169672) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522869) (lf 7231952430489609371686) (lf 3522869) (lf 3522869))) (node (node (lf 1368227) (lf 8486313016404165951532) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 131957100642410) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 8781541966586139164680) (lf 135805726941383) (lf 135805726941383)) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 136351924568075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1117019163505508404) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1103490770423824406) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 882786895388737556) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1035951072080609338) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549287205854937160) (lf 1103503966308384816) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3326223) (lf 891802890870751264) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 102259413696552) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752191664) (lf 1117010369559838804) (lf 12752191664) (lf 12752191664)) (node (lf 15101313244) (lf 7231799291609604079624) (lf 15101313244) (lf 15101313244)) (node (lf 3162431) (lf 7305766433879904206896) (lf 3162431) (lf 3162431))) (node (node (lf 125906229502117) (lf 1117009267363840044) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460469257547055112) (lf 1130485978969063432) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 199018987479114) (lf 8781316788803793485836) (lf 199018987479114) (lf 199018987479114)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1008908583192444980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576194228418) (lf 1103503963624030216) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8855504637150434525356) (lf 6789140486433576091660) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552966797) (lf 131955623100427) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369121227842879504) (lf 1008922876978036790) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522401300) (lf 138000520839200) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056427) (lf 8191183112428646236180) (lf 2056427) (lf 2056427))) (node (node (lf 14295474325) (lf 123155771883548) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 1035945568885194824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 1130525565414785092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 7969741127546529169444) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 131955623100456) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 1053965472469172310) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 7453223270889304653832) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 7969885260326791331908) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483101701) (lf 126450682626059) (lf 2483101701) (lf 2483101701)) (node (lf 12550791341) (lf 8486421107193269551156) (lf 12550791341) (lf 12550791341)) (node (lf 1062970472097464516) (lf 1130514566540247052) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317645164718) (lf 8191183108030599725068) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 128657893703691) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 1117019163639726134) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 1103490771363348516) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 1026943870812586012) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 131956831207496) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 5534653800828964536328) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 8191237164420267802660) (lf 3522861) (lf 3522861))) (node (node (lf 19327623196) (lf 131956831207464) (lf 19327623196) (lf 19327623196)) (node (lf 1026932878448541828) (lf 1080990369036681306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911075) (lf 7453313342881852227592) (lf 16040911075) (lf 16040911075)) (lf 3408215))) (node (node (node (lf 1105927) (lf 131953475354635) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 8634058110177997701172) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 1103490770289606676) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 6125012668180596998164) (lf 2056439) (lf 2056439))) (node (node (lf 401425) (lf 136355146186763) (lf 401425) (lf 401425)) (node (lf 1387139475112755220) (lf 8634031091878768312378) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068487) (lf 1130514568285077542) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 7969732114849716273178) (lf 3326217) (lf 3326217))) (node (node (lf 118759605059732) (lf 136350984929320) (lf 118759605059732) (lf 118759605059732)) (node (lf 4228341815) (lf 1035951073288568908) (lf 4228341815) (lf 4228341815)) (node (lf 123710025162911) (lf 6789068426640514777096) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473719) (lf 8191183122324250886182) (lf 3473719) (lf 3473719))) (node (node (lf 1859747) (lf 1116992774689177644) (lf 1859747) (lf 1859747)) (node (lf 1035945575865442438) (lf 1117019166726733924) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175128805) (lf 5682263784414951669772) (lf 16175128805) (lf 16175128805)) (lf 3514795))) (node (node (node (lf 79174032212100) (lf 15033491528) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 837769591081353270) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 1071938082556870676) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 1116987276057215004) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1117018064396517434) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762043093) (lf 1103489673193881656) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 891803990382395424) (lf 3211543) (lf 3211543))) (node (node (lf 120409073901723) (lf 112155286896680) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 1117012568583127124) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 693629111553441800) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 8412697176895033917484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726091) (lf 6051225687487578062860) (lf 15906726091) (lf 15906726091)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 123155772399644) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 954862082686779444) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 8191093036038052151308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828892453732493) (lf 123159664312331) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849709) (lf 1117010367546572854) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237781) (lf 138002265882656) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 8191237155624174780436) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 1008918477186629660) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 123159932780616) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066955) (lf 1103500669249847366) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 7305703376888051138596) (lf 3195173) (lf 3195173))) (node (node (lf 120956816408716) (lf 136353803845672) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681079912863791333380) (lf 1117019165787209814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789605) (lf 6494001586253917896712) (lf 15369789605) (lf 15369789605)) (node (lf 3539277) (lf 8191264204709729747014) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630618117) (lf 810742494416699403) (lf 4630618117) (lf 4630618117)) (node (lf 12550791331) (lf 1008922876843819060) (lf 12550791331) (lf 12550791331)) (node (lf 8707854107422429315212) (lf 1130485979774369812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 7969876222341210996748) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695919) (lf 16644833415) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 123157785149498) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1103503965503078436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 8191183113528157863958) (lf 3252619) (lf 3252619))) (node (node (lf 10134659209) (lf 136354475507740) (lf 10134659209) (lf 10134659209)) (node (lf 172627486793778) (lf 16644964424) (lf 172627486793778) (lf 172627486793778)) (node (lf 14832804045) (lf 6124949611188743929864) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 8191246171619522560036) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 16644964392) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 136355549757530) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047)) (lf 3211609))) (node (node (node (lf 581639) (lf 963870384875814966) (lf 581639) (lf 581639)) (node (lf 11879686309) (lf 1035951071677956148) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 137998775877654) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 7305604288900155785236) (lf 2056419) (lf 2056419))) (node (node (lf 96766755176584) (lf 810733698323644444) (lf 96766755176584) (lf 96766755176584)) (node (lf 1098979476296319124) (lf 1008923976758116410) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 1130534359494672422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 7231952423892539605018) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 123157382332456) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 8486529206778466173004) (lf 12819325087) (lf 12819325087)) (node (lf 8265145767599913156766) (lf 7453151213295266594824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277113) (lf 7453376409769309945894) (lf 3277113) (lf 3277113))) (node (node (lf 55528894308389) (lf 1026915279751938092) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 1080992568865276006) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855972) (lf 6493920523659648335884) (lf 136355549855972) (lf 136355549855972)) (lf 3506533))) (node (node (node (lf 1155085) (lf 16106717195) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 918834384642572342) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1130494776270176282) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7231862348601457147924) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 8486313007608072929308) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 136355549495354) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 1130522266074546232) (lf 16711885015) (lf 16711885015)) (node (lf 3326231) (lf 882806686598234144) (lf 3326231) (lf 3326231))) (node (node (lf 981886983952629915) (lf 125351037042728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14161584323) (lf 131956429455444) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7231817306008113594376) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 8781532985775163473976) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682631049348) (lf 1053965469650599980) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291233317385855918090) (lf 1130500272620437512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15772442827) (lf 7305604284502109274124) (lf 15772442827) (lf 15772442827)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p41941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d486d844b2272442489b81ab210231fc64a814502822fec6248059030e427a89bd0db221244e489b51098d361a5c03d8c7f034e442289cc0d3192944de86d8c6500b64374225827501561b9435b87130376325289accd71ff63352097c05b015643b409751338e720a62898c0d7015544be167903b068144b640b8762a25702f41b2512999ae16b468e512790221b6a892c595211b192c84687d8a247013404c50eba1d61c9287fc45f21fd4486372880f0db1447e0218098a23b00cc362807104161b3400b86b70f060f1a88dc45108aa3472873c78d0d8f02ac36386ee8d8b1c8c39486b70d8a1b343c590e6a2331ba405546bf81561b9437486b70d7e1b343c390e7a1ce01c288bc0ab078e1ba488ac80b0f0d444e1328248a2231ca43e9878aa21f017402f8cd4a21b1adc37280aaa21706fc12650ff8d3243fa884d053220f0a1c882c0290499440e02e869b0d2e08240df9101850e093287fc4d90acd43f67fd8d24a1f7016c36150f980da001409350f781060a4c36d88110e7543d602d8126a1e7430483f50f1a1da02aa361c6c3015543be40586f8a1db1be4875c80b0dd11b0e36186eaa1d302ac37682970e831b143a050e780120f1a4e7c61b139d439640786f4a1c7016c01b80cd21c301b483bc0ab20ee1b3286fc28b00ca0bec10a50db8516436a383c7f90e0d436e34d869721b5437634d869720ea0a2c86dc1cf0499435e38980d50375434e0c281b2a18b42ec3895075a1a63314862907519be435c1118c1b21b301840218076a1af431483f90d704c233ca361c6c30df6049a86bccdf20fe093c34d8697050e09340149099191e01ec86b90d501a6328a86bc69b050e1a5c126802520ea110c83880c1035e34ca86ac27100ba41e2869d0c504ca41fa848d0910e4543461458316a19f00d403650cd901e1c8a865c32f06e14326093909ba1361bd2863c8110e05431683f90c105021a6c34b825f049a00a484c8cc520fe093c61e803d1946031c03c8c8f0312020c35dc6db0d76430e38a81b2a1831a7434d869704da0a1c85f5075a0fe1a7434d869701620a8c83a826d217f07241265075a0fe0a8c67990690166093c34c8697011e036420c8371183634b417d805900fa337c138822720e942f620f86990d2e3fec2168d291a320f6c85c50bb901e1e0a85cc44700be42de05586e5216b1adc859c7a108cd42c60b390afa1361c02845d08b0dd942b605590aba0ee1c4a854c69b0d3205fa853c69b214b0d941408370a147198c32b806300ca0c5c83650a18d6e1b34036509f81564276372909b8d6e1c4c0da5099834e414a84bc6fb0ff21c9a84ac12700da424e37a9091901e1b32847c7150de32044378508d902e1ffa845c20921131b1439447ed90261fb2843c0d5036542160a08370a1071ca405586c50dd9420634d869920f541fe34d907d8d2e07fe143824883ef07dc00f81fea0f703cc0c15079852602ac39c9077901e1b9283ac6990d2e035c14987390d6e1b940558445088e41ba839c04b013141c634c869708a6113c837cd291ff634b2836c69b016a02dc1b2506b89fa138a834c69b20cf02bc832c0b106c9418e03290618516417e0e38214a0b7018482d505d80ca0a2c0e38216a0b701dc0a8905981ba0dc282bc021005a07d282ac0dd0555414e34d869903054146330865707a60f5422f84e2a07740ec3b1504f83a2074c335504d826e0c5a3a3c8130e8d41263399048a09719f41e184bca0930adc16f50478d0e19b41988694a08b3f8c0175043822a41023a8c8170ea1410633682b906720b7a81fc117033940f6338847709f2150408b84a6902b205481dc8170e89200e23984908f8b200c325470d8e1a1eb640687ac8e171f1440b870aa07303e433546cb8d961f14287503786ce190c3529032a06b14f481850338d2615ca818c5070ae540be2888341205b1f2c3eb876aa0571eac814c8170f891b2625e83f70f72143c36487c6a04f12f4812c7ab0f6b205c3da50238d360d441628246a0430cec1b8501f8e1a1d264068748a03b0cec1b5501b86da406615482a10181405e31d86a6a027150c809501583ae0a241235013811a067a808c65f0ca23ed2807c287048940361428246a01714fc30883ab086d40263038535081a10da803c4ed200b11c42475003803a00ac1da500186a23ffe0e48ffd850e091a7e0c3831f813fee22c838308393fe6391880f0e713fde05780b30ac53fd622f81ad09b2157a3b7c80f0edd3fce03383d30d120f427f8c7891fdf1fe437d4fed80ce11647f5c3d31fd316e42e1866a9fcf0ae416e4fe5817200ba7f1c1cb039a19aa270c68909c2019c22c83d29fc3019c22c83d09fbf116c20e4fdd88c603027edc53b08793f6632c866509c53f5e222846a8f9f203c3e74fd58a7611027e9c5e70bc21a0c34a4fd180c23f3e06e80769f9b018403b4fcb88ce3f263c18fc7901e1e827e2c10d03d200ba7e1c2830c6d3f0622c841489cf139c32d84e09f7f1a7c2b945619822143460c455d8ac202f42ae4fbd8902120c334865305ba3eee0f981ed005d3ee630a8fb78cc2194c7dac5430d4d3ece14482489f63073c1224faf87ee17ba7d6c53b0d4d3eae334865b034a069c18a4fa987ee14527d3c81710293e4e07d817c9f2311ec23e802e9eb73e4c7c885ad1eb53e960e782850439) (q (ReplayFast.packedGroup 6 0x30fe11181a9017a02ec34b8c3f224633048b282a50c6a1ac466247738ff21dca649d123192530fe0d38c3e98a7049c0d980e1232d0fd60d383f505de314c113822319c630fe8918cb28df702ac85581ba87eb069c1b690812322308401981a918ea46640d38c6b04ee317c06680590176466c05586e710221ae4372880f0e261b3436c815f0df61a6434d806d04060fd4869818087eb420462f80bd0d321a5c01580e101da107400c8c3f18e60fd40c68084a32342040d48c752332069c635827718be033402c80bb233602ac372880f0e261b348af8c3f006a01b41118c6323222b5a8cdc079230e30828ccc6990d2e113c2298c731ff631c2629c1a70176016434c86970d360bbc8b08c9b019a01b436686cf101e204437286f50db6314c052827119c645948c3824d049e30bc0148083232f06140c04c53834e326c06681a91a1a016434c8697232e314c07181290972341c7fd8d0900fa113c0555197834e326c06681a91a1a01648af8c2f00f2465622480aaa327338c1778c66a323061484081b318bd463e34d828122cd46368778704a17f18fc3184cab8d2e1a6c85f8caaa2470724891518b883a33a23bfc80b0efd46260e481fa8f1b1ddc3c651878d2e1a6c1308248a30b18fc31a5183a24202aa8c0c04d04ca45fe0e481f4a2f31b9c0554fc7815611b47e386e4a2eb033464a4c2d830a062456b8c2ca2471a5c34d825f0495437e89c81b2a0bf016464a8c2b019a06cc019905f0e3143260e390dea0d701440e381f4a0c300cc01a8c47183e2b5c626505f80de1fe43694fcfa26e1b7267ac0e7024d1d8e032876299c3414c07681a290d71a7c34c869b003a0144026886a990709f412647558d2e1a6c54e46fb8eaa1bec034832f18834204331865702a6454418a476590261d925efc059019a432252bd0ef0e2d1bee37d8a571882320c5ef8bf0990745d43aa86fb190208c41978c8297bf052c1b846fb94ae310437d890d80c201147e746fb8eaa0b948ba8bf100b224341b1836706c2320c8518c79045e08a40668c7d18fe071c184821718ba16a42e385c11912323c22a86fb191a12e40968bd58dea203c578c71303751bee02c8af1095e04b437d87f90f120f8c1e44af1819a016434c856708b606ec645871707c60de44058787078d24363aa86630cae24341978314921b295c4868c40954b1ea43bb86e294af1d5419783710d3e03fc52b8c83154a06741668c7d0d2e2bc42838ad7188624ea578c69f033a1a5c4a58c4315af036c1339122954b03fc34f864f0cae1a5c33084a70d2a2e24082819d1295295e07f86630c9e0b7c34b8a730d321a5c52b864f0cae1a5427f8507149a15742a48c8c8d8f1b1c3d44a9d839e0a141264a7b84fe0852396c7fd0e5921ae0d181808eab1d54435835306d60cec1ab8697157128660a5836a921b05041b5486b8d2e1a6c3aa835315ae0daa3b1c27f20bd1d5634b869b0eaa29ec54e876310d62bc467a486b8d2e1d5434d8a9d143229ec3b1886b22ea2a9448681a706ca0a2c1408bd522f245fc670821f195d2f563aa8af18d2e1a6c56bc33b15f9243634b869b0d3e193c3308c41033a24340828ad7094e140c5784aa5a2a2320c1b38c81154a31f410f90db18fd2a968a883671902418463f822702962fc254ec6970d361d5453d864f0cc60cd416e82df153a45e46424a9d8d361a645ea475597be1a6c3aa9181153a069c8be4a9d850e1a6434b8aa50cae1a6c330915506ca06bc6468549153a41ac55751818d2e1d5455c86970c9e195c34a8507155d2f7e1b586970eaa0cec55c47558eaa2f7c8bc836aa2ff193c3318c7f199a454416f8762a2f341b41b890a70502069c0d58c8318ba0bac82f8c7e97bf1a6c5ef917922fb0a1c1b2517997be069c0d581af22f232325efc3350eaa45dc642812522f6338c5ef81a91a1a45e619d917897bf1a6434d818302fe1a7c014801d01da2f7c0fa517b85220db25efc26703452f668848cc88eab193c3318755066a0b725eac10d022a06023aac7550ec745d432786570d2e0c7418f8a730d2a141c53047558cf60acc8ba869722f60d043b18767102e20343a28755059e0bcc0ef820717aa2f6c5f085d717c92f5634b8bd917aa17745ef4bd98bb617645ec517b8d2e29cc33d82b322ea1a5c1a08a710ece20343aa82f3040e176c53651798d2e1a645de86570cc2151c2a48ba120d62f42376c6ed015545de642908118d545d634b9175067626f2634cc692102320a8bac697137a1a5c32786570d2a141c4d7517385620b428b8c2b1068145be02e916d8d2e1a6c8b5d10b041145a615882cea2cb1a5c34d9164a2cf069c1b251658496092401480bb20a5458e0df824aa1030694840515f8d321a6c8af51618d321a6c0198035185e314c8afc0ed032606028aec2b306ae0d022b0c56117e1456e1488370a2b3118c2b1515786f2006289ac453089e44d28aac69b0356454e17e8364a23f036488f515181da42628a7c5c10c71453605790729887310c8a68c1f030e308a8a6c18d03123102621cc4318f2062c612514b8d3645128a4c6970c72110c874514785b607d28a2c32f06c944be158912ea2870cd40fa514180ba44fe13a86b781561b9435b9132a27b0a1c34d86970492093c86a513b90161c9289cc717226f202c36850cf80ba089c8675109a1ba) (ReplayFast.packedGroup 6 0x117420e519580b21a5c68e8cd719761184068844904ee088c31c85a908ad4646229850d00f61a6434b918b08ba106420e841f005a464485cc07b01a20f8c85c51918d2e1a6c137824ca317016434b869b193e03343aa8289049a0f8c66b81c904ee32ec8b6c0ab044600dc8b5c6e9226e01c28afcd33097231da8a6c00900dd1bbe37780aa98e731d42868c72a0df1a6434b906ea2371a6434b8d071a1a3fec2868d08a213016409441b18eaa06c287ec1890365428625780e70251420e89b87a48d7f016435f5071806e08b40364cf5a23634a42268d2c84071b44405873d053106c60d881ab06da43e41014ca3a1421b9264dc5bf19cd317e87c8c80984b0f8c23648e58312239a101c1b10356080c1fac3f504f209ec66743f599be09dc687420381a2080c1fa80bb00b21a5c34d88e519be323c699907100f602ac372880f0d9a09340e48c3f1989239606882030d56239466e4c21a1fa34aa472c3f5191a01ec05e80bb016a016434c86970d36093401681bf039210746608d2b0446114422b85a90b5a0f4c6924729987e30a2370c3e308cd06c60d883f518ba080c63a80bd0d321a5c34d80bb049a00b420e8c730a1a31940e48c6304461a7c2b789a088af420c1054203836206b46328203044e088c8c88c66840706c40d68c6523360fd462e807b035e31ac13b8c5f019a02f405d80590d321a5c22b820b0b5245ec31c8c6718ee16b46388ffb18e6114405586e5101e1b641014457835e0db40d887290fa61b84101c3f5035a317403d8c5f019a02ec34b869b0492461c127915f184106c605d81b10406115c47280c5184a325a472c2ef11ca45b264bc35306d91bd637a820e91cb088c1138c93192d204e8918cae88af06c422b8c9a8deb3fe414c4457817606c44098ca1040602f434b88e508ae09c413c8c97194641fc152863488af0fd463c807b017a02ec02c86970d361bd41758c9906ce325c0678457194618e42d482990e7a202c392910b0415115e64b845722812396114822719320d9c64b4813835e326a400c8131002192a37ac05922d61ca43e986fd19e9080e64a81b187ea02f405d869f0d321a5c34d81b1035e080c63f8cdd0dea0d9c666824d230e448c0168c2b033e329c20e8189045e335c28688e4a1f302f405d869723091bd60d881af040602f405d869719920dc4884863919ba049434f86570cc216fc2b78cd509d212e41f18b12840706bc06683f5017a016434c86970dea43e48a6919d0e2e1c6440587f90d7a1b44375873f232a01b4113820504063204678807b01ce02ac00c844f06e6462a8cac0cd00b2000c8cc8227040a46546785199817632ac0669198a33b03340dd519984e20a628a6c0cd218543e637a82eb019a0d9c8918caf218730fc858c6d110162a9e38b81ba8deb0fd48cc86f521f2467237ad199019a01640738cf517be1bd40c28189101e1b3461f90c306ce2a9a61fc059044600dc0364aa7954e448c6144aa795ae30fc1148cae836303341fa8059216245348cc8aa7190a338c0738cf517be1bd40c28189101e06c461786cd00de2b5c01b8cb2954f02ec34b869b0492453485880cd04ee42541119199024a198c32b831b07ea2a9c8cecc81224631f2553c27700b21a640738cf517be1be4405877106da0a941ac8163154d453685883f5019a02ec63f8ccf01ce467c5ef914d185542c61fa80cd0176467463f8ccf233e30ac858914d830a061c624914d049e01648c382651992329c139822d006e0a4c03691a1a26e1cf2858d19f18560fd463f80cd01761a5c34d81b321621c641aa87f90e7e093412491870392093c6648ca7045a0a4a8cfc3f518fe01ec06680bb0d2e1a6c0c481b30e321fe436f8249049e00cc04150b181ce01ec858519d87ea02ec34f919d033e461c1b6519d87ea0bbc642807b2336033409280af00b206c48ce8031006600dc01c8c2f1966340c04c809b15ae093c21691931a12089c138844520f141de83b8072a33b0fd464280e700f6033405e80b500b21a6434b806f0d9a203c35a86f5003204a41b984af083a34241bc83d11a0d466e05d86970d36442a0d8c12507ea06c41f183ed2336341c2638d0aa33702f405a83e307d2341c681837b07a1465e0a78572a2bf00cc8af50f9819a0fd405e80bb00b21a5c11181c1212a43e413c87d3191e1ca48cb5199819a089c1389094a32f08348bac5a90c71457e0c48082a26b448c66250c3817632aa61fc0cd0176016484a806d04e200dc8c38caa87eb30fc0d483f50eaa337261fc3f5034e02f405d80590d321a5c34d875522ea333c64a8c3f226a4594126824f005200b40e48181083a329c0c28cd700fa430c40886db010630ac8c38cc904e608b483c5135806600d4615915f189130fe34c869722690fd60d481a7210202ec02c83f5187e317c6358c75019a09dc8cc8c53233602ac374880b0e4a45ac1119191a246318a629c1a706d930fe61f8c53019a035c64b4c53987e02ec6298227044632aa629c3f518a645b613b9094a2d702ec8b6509580b243e43e987290412004c0039094987f0fd405d80590d2e1a6c61f8c5304ee464487c87d30e5245aa87cc0590daa1bf487c5191817603340628c25a30e3092875c45720e142ae875820e98a70fd40d380590d321a6c8b08c9b019a01b436686d1101e202c37a871718a5))) (q (ReplayFast.packedGroup 6 0x82c2d49050a22701648c9812d18cd42f6372880f0e721b3434b869b19ce089c85e824f0496072461f8cb8a17b09ec14a4c2983621a7c34c86970d3609241278c290dca203c39c827b19ce089c149507184f601ec02c80ab0dd2202c39286e5101e1b341df83f319ae44a467482270416001c03643f380f6016405586e910161e1c0d8869906f20fcc6649071017e159c25790bca0e31b9440786cd00b21a5c34d824d039241c465343f380b202ac374880b0f0e444a0b0c07b00b202ac0b281b10d2e1a6c13e912321160924126824f037e05848c383f31a39461e34f86991853117c2b38ca30ac50fce37388110d721b9440786d900f6016465c8c35006e0fca0b0c07b00b202ac37388110d721b9440786d9185200dc8a78cd718560de40b0514f80b216b4111845698531b9c40886b90dca203c36c807b00b232ec6148379006605860b08082a22716b48514cc582ca34cc69684450eaa337c1a983f500f606c402c869901561b94374880f10161b343c3913519e6089c6628d2921fe117c63b856701ce0bbc257812e998b0de41f181b100b21a6434b869b078a01c42578033006e159c61e8cc5017e444a89ac6e5101e1b343aa8cdf187e44d2699c69708c634cc875c28d229d34ce2318d3322ae43ac8a0916ca30b0bbc84a516d888e111468e515784e609dc66450eb9a66118c03d80590d2e02ac374880b0f0e1c948759157223645ae1449174a2af118c8a0c697051216fc31c511b80b21a5c34d8cd519ce0a241268227037e082a875c6990362118c2b384af00b2462c1bc90bd87c60f12699c46319831a5c14191849947131c2b948e381ce0bbc097416582ca238c69986970d32328c7fd8d2508aa01ec3aa8cdd04f216b40688cc11a1a1d5466e90eb0d2e1a647fd8d25217a1afc1138cf0a1d71a5c34c8ffb07c6349285ec6970d323fec692827d07c62382651c0d11945422e13e9186994705944718d331a5611446518d0d198301ec0d880590d2e1a6c3aa828719ba09341b28279037e07241728cc10446422a651c16511c61ab469943f39a26020c1f9816182c20062639c05901561b9440787a1184923968c8841c91c71d540b28ca31a1e238c875807b0d321a5c47280bf04de0a1c13e841d2236333c671837d0b5a033c1138c731a0523960b28ca31a1e238c0af869f0d2e1a6c068824d039242f41fa827504f233246538367230e3334615856f033e325411788e4a17b1a6434b869b049a00b420d841f21d601ec02c90b981561b9440787a108d5343e86e8d0e99471d5465180bf04de09f406881650d2e1a644718ffb083a0df4875807b00b202ac372880f0d9a1ac468bc05919be34a46798d19044e00e41ef8070994703443aa816506a60fd447190eb00f6016405586e5101e1b643588ca29a2700cc0434ca380f61a6434b869b04920934127802d0392106c662841f217a00dc0438c3c91c705942868d2d21d601ec06888e319463424145828119ae33a4113914091c703444714ca38a1a1ac469648e382ca143469690eb00f6016434b869b0eaa093466b81c904f232ec0558223006e328a0b2c6990d2e05944718ffb08ba106420e8d25083e0dcc1be8d1700720f7c03d805901a2111c689826f05060a346788cdd044e3402689c44701a21a5c31c85a908d23f2485a48e382ca34ac03d805901a21114471826f05060a3467886b719b9238e0b28d2b088a238c68950a3888a01641bc90a2a16b0164851c3e3078d344e34b863502ca034403d81b100b21a6c3aa8249049a337412780250392030466082a7044633c4138907891c7059469584611a4a0de41f18d131a1a1a6c068807b00b21a5c3aa824d19ba06fc0e48cc1044600dc03886cd101e1ad400c816111c5344e0b284611a4a0f8c22280d1194301ec470c0590d2e1a6c3aa824d19ba072413b916d198105960b2828d050609bc05f850d00f61a6434b88e11ff6106420e841f06fa3282680d16b0155328603d805901a2112485c80ab1a261b941f490b498e70f7c35f48e180b233a466b80d119410596639816511c1327e80c836721452386286807b0d2e238431a91990d2e1a6c68480d108921d541248cd7054a33a461bc2272279238603d815f0d3e1a5c34d844308ba34240688755049a335c0e48cbb044644f46749187186e327c0cf818911c1328622486b7844e1ada639c50d00f6466434b869b08921d54126918b037e07248ca416582c605946808c7319420a3c8ab8d0c994331d40d8869b22ae34341b282e517be32828c8c027018131ce8cc91910a1a34040b2816303621a6c6398d09051e0d941728bdf193d468e01290d5816e0932680c16502c606c434d806321aa455c686828f22aa0d941848cdd1a0208a40d8828f0d2e034447191a31a55238e22283f100f6057c34f869d227a33c48c38c3b087a067c21188e2a2af01ec34b869b0eaa0a248cc824d19ba34ac0df81c904ee3304111803700b21a5c068844508ae02ac2d486e70c72204423086b922ae34928d1c45d018218d48cfc2a906e143568c8850d02c6112486a508ba11602aa86ad19921a9466e06d8370a1ab01ec0af869f0d2e1a6c68482870eaa09248aa80d119ae093c67e822921aa33a48c382a5033e23aa8c8c50d00f61a5c34d91910eaa0a2412681bf039246548ccc69b0d2e0a24126802d0d32) (q (ReplayFast.packedGroup 6 0x30b40d948e1a15602aa394c2e708c61a7c2b7846106ce058434c872919aa238467d472987c60b9c34f84630ade195c331869b050206c41b38365062e058402c86990e52337464a81bb026e1c5c5c6880b09621b4466c806f028600d4624472985ce1a7c231856f08ba0a041b381610d321afc3948cfd11c308a44d0472986f2428c0b0807b0f061e1440788110d9a1e4c1fd84232246422c39446bf8d2e42fa173c8e10d7e333c173807b0362016434c8c3b0ace330425783f51f920f8c1f986e09877058403d845f08c6116c6838d0f1a1216b41bc9061214530d640887928d7f1afc470c443088e112c2228cc120dd1afe17381b10d3e1a6435f85670ac633041fa8ca311c1308613e80c091c31a640d88567095e330403d805901561ba440587870dc21b9440787a10d2e33544718c71099634841f68467083e457c20c8d1c8dc301641f18d2c8d7f0b9c03d805908be118c22d83f501561b9440787a10d7e335466b914f0dc11afe03d805901561b9c40887930dca203c36c845b08be02fc0b086970d361afc1f18c351a391afe03d805901561b9c40887930dca203c366846308be116c0b086bf1a3a457c65c83fa8d7f01ec02c80ab0dd2202c3c391350b5a448c35f90a3044632ea173c16100f6016434c869711c2328440982e7199e341c0338ffb1a1233041fa80ab0dca1b9c374880f1022202c36687030f261be46318373002a340c1f683d11a1612bc267812918d5204e34c86970892111461042e79942238466083f5232a46a434b86991ff601ec02c80ab198a0fb461d806700f6016405586e910161c941b9801707a60f442d484af0422115c471913505ce088c35888131a5e052463a4cc5998a1a5c34c8ffb18771b9c408879302c201ec61d9134a34b016405586e5101e1b34038800708ad462e34b869b049234ae15380c0994323846508d0d1a0e11843558d0e9a071a5c34c8ffb1a12058403d80590d3e1a741b98009002a0ddc03881691a06088c0c28cb30b4a015456b843d076d328622188e102c201ec02c86990d2e462c1fa80ab0dce20443c991951ff644d46508c3b8d6234ac1fd908b084630ea650c8e100b205848c5844300f60fd40559135232a06c437388110e0646a465083ed0dd2202c39280b906e6005400b816b234a12bc1ea85a906ae08428d2c44311c61ac463a8d2f099e46928d4ccdd0d62337a650d1350d62110c05f8ca0998b1b9440786cd1989465669286b11a51462e22180bf00f61a5c34d845d08c2347466a827701561b94373880f10221b643c98c35a2be0fec004908b049230d41278086a2bf108c8458c349973016400480710446448c65c48e191c233041fa844718e5453e211908b185544a6223846c9a5b0efc1e283c906e60de457c91291a5923861f1844700f60164470914f07ea3f1a8a7c0bf088e058403d869708ba34241bc9061217e428a830c78510221e4c631c3fb084630be8458c2e91c30f8c223829100f601648c583f501561b9440786cd235212bc47080b902be06c402c869f0cc6195c8ca813d06260504037819d006e4182470c07b017e1a5c34d915f11c2448c12684b918c606fc8a78c64a3531ba440587870dca203c36683e3088e059602c8164a3171174223816100f6016434f86990d3a15bc8d480ab04ee462c845843d1856108c5a551a988ba02fc22386970dd2202c3c39191216a42fe2d490bea34f0cbc18951a58172198c32b9195027a05241895195817e1a5c34d9104a32301ec1bc918a82c303440b050ed8d32158c2b3869f0cc6195c34d828106ca15cc1b384cb062d3f2668390ff18d6039c64dc0ab21da04a237ac1b100b21a5c34d828f06ca18e417285a90b7e326c66a82270de9059603780090789058634c8165036205842b185670d3e30a627e857295f31a6434b841c87e73f2423641619852059432f86570d3a1a5c22f84631a1e0fcc683816119ce190c86d8cd50baa089c36dc9b70c3626ea0b0c75502ca117c1f98c2908c6343c22d844302c233521f9c75502ca118c36d8c291a1e116c22180bf0d2e1a6c124824f159a01ec02c83f319d2335c567c22720f12b3613a827919911b6e3aa8c2902ca118c687845b08be02fc32f86570baa1b6c56791950d3e1a7403f8423087a2b32567c6970d3644a412482a515f12b3634b869b159e186c56646db888601ec0b191910db646568458c2902ca118c687845b088605846155191985205942318d0f08b6110c66b816184f2058236dc0330846021436d88110f461b82614c0d118514536032827f018143ae34b844b21d641ba85ec3e908cd41c634c8697083a0df401384190d3a09fc06080db1fa9345e34b90ea91c701ec4714cc580b24532639c07b18e530a60b2807b18520fc46629199088e112c8374cd19f9e021a662c6990362116c2b384af0d2e10741be8373005a3fec1a980590d361d548cc824d07ea09f405586e50dd2203c40586cd0f0e345c66290bd19a9331602c83c507960f7c2d68cd0985333142258755198a09ec0b2816120e2059413d807b00b202ac374880b0df230a4850c1b100b21a6466a90ff08be31948508566985309ec02c80ab0dd2202c37c86e5101e1ce41a981b10d321a5c34d8c29016e02fc2b384af217a43fc2639113044e46441259193849e0a4a8c8c6e910161c9402c802d037e) (ReplayFast.packedGroup 6 0x1cc0c1802b083a02fc35b407385ce01cc34b86991ff60fd40b0865f0cae31fc6448c81044e466486e85d508aa16b441b913c80e71a5c34c8ffb07ea05840d880590cc6195c34d828106ca0d9c1728317024a42046348c7f191208a41f180730d9a203c391916f04f2466464742e78eaa0344173461da31e0d9c18b42e783621a6434b869b0c3a09bc17383f5014a05846458c7f04e23204891908b20fe31f4611824f006e30fc2118cd08c3b0fd40d886990d2e1a6c30e910703051ade34c869b0362060c01486970499187630e81611902322c63f8445044e0584645807d227a0fd230ec3f502c206c402c86630cae1a6c140836506ce0b9418b8125210231a46458c7f00fa1ca447080aa87eb0db41fa827d0dc10fd63aa83f50c3a1b9c0d886f502c206c46448c8f230e1ada1fac6e70d321a5c34d83f5083a00b464143f58c3a0fd437381b10df21bd613e86f48df303441df8cf502c2323c63f8c8b0b5a0a6a37ac69f0d321a6c37c46e78eaa1b9c30e83f5017e06c434c86970d360b9c0688443017e058402c86990d2e1a6c6448ffb1916448c845824900fa31f4611824f015600dc2119121010d1b9e05f861d03621a6434b869b05ce1d540b08c8f04f60f8c068844318fe16b40b080592246422c63e8c230446447235bc6b1191918760b081b10d3e1a6434d828301a2187464290a90306008c07686f502c245dc642916100b2110c22e846308c234246868d0706f21b9a30eccc10c3a118414186b68c3b1d5422e82830c3a0a0c0d886990d2e1a6c173816108860344141869718fe09dc85f829a8df342a40c1802301da1bd606080db03451b9e1f184b900de0f14372d0bb0d991b860b081b10d321a5c34d82e719091ade0b081b10d321a5c34d82e7191118760b081b10d321a5c34d8c8b05cf44140c1429b80b201f487390a282c3034417386990d2e058422180a9088e112c222881320de43ac37a829b1ff634cc684429b8896111c222906f233234720b0c2e702c21a6434e861d0c860a6c86d86b7134e08c41138bd919991ade173861d0536436c368807b00b2332405581b100b21a5c34d86e910161c94143824d06ca32ac0df82e50446082214dc7550c3a0fd435b82e70d3a190c0b0807b00b21a5c34d829b1a1e333c3c182270b5241e422b824f22c50a6e30e83f500f6016405586e910161be4372880f0e721adc14d86e10d620a6411390a119b91b8630e83f500f6016405586e5101e1b340b0829b05ce1a7432186b70dc2019c566906f19be089c373807107da0fa46988d1906f60f4425784cf11c631da373c07b00b202ac37388110f261c0c0b080310012001401983fb02d21e1c61e841f030a093c0504acd8eaa1a5c30e86b707ea02fc03d80590d362b34667822720f2093c1244acd82c20a6c30e82e70d3a190c370845f017e1a5c34d8249049e46a43c3c07b00b22b3a370c65f0cae1b8469446b785ce187414d807b00b2338c6738cf304f61d540558cc90dd2202c37c86b7189206c434c856709b212bc88946b785ce117c624461d85361adc3aa82e70c3a1e1c37a8271228233523c3c07b08c230dc66a46b785361adc68b846308c230b235bc29b0f0e1adc56691411a0d313640087e4959b0b9c03d805905361e1c13980ab0dd2202c39286b70d2e0a248a086390b52446a35bc07b00b2118466a8d0704ee1ada3c3c2e70c3b339c230914085370b9c0b0865f0cae1a741df861d0c860a6c86d90750dc317543c1429b8eaa0b9c30e829b02c201ec02c83f501560efc32b865f0baa1a7432183e303621a6437286e9101e202c36687870dc212bc2b38c4d0f0601645668cde989b338c6798c498d6233c230ec29b07c6058434c86970c3a0a3c31a86390bb62c8230ec29b1a2e1872566c22700e518761738acd0c3a455c1388cce8c3b0a6c03d80590d2e02ac8cc828922ea1872566c2e71892338a14dc75505351e0e34c86971776186c5db429b85ce0a6c63986d187ea2b3483a429b88c60b9c03d8c6305363374678827118e10a6e34d80bf18c611741f182e700f6016434b824d049206fc0e4824f18e21e0c1388ca7006e08b403886d110161cf414d4783817e0b9c03d8059199233a46558379006e088c03886cd101e1e0c35a83c5003212e425880e518ce33b40a18c4c98e31a5c05f869b0492093c22e805901561ba440587870e4a31c48a490790b52089c8518cd698e306c405f869b06ca0b946648cab0446440a631c0bf07c60b9c03d80590d2e1a6c12681c91892333c6718cb304e2089c01b8d0098930f8c173807b00b2455c7e34c3b815630d437342e78eaa0b9a616cd070d5e3492615c05900e51876374880b0f0e428c85a91911a110b9e0d882e70c3a2386221844721da204a30ec61d05ce06c40b0869f0d3243b42b78c9f17551ca637286e9101e202c366872500b230b230ec8e105ce1ca486e86570cc61a6c14081b106ce0d9418b816100f6016434f86990d2e30ac66a8c9521fe15bc5d481bb0c3a42b2616c22900da001c1044c2b84f201ec02c80ab0dd2202c3928c2b03620a0434d836505ca0d9c02c8c99045208240e08c92985701ec02c82790df5238639483e305ce43744708c95211630ac0c4905e91c306c417382810d360d94172836700f6016413c85ad0156238437282290446203c64c8caf0e26)))) (q (q (ReplayFast.packedGroup 6 0xf1a63ac5a507711eee3dd880498e7437c0374c718d76020a635c719036931a61bd83b898cf00d45ec4c658e3206ea631c6d50e820a4a62fc38106fe19aa135c04d04d610d404e4c5d80da424c61b4c49886a1a9a61ed193013120463a887448633032401e825110210c46188865d0631205e88883c6902301e487b41b180f206c222bc05d08ad203e0338fea8537113414d46c580be1b12270c4e109c520361c18fec901704647e2480981a242f2403c44908d91ff613982988ff7019c82847f98d36400203bc06700ed1fde22390b48fe301e4689456180e615823f3c051228d01c602c807080db0164036406f80b201ba0b3c07b02cd082602e8208810f01e4043416980f605a20b5c07b02d50f1e02f83c6810701e404143fd80fa0ff21e2c05f07890f2e02f83ca8793017c1e4420d80ba0832108c05d0421082e02e820a841f0174107412980b604a2095c05b025504b602d812c87f701f41fd43ff80fa0ffa042c0790109022603c8088880301f420047c5901a1f123edc80d0fcd1ee640687b88faf20343ed46bd90161af23e0c80b0f811d76405875c8de7202c37946b5901e1ad23c8c80f0fed1de640787908edb1de43b6474f8ef21d3a39bc7790e6d1c463bc87108f971f5c3e547bb8fae1eea3d8c7d70f611e763eb879c8e1f1f5c38747eb8ffa1fc23f4c7fd0fd11e6e3fe879a8f1f1ff43c747dd8ffa1f72360c8170d811f8e40b87ea8fab205c3f147778eee1f523d4c7770f511e063bb87808fa71f4c3fd47618fa61d82390c7d30e411f463fc87d08f871fe43e1475f8ff21d7a38cc7f90e311ae640886b88efb20443be471f90221c7a325c8090c952016403864a8fff201432546c18ffe192a00cc6c100311af635e80188d731ae400c46b58d6a00625ecc0cd00b22f6261bc0e721e929ee0328a7a85c319cc170421580ca085210ec065043908660328218842f019410b421b80ca086a1a8c69b06a1129e33884a68a531a64294452b8d3214aa296c6990a59149e34c852687a7019c1e9413d80c604f22d3c66f0b4d12b633884ac895319c425444a58ce21292255c6710955180634b860085bf19cc16f42e38ce60b8a16ec67305b91a5633686948a5f1a6429743d580ce0f521ebc06707ad0f4603383d085cf0fc41734c2f8ce63f9a616c3831fc1308e0328fa4983701cc60d4c1980e6306260ac073182930460398c10981b01cc6064c0980e63022601c07318052ffe0398bfe97f701cc5fd4bf780e62fda5f9c07317e52fbe0398bee97d701cc5f54be780e62f9a5f8c07317e130160398c0497b3437c0364b458b1a00ba567c0cf030e437c8674acd8c0e1a9a547c74b0e671ff43994a19819e433a471c6110d4d204e0a2836e8f27034c1494787808603647e647838c2a10da3bac0d303750f6603383d88ee343bc3b847258fa61dd230ec2eb21290b9e05586630cae0b9c840861c85cf02ac392906920da0a0434d836520fe0b9c00f807d035606bc891908b049e01dc039878317dd1c9634f864f0cc6195c34b8787062e1e4c845819f027e1c9462181470d2a252c40988e187ee2492409c69912691e563bb87948f2702ac3c380730d3e2fc46018bf317f6448c845907f17ee067c5f382a504420624475478786ce02aa3c1c07317e22fcc2b08bf717ce039c01e8189018e020c0b487018db2203c38047258d3e1a7421e43f581a601f484e83f4815702ac1b6412781c6049a055c75501551ade01583ba85cf1a5c34d8c8281570b9c0558073180a1a7c34c86970d36422c13e86b68d7f011c7e846b7849a00a40c08a19034502ae173836b01561afc35b46e98c7e0aaa35fc0dd21b11ade34f80ab0296037403086990d36068c0c0801d00ed058602d805d18c902ae84080730d2e1a6c5fd8c1117de09dc17780ab183609f4126802920a606a435b40ab80fa017434b869b0506058422280ab0dd2202c39286bf2216084235fc2830d7d1ce6231914c8e53071c0fc42e78eaa0b9a391c2890c711c0e030804700ed1bae22f85d48dcf1bac05543f5888a44c2173c36d0d2e1a6c1fa80bb05ce32146458c7f00fa017413b86e7191e448c845824908a231f4611824f007a108c0d880c718f11b9e1488c5e85cf0fd405d80730d2e1a6c17386e718090b9e1fa80bb00e61a5c34d82e718221b9e37c824c85cf1a6c1fa80bb0d2e0934124824f2116448c373807b0df20b9a373d0f907eb01cc34b869b04fa09341fa86f917e10fd634d869704fa093403983f50df230121fac07b07ea1a6c34b827d049a0924127908b22461b9c37cc0dd0dc11b9e0398c1105cf01cc60d845117f6017417346b78d6230621fac69b0d2e09f4126908b00e61a7c33186570d3a198421e86e708c6118435b8c8d191232146458bf118fe308c1fa84230636317427482ef09722a3a35bc6e708c2118c34e869f211610f434d869704fa093403986990cae198435b8c051a1230bc6868d0707ea108c2868c6b09d21bd625c8b448dcf1a6c34b827d049a00948c586348d6f01ec34b827d0d360924127908b2246443c8b686b7198202cc34d869704fa0934370c025003e01da35bc07305ce30421fac029004a198c32b8661028a0c4c09e814709bd0b9e0398bfb17ee2f9c13b803d0846032c0d8d183010d058603980d517e501ce068875505ce06c434c86970d36) (q (ReplayFast.packedGroup 6 0x5ea7bdc3e91ef547d623083d6a3e709f412382ab0c0618028f8c27d04be47be0e48244a3cf018c8f3514f88fe453a8f6c5770b3147ae21184211bc947a63d687ee9c97392c1e251e780ce139a8f2c033084602128f1c3e30791478628683fa9933010464c51df850e03028c6c0e301ce375a64dc05b1935059e0b3918d0251477602a802ea3b71624345866aa3b302cc0588634a3af02fc05991d58dc2085a8e9c1a501e604f28e8c4c7239f117c1eb483788b220da878d0f10259472e1a6900ea39309fc15551bd8d0e0cb434a515f81b6027289ec543012e068a892c28106c9446e2318fc2a1f314e42b948d38aea1652467c7d50fb123362ba91249187045416f48b5823a0cd416f48ab8a721a9a451c5390949225623f8528911303b40bd482391a622d4283882290f711e425248538c061a9a422c33b0d2920de1c183d2904722d441188371089208e43d88a31046234c33688531186184c35388ab0cc2129444a485390f6228c469866d119a1a9c30788ce906f21ec4518823237a03fc46991c9118620dc44a839910a643e48e54837894a44f43e48733106d214e469839911120ce442948cd904621ec33088cd094a0e6444a48a38a72446c44a4823a37a234c336838f1046228c422861522be225425183ab11861a9c466c697119a15dc87f91cd8b26470e3eb87eea2bf208c45188450c2a21ec455d11b11a619b48af88ab23771a64353515f80f601f48dd90f6914721ec8de80ff071e208c8af8895223622d446990f9200e12544518473238622aa8e5d0070d2a1a14451515f871e03fc1d588c311120474429483780f2096c0ee8836911301e40f0825b0e621d243eb82d50c8e1662411d1bd1112457c251838f11a619b403e8079084e1e5c3cf87e30e221cdc8e683a9118643fc46686971046211430486a6904703fc03d80790322096c41181e1239547368de805323920eda8e5c12110a5472646985dd119d457e44491bd00a60e3c43d807d00f222541da837d084e01ec03e87990f2e1eb4814900721ee228c4558feb11690ef68af842687670ecc01083bca37b46f445a51c7809e10b48e0c37d076946fe3a782cea37b234c43d91bd112a446c336807d00f646fc87b88ab0d32470435351c58cce169a87cd0f90f5d470e342847f0a9e3fac26f8409080a0f4a8e0c87b237a225488d807d00f646fc87b88ab00f247044448395084e1e643d690071146153c2b551c18c1a233a8dfd1bd112a46ee8dd911b91a622d488d853b0a6214f43e388891156208c3d6839508e6401c24a88a3020a1a1442983390d2946f68de8539116946f6253913d23771f2487cd0f9119d46e62998479094d46de2a48516a36b11e425551b383de0b828d8c33505c546be1d584aaa35b04dc8d5c68d09d146a63468314a32b11dc254519188ee129a8c7c7e30e5d462e1d585a6a30f40ec8b951778d1a04dc18a517589d615aa8b7c5810c01458e29a840d0a4d458629b914ea2bf1f8c3cb51578d1a04dc27c84e2a29f05d4294513d80f601f42378479227945263e387ad0921451e2c28583005d450623c85269a570a7c695513d8a2a22aa89ac5030ad544c608b84a6a2471ccc3b45121820a064288ec73704b5446e03d807d0a6214e445590f71129444e152836ca223053c0ce510f854a190a885c2b10689441e0e48246a1ff01f488250f9a1f219b446950f98fd6441c87c90ff1089441e03e860b0c06230c46691058aee17c287cc0790e66096414887eb00fa43e2881c6970d4d43fe307807d054a43e632186a70c321a5c2f788cca1ef11cc28a50ed850e0d348b350eb80ba1e2c88a90892232003c10550e7803a07d286cc5350a59433e1bd83d0989b31342d850bf809e026a85ec419083a0df47ea42db85b601440fd50b5a24e1e12855c3c70dca01c2854d0e50db142861398358a13b161c30047258e4a0d6284ac53d0345424601c83df078e392e372806e9c87392c2d68e42a103010c04d50758ab211fc293506f834a03cc0bd506d8a423e4a649c0b30162324c2c38634a0c30ba487a4ced850233b4155505f81f20ae40bd505181ba40060248fcc9fdb0bbc87a4feb88fe14c42a7852699a30dec26c8cd09fcf032c01f8425010d2d160bd817f01f6149a2c7c58f16893e7e22484471f3d173e01580ef01e20f642e4c5c90b9e19aa7f0c5410d4d3f762a1809c9f930e1c1c2866a9f8b14ec21b4fa598be0ed2699c7c51a631f1c2874d2f8e660952696c1c1187e42441044d29856e0b72692ca8f04a9343622584471f1234347c04d218892443268ec1ab06c9346603181ab0181345e01983e9084a01bc689cfcf010934362df83d29a171b5c3d4846c9a1301147e64d07888e1bea374c2830dd1340e1af80c099fb0aac04e860d1f6933ee0d78cd899e70dd41e24cf18c460302676c60d0d4d33a6075813c99cf06d404291270e29338e1758c3699bf118c6494cdd861a0c143354cd9851e3f7266bc6f30db93356841846699a3117c1e84ccf85620cfa664c4250109331629f84a6997700cc0364cb9805a07ea659c129212e084200ccfef003132ae1bd84c707a1329e1bd83b4994700b41db4ca18cda1a9a52bca570251327e25c812a993312340834c95830a048a649c28f0c6d321629f86a6990744dc0384c8188c231f61bd83d298f31b043a24c7786ea) (ReplayFast.packedGroup 6 0xf8c0394d59a476166a039cd591ac601cc97c83ed00ce0fa497b8f969a5b088c69652fb8522089c96552f980e6358c6ac806700c24be46e583e725ee36fa97cc06107c20f6c6e192f78ae6009c00d84a325eb14ec1da52f380ce01846da83e11b714bc630786a6a5df44ec10552ab843e4aaa79ec027003619c433783b880e701cc6ac80611e7a053c6dd4f3d9ab2358c0398f3d00c215a41ed814f0a06300c60092e91b654abe05c806500c2009c57c922385ce304279ec0731e7a3562039c0731ac6356403380270036488c2b4814f0a0642d41dc8831192b19bc35341e7804e006c1dc8591019a019c032802307c63d4463a8f29255e00dc0e08c3f0d9e1b4c38f871903ce06d41658c94a5ab0f8c78052c987c63c1a911c06707c6053c7c24f3d80ce01840a78db49ac70ce445f42db85b6358c79e50c380ce01949648f609e7b0fb479e4d599ab2019c0308d5d1d2a0fb47528693117e356403380611aba0fb475280d11e8a01947468e710a0631d48618e809ac3019c0308d5d07da3a946b08f449ac7088c4194d5987c635626b0c0270036140c1da4d5980c2358c91192ef103612bc0328d5300c6352c5f48d5717d602dc05a8057004e006c9768f45088e0f8496a8d610772130c2648d4f0b3a19ac06a92d121e248046ac82e51a9a0d2c1b252ef80c6018427e8154a5db01840328d5304ee09c46ac83671aa94bae1f08d60a44701846b1806317d22fac0aa92230ad2140c7a292e990621a9a911c0612446358a973c789222a3fbc88c800d02514b96332865909c94b8e2f385e50afe169a970c0b7015a19042f3861305554b7e13b918485b7169416d52dd8a7e464263ac027003631d296dc06300c203fc0a952d9893a1a9a66bc18d19ad3b3696c8ecd0316383a96cc18d030e37fa96bd0e521e94b56031806109f205528d7c53f235d4b4e2068600a5a30bbc13b90f0a59f185404b8440a56302e401392b0a59b0de41fd52c7816a008c7da817ca583048c0a94d3b9a76353c69a81891a9934ee9608d3b031635da960c18d030e34e295fc1e10b35335e0428cd7020d4ac63068603082d42ae85a8db48927005c00390aa86730cec19c850509253e8e01c806f073e1df436744938926177445c44939f4603fc249504b8aea164a812c2a506e1124e19c84eb10ee224c45788b909fe0e642ed889d116611c482590250925488e05c80b50ac942d61f183e91eed3e8e031806102a53e2e29a92189e8b019c7a28f6987c60fa474e4f4580ce01846adcd5d07b6356a6e9d0b5010920c6013801b0b420ee2417c6130d4d0ce6960883100ce0194030801b004a374c7b48fa307c620bc11482231f163d1419c8333258e07ea196c687065a4ac2418c831063a3afe031806102b520c6033806500c6411c911833b257e3d5c34a8f851d7e1a0c25a8830a58f1764963509186ea4242965c06700ca01846d28f499e2608b47a452c980ce019403083e107da3692962c87709da22728dfd1bf11a54b0696280b9016a019c03185652582158a963c861040e22ca962c0b9016a1a142b252c38efa0e72450c8611166081c419485f8d0e1a52418c8a110be081c41852c188fe139295fc0b9016a48542b252bd8a82150c1da52bb8a6e1a9a95cd22922e54ade15281f4a56b089c1118f1ca567184c0f791c5a38a0b72958c06500c60adc18b52af80ce01846da82231e514ab61e183991eb91eee33e87bb20950596369878907c60592955c27108ad4aa6362820aa54f0934948c2bf06a11c06065818b0a1a33243809290a54b14dc0d152a386ea0f741e252a184f2082a94fc4671907320c3d2529d9fca0f4a94dc46107a54a662e39204a52f02cc0588638a52b10b4949c37d08294a46072818b02d114862908182a51f413c10a528d8a1a05aa945c05b0dd941860719060a5131204943c38b0cd54a16056837d00a600ba941c5231f814a060c98888a0eb14d42029074a4ff0ec402885a6a4f749ec335527d833e42540768182a4f711742fc838b082d49e63f587c8a4ef1f8c3a2527580c601840aa52738aee15e45af52718d361a9a937c47724db1a34335526b873249a62bb8592a4cf14f42b7526586564122931c47f0a4e20dc2745261872e164a92fc6a524bb067c0ce804b013910fe206843ea4b71e743ef52598d1a137a92bc577239b47342f552558fc617aa35bc01d0d6d494e02780a0a4a315dc2ca91bfa37e1f82927c5050d2949367938eb305d63c42925c1dd0b3549261038c4ca48f13ec90a52458a0e1a52921c80524831ec4247523f8f622012736c60b0d4d396e7368e5b0312378252bca570375485e90b874ca47b165491dc7dd0e9548e615782d0a46f14e427a9190a46b39a40c48dda992f0a4464b523383ba48c62bb8594a45f15dc2f6522d87ee143a915c49105a248a63a787b2a44f11e429652258a8e14422dbc5b70cd5488e19d9214a4431f742c9521f83ba234a90ec33506d5486e35f8370a43319cc35352178f62124290ac6850d2938460c58e10a4271a1427f8694a4230a14907c1cf042d483684990f4a41709fc9024995809e02724c4c99513120e5c4bc5209a25a0cfa903c1d503ae19aa902c1c7042d480e2d683c8a403039c64d51ff882e107429a8894a3fb01f4227910c83c7088c0e081e2a3f7012c8fcc0db04c202728fbc1a7069a))) (q (ReplayFast.packedGroup 6 0xed23c9c027003610cc976472580c6056238fc4b902510e468dc83b48107094404141c5838a01cc03380650f263c0477b871f1dfa0e44392826917b2099c7778223015a006c04d8067193a018460686a70a7a20ca5ecc72504d2019c64e8061181a1a9c2198bd88e4b019c64e8061181a02dc056801b19fa02621c8c06700c63aac07180651dee00d402b80270036383c03c80c50e4a2f7c36e8083010a093c20f8c3d1dde30fc0e086cf0d721bc41c881071e0e122c1da4c3d803600948a14bdf8e4a019c70780c500c63aac07180651dee00d489b86f3187e041c777848b18ea2f661f48f068e4b019c0318eab01c6019477b80b500460614766817b067a0d9c782827705de3fb439286fc8e3f01cc03380630f263aac07180651dee07140118a190d9a43947f68f050e3e06145ec91f71d992f6603981c50f26019c38f818500ca3bdc50c86d50e8209c411380cf015a006c61e471f80ce018c75580e301fe019477b8a190d9a43947f68f050d9e1c7c3789127006a041c245806500ce3bdc11380cf015a009c00d802507d24b2463a83b507723bbc20f8591038202140f28e0f049e10cc04c91cb03391e4e6318bd9038a01cc066803500ce019403183e9036a1c5c89b86f300da1e4c6fa8a191d6e2f7c7ae4df580ce018c7b88eb917bf31d4071848b020d2f6640e83671bea07141f48bdf00e60fb471380e318c62f625efc06700c2303403280270036430c6698bdf1eb9389e0338061181a018c013801b18de3b047618bdf8d264af497a4bd9819a00d40338bdf03662f64177871704463e3c3798f31020e122c63a4df598c601cc07f806300c2055478f881e98c701cc0c68185038a03340338061181a02b4032806300360fa41f68f451c4e31bc75e8eb71bea3b04761809b013210cc349824f25ea3ae47b78a19044e318a713c023030a02d403981c507d23d140be818d00ce02b4032801b1c5a430c7138f5d013610d4033806500c230349798cd30d4d38b603980b5030a008c0e283e91e8a05f41f6818d019a019c0308c0d259638cc71e8c331c8a1a4c97992f51c5a3dbc113918523ee38ea97ad2e10d4d4bce013801b0a6a4bb624e83b4a5b714d421e52cb838a4b2c056801b0136026430a80b5004605f429a806700c2303421692fd0d4d4b2e056801b0136026430a80b5004605f429a806700c2303421b92c79e7a1a9a7b7c067004609c413b91f71edd3d160c3818500ce018460680ad0036321c7668ee51abe026a78fc5071049207696d80728f274bec03392cb0e03088c78f41c580c2019c0318d7100e607146c580e3025243bc38b80d5036a06140c68d4700c2019c0318d7101c604a437e8741015a006c04c824f00ca019c0308da50e0209846ca8daf043e09c43c94393831a0e4a380c0ad0036099404c4393818e0212178c5412321071603080671e8a07146e583e71b7e15cc176c027003614e497a41c589d601840338f4500e602e405a80ad004e008c00d85030a0e07142b485310a7614f46e6817d076a105404d8d811b7e37246a380410e010716039806100ce3d146c58c0b181a02b400d856f0d4e151c4188dbf038a06140c68d470136185404c41c580e60104030806701aa018c6b880e300ca369402b81b50e2e1bcc8778107024e11c41c982ed05e212f43db8801038a207435e51e7831a339a66bc03b018e335a871c66509553d1603080671b6a018c6b88f451b961a4c45f4f458966358a751c06700c236266c483db1b15352e1ed8d4485b70f6c6d640739a9601cc033806105b636d474dc3db1b650b6e16d8073029e3d12748c06300c20f6c6b74d618d4a15ba6a5c3e91a95353e12880869a970f8c03982db00ce3ddc0a78e9c83cf15343bb86fe80e70b6c013801b03ce0ed42508d6100e6018c030850309f20f8c97c8d4a83cf079c16d814f1a9d394e03e92ea9abf10cc6244d4f9ac20f8c0f3806100e6018c6a584b9083e114c03092ed0172015c6a780d508d61e843e791fd221a15346af80790a164a5469a4d6183ce01cc8f3806700c23574748844901a201947468057004e006c6b092c722321bbc89b87a91ca60edc20f846a9ca716949794d6180ce01846ae8e910892018c72980651d1a009c00d8e711d360edc6b085a510363a0411190e29d37019c0308d5d1d2203440328e8d0a8e015c29a8e9b1bce10b4751852723fa11e43668c7525e730fc7404e9b80ce01846ae8e910892034402b80790df53a4603280671d1a09c413b8e9106ce3a6a963c0b900ce01e403e8de7252a3a8a8f3c1e7029e0b6a453c7b30e9e0b5a0f3c2db00ce01840f384a11aae0f8c74a41e780e6079c45382db0a8e0f8c2b7806100c635b425c889d1d4b13fc45f41e780ce3a5403080671b6a079c78048a780c2300c79e82db00e6019c013801b0d4a12741da853b0a6a10a49638ea507c63e044538ee09d4b018460186a5004e006c24e83b51e7a14d496384290a7636dc6be88a78a1a229a16dc0730a8e019c01292f31d4a15c48f392f721860fb41f482db1f2d479e2a3857107c20f8c8f352eb819e089c138910d19361b34002806c9d4b019c97583e307da3a92975c06700c24bac6ae52f380ce4bcc1f183ed1f054bf61f48d10a3cf151c8f3806300c235cc97cc4b911394bde2a391e700ce018c0308dcb1ae212cc44e4073a5f2) (q (ReplayFast.packedGroup 6 0x5dc0604fb186da0a1c8fb81a7004603027b7c2890c693d2e068929e9e4314f493e410980820422624c0cd1891020e069808282cb03440b2461d8452187278ac0d70531173e23085ce8537034414d4d4f807a353a77cc229256910fe29a843e9db719c493741e3806e078a76ac455240533260658cc882cf039c0b34ec388ea46da68bc0cb1a2d201e06a88068ffb034c3fe487d8a6e21f2443c533110d07460e88f6e9c5b01547164d73888a35ca46fc1a911bd3a3e0d48c70872700ec1c94e2f8a864b3a645c33b249d322606e91c898ff14dc8a7412780b6049a43fc0dd00ed1fc606287f08eab01ec34b869900fa322c7fd8c890eaa31fc8cc8c8f0cbe195c43f4e1d8d321a6c0c0802b0d2e05fc05e841d034e02aa6ffc69b004a1a5c86a4db18c0a45ba290c1a90a4120762dd881c99fb04549324cab8676484a46ac1a920d9231e2fd901490930a147d848418c1e180c306882b906a215c04e45f18be2180c30288c71056210403c807d0c1221240f0825b212e1cd2462c419082e11e41be84aa90af007c0108843848e02fc20b48298b5a3b0a2f8c82b0be21a942b788bb0d4a15bc414885700f2182c421888b116121f60ba852a90af430c4204829908201f403c8828908f01ec8854835816202cc123802d082d17c6415884100fa01e42f8882991aa211c30588c503c2096c39a879d084e0e5c43e45f1995620ac2f88841218635a442b80b1048e007c0e486410c1601f403c882919fa36c470e48298c16210420f807b00fa03640508835032620a242bc82b1082430c6b48cab0be2182c42b864103ee01e403e8e1d19fa182c6d8ce2f043e36c26d3c46318cf0a2406048579ad2182c420841f013e027400f8043009a012c123827d105120d676d8ed51b4e36c2414c18500fa01e46338da7106a20a442b8db1906a07844144da79b4e365c1138f209b4f087c1118db098cf3c547478f4b1df2369c1168c66995720ac42090c3083e116c20b8419005a00841c583830a4601ec03c8d690496091c0588287051202741a88e051bfe37e432e887f8b5a175441145f19082430c20f86a50c2e01f446d887f0f2e1f8c2f885790bb2208a44bc45f195521fe46d807d00f2109c43f8573117521fe88e8897072a21fa88ec5011175430e03e80790c26183c46390ff0fe6425e3ce8427072e21fa423c8d50c1e211a806c25b201a109a840c34d06d9403639b879e911b078412d488782ea380a42ac1c704292106420860b0c222232420c841110e1834463484180f22154420860d0c0e2354424888ba1fe078488e87f49083215403c888d1082180c0f0888b10af096c8c790fe90ab183c30a888c90a31f5c2ca483f857e0c4a415c8570c1e20fc30588510c06215487f87ef0fae15dc2ca81dd10553f7613f821a821312340844f8f805200740fd4f6f85f208627a4c2eb1d793d16249820c9e63033c7614f1f8cd20c5a782d09300dd3b3e674815c8c67117414485fd0c653b0e24992a89d7b070411082089d73118c75bc1af0ac53aae02881229c230e6c8f64c3d987a38447674ea58a72129a751c25f0ff13a461cd839912ed39165c3839b16c9148607d852099b3018406c8cd89c7b425c0964e3b81b24202716c25f1c531694713c1c903f1380e23c85289beb06a44444dc78196112c0d84dbd8b1600ba6b9c37708420fea6b5c5bf253535a60e7900c9ac703ec29281828e033d2411387009893426c61b48ef819a01b2474c5c10435237e22d85230ac52376303858d0816180240fc81f11ba23bc0ef88f091bb076c0ee88fc903f237447481e111bd18c629e92f08c5f18bc05f8630903b1964328865f0cca413c176c27f042d07160278098816b16b49504073815a006c7ee809880af071402b807307c6018c03083e11ae501ce031806100ae071403983e31ac901ce0e283e3016a015c0e2807301fe018c030802700360bb469b818d103a358c1da881f093a068a40ec07300ae018c03082ed1a6e063405a80ff103e1e4e2a181a285db018402b806317da02d45f7881d038a358c3c9869325ea35ac624806100c601946b4802700360edc2d28d67043e20ca041c18d010502d602b81c51ac60bb479e806300c22fbc05a4d6387c63a4263ac53f09552f7e329864d09d102e605c80b70c7618d2418c473091d10ae0e092aa816b140c974405780ae2f7c63a8503103a10ac41882ed016a4b1a6a5c7a908d531d65ef8ea5038a227425c8d628857015c5ef8027003610ac1da83b70a0613e40e2889d11720f0c2eb88b28857015c01380b915f23cf4214842b0d4d31c6291817c8d8700ec06391e68783034c64d42db83ea169a05ac0b7016a452c0554057838a31d470180610d860b6c751807301c60f6c13880d300c2015c01281bb0e2e1c6c1e090ef0e8201ec7f682971afe36f412791ca87831c5c38990ef221a0f0409446c398ea2f7c40e81c500e60184751869325c21b0c6fa92e3049e099c6a5803b031a206e0638c708d8707140308c7500e620745ef863f1b8e115470186931d464abc071801b1c4e301c06a92f50d8601e440d8d450a7647e2361c27900c2015c36182ef06ce36f2713c3db0389371e1ed8dc69c07019403083db1b4537d605b80ad055533f603c807d1c5131d61f181c498c712243354c3d831a061c7014bdf80e603fc93a4bd9883e) (ReplayFast.packedGroup 6 0x1e7c29a856f17a14aa696382d49cef39dc41a933f0a6a4d04954934303c215bc29a879f0aee04149918ab2a55304141f8934303c249c41ad864d1ad2441441f87ef063a4aa29a1c79f0ade280a9a0c5350f3e4caa428c5eb10a21fba99fc5350d3632842b78a64a67b186c52f525b884e496c2cc533b8736020438853398fde1d2416a53378c32190a99ac04d01414cce0fb83b31e6d4cc62388490a50f0e24943532f8bb62f02996c39916054cae2b78bc6a6470abc91e82d493cb0c7c4ab479f8cda49c2388c105084e1e643cf87ad0e221254890846f02be14a216dc02d00420b6a47dc1dd12c9210e0408426905720ac0ba819e906b20d4421869b255e24ac6508531124d210e41a8e7710864c8c47d89e5171219b4938853116f9279634d83f113ca44143fa87372656328429889ed03c2096c0408b40a65727bc5a191c383c24036040825a93cb2e1433692710a622de247dc835148a19b49388531147d20d673b884326461a6c1f88835255e23ec4a58ca10a6224ea47dd2af0d3623ec4f28ca10a6224dc88287ef0fae247c62dc81f1c2127964928945238623da47dc69b1206328429888fa906b39dc421932310ae20ac41a869b07e20614091932b020a2794996853118b62d641cd89ff03c20204806532d8d3632849388a0d265a2d9a628c74f05a9279608283f118a214c428e932918b644143f787490fae2794708895583be07844aa49e5952227940f082af05a9316e5aa88af13f602046f686af0d56378c6f7835d06be11740604c51a4e2194c62d8529069a1abc628532d81023072995d32b14e632842988a60a6570fc49958ca10a62297488287f30f3a28cc1cd84270102272a995c9d314d60ef451d5329857e0d6c1a8532783c238421dec08107360ef488251c38aee0e6c88281e123861662421c0290056210a992c79d084d4c8e42b9323005a0b6e1c5837d05b54c8e20b8fe503ae0724990c3b50b4d4c7e026809a90230bcc4089238a57b48ec16a52898fbe1f843a787b105aa405632484949cef02dc73b9015054a08d420b8389170214c49444e779cee405615282350bb61c8c8874e779cee0a9411a90149cef02dc9578e77054a08d420b802b00420df40918bdb14e62d9c4a5839b020a315498f8bd09cef39dc298931f0ca64a26294834d22253a868ba84969cef08ec11b80b7255e0a9411a8417005600840918a651cee3a66082893e9cef105c1be83f1178e2d742bb910507361fbc74f86af0d563a6475083490e460d341c4869b0a524af43518ab3055e19ec3e2847117361a249444e679cce39dc0c48deea63f14c49385317890e05e4294531583be234a984c39b20094be634d82bf23b54ba61c18459082d4abe29b8c9582ea463a647c35322251c2e38590f6991b1a0c2ea4b75816202cc9744ad98d1217522f7c37d0bdd24a63f787d724d117be28284a4816f02dc2f78543012e24a498a93170306067a494c5430d361a9c336930924ce2f4a2f7c5ef25ea4c540bf8c95255e2dfc29d8b8b12522b645ba8163194232343558c8ea55f32542f783f1255e29d44a68aff25f22efa957c5ef192a4bfc1f88a63179e4c7c2ec92aea63f2f1488287f50eda2bcc49e8bab263b058c8854c958bde4bd488745ef8d3617bc64a8b7f0a7632845c545ef8d3632541f8931d0a76328453a8be5129a2efc08284730bde45d4248531d94c62f4c5e783f1175624f423981050bde1244655931b973213b459445ef8f5e1eac3f590290bde4c66355850ea62f00a4015824d017e107298ac0bb017a4ba2989c61b175d4c463f59104a61f00840fd530d8052060a985c481005d4c26887845d083a0df471753078a763282982c68909bd4c0e27d93018d0a137a97fc53b0add40ee81d8ccea5f715e433b91e6a5f3058c87b902d22154bde3d887dea5eb117414492e8a5e749e428a52ed88ba443a974c24d005a1072970c4fd09bd4b3e18a92cb834a03cc0be52c78c92124295ec35b254d4ad622e8634a55f4a7c5d58bcb127a2ca423985790cee17cc08292ab8fde1eb43ed849509220f742d752a98e920b5a950c61b166d4a7e30d8bcaa4fb13b45245275805e0b1c924c4830cd540ae23990f72056123a901c6770c3649228d1c0d7216d3dee7bd8db88e171c2c8904ecf8c9a1a9a64ac237054a08d420e80270042420464a826d054a08ec80a81fa992b0a9411a869b011e10bc06086a706be19541a8423588ba190a05bc0b7192905ce767815a816f480c20284092346025c29a913d033e05cc0b7927d046a09f493a80b6a4fb093406081c9054609b293ac05104d949be885903b22d1480e29a81751f7214a28f3d11d0be547261e185ae8be715e430d85f2a37707242d3516f8732401a64acc950a6a45bc29451b787a217528b7c53522dd466632986a6816f093405b802ea31f14a48b7c653237520062bb8800a29f0ebc8a5c1f10b4d450e4a68105171544763e287eea1e3141c2b550d58512190a861c3af0881425e02d90f09f630cbc1884f3d873247b2453c8a7092d325679e8c95003e007412680bb02f5325629a8699192a3ec2836c0ed0245405632182890bae18e27d8cfb10a6a110420483b89e7b3ec429a840508121a640bc823b0d4e3cf480a802f0cde19b4220805504da0a9c2f34f3d9e7a11027d8c40504c2023c7d85015846e))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c1f88711120a02dc2ee87fe92230c7c16747ff926e207c49c471190a20ef41f8841908361174016802106fa17742ed871103f6443c47f89110aee1ffc0f085950fb21f8c2f585f30d562d5c1cd8f3692232d543ff89ab17822c8c0ed861b072a3ce2482c69b1f691c4652e87110fb249a4935839b14391c463f1871090a30e2c1de88510cde20d416d841b24e24bfc2a1893e90a30e2c1de883510a24bfc47ec419083602fc47cc02d048d23ce65a86a690a324fc47985430d361a9c53283f110a207dc5018bc703c21aac65f4851940621445e348f394ca106420d845d005a00841be81fd14062d745e3839b03c23ce43558f36908301541dc438b877a0e2c41a884105b6106c2ee92ff17a1210641a838b030a0ef442088ff11e623e408288fd25fe106420d80b3017a1174016802b00420df404f817d03fa048c73386ab1d0a3a7c0ef8e9091fb27fc55781e1055e26bc16a874b0fba487c2ed8bc891f306144e88a6125fe106420d8a39016600b4010837d0736020404f81fd1c3207744b148f3830a0ef45348a071786041497f841908362d84059845d00560084040809f024637bc3558dec90830ef41c58835030a29cc0828a0d17b62f4497f841908362d9c059802b00420df41cd8081013e048c6f2438b877a0fc41c5810510824bfc47985d70bba2f345d68b2b0af2186c33b85f308e64aaa479c3bd108220d497f838b020a0fc447988ff0ffe23e42bb81e111e20e6458f84730bb62a0c4be8b25055e480a47cc9ab03b6176c48247ff93ea27544fd8473055e19ec2bb87ff0f8a1fac3e393190bd523ce5018bc703c223c442bc3991655210641a838b020a06141de8419083602cc05e845d0056008404f817d0246399c3558e751bda06247324835877a02dc976841887170ef441a80b710ae1a6c1f8861908ba10741c4838b05b621042bb85eb0fde1fcc3e592ff14ca19b447f8a1114a219ec239850f0f8a15241568a490d0a19aa420c69b10824c1c52e48578d36190c42b859103ee23cc65088ff0bb614ec7ee89cb12be297c99e8a1103ba081c78d48f38b2207dc53289d312ca14ec0ee9271197e1aac66148578d36210465085dd0a762972420ca6514d614ec99f4835877a106420d80bf08ba00b488782468e2317cc52f43bd877a20d43888b8912222df2388c8350c1e18349a483bd0e2224ac48889268e231c4441a83bd07e221042bb885703c223cc040925b072e2c444888b0c91e718345a189111681215e30789ed122227ba420c60b170a24445bc4711906a183c3069349077a182c42083f1138a28bc52188f9148202042bb83b3143e0e5c2138e410f2e1aac92a43bd906a183430783f126920ef4388894b122224ea388c60d0d4a215c479871126762d644888b668e23183430586a516c202043888395165d23ce3078a0d122227fa42bca73122229821dec8350c1e18349a483f1077a215c47988fd03c20e6c478891d122224e248ec6a50ade24fa47ec8350c1e18349a4860b11fa24dc4a289118d4a43c247ec8f3077a215c41a860f0d4a0fc408280810e220e5447e88ff0bb6182c48881db12fd24463058b2d13862a12482caab13862f0247ec60b0d4a4caa479c857077a20d4307860d26924ba430588f3124215dc0f0891f124a23fc488890507320abc33d91ed0fb21b04237847126062472479c3bd10ae20d4307860d0c160fc408288f303c223c41cc88fd0bb62c2a4e7c4710d8123f6306860f11fa23fc53f8b0713870abc99c85f291fb18343528b6516ba17cc3f7856b0e921eb427592a891e74ba41f88b5516c623fc54982af0cf623cc2ed927323ce2d7a479c46f08e24c0c5a348f1820a4a248f64857877a20d4307860d269223c442b85db11ed215e47988fd073620d4307860d26920ef447886a5262e4ac435088570bb6041430786a51406275c4f292390e9a1ec475048fd906a183c3069349077a23c42ed89ea91e720d4307860d26920ef4478860b0bb62822478c60d25d2182c30783f111e223f44e189cf11e5270e1cd860f0d4a0fc408289610fb21f7c3f187b10be6125c8ba89fc92c30e6c93448ff857e0d6c34383311ad20c4a47ec60d0c1e27a42f987ef0fae49ac4ed48f18c1a182c30789e711e2281408285f30fde1eb450489df072a401c24b849513e213ac2379300877b20d4307860d26920fc44e188fd077a176c48143bd87e220d4307860b0c1a4d244e188fd11fe0ef44b049cd803e29ea4b0c3f111fa18342ed8a3a91ff176c53548fd8c16183c47e89cd12c223fc4e7c5f30fde1f5c62d49618736020421387990f2e1f5c3f18e1103ba17cc4b049cd91fa183451b85f30fde1f5c9358a1c91fb18343058a3514ce23f42f980810fe61e749a348578d161a6c994852510ae481c97c802e938720d4307860d0c160fc44e689c307364d14307860b139a15dc4e791cca6931a9441545938736164a9a3c427072a28929a2c5db13a521462bb81e110a1485e2389216a6870abc33f86c0992b15e430d91c8906b325441a85350ade1a6c6508b80a58f15dc2ed8595258e2dea9a0c2af059d325641a8535192a4cfe3379270a64714d40ba85290cca19a43fc85a7085a067a92cc47f24b139de292866a992b20d429a8e77192a15bc3cf893e927315dc2ed859512724b1e3ec87e30be539de41a85351cee) (q (ReplayFast.packedGroup 6 0x1b2e36587d88fff1ffc70853458cda20ac29b92710c2e32ac4f4532794a24c9c5a547d18dce1f442a6483f9ad220fa698d3391a614cf636087d924614cee0498792a39b0e64921494783be251a4f4c175260619a41a8835f0cda14dc938869b13d24cac8e6887ca62f150498b5339855e1a043e253179916196c98b532b8a864c1a991c2af21194c668bc8c351ae54c5e08b8505094d4c1e3068ca0a60714dc0ba91610a5a28d465f530183c24afc12d87370fc14be60ba90d922c2101451a8564a5db10c40cf52c7840e16c2955c45b0abd4aa622e928708394a7687b9273a4f217aa935c02d091149a624a92f724d1489e2a08175244d497e0f09340a4ab0fdc1cd883126221eba878d0290fb13a161cd8831155f4bdc2cd482b90562abc502c2b9118520ae5029203105605d40af88ff140e0cec655837106d6474c14085dd06762f3c5d58e8508e61f1c3d682ab01ba054c0ad8f9d81fe13ac248482b91fe281c5028f9d105617745e78b7f175611cc2ec833b19560dc41b5828106be0aac06e80db033603fc674815b09d612443d787eb21e1447627184e508be158a742cbab1d0a2d6a7cec2b9066e447271fc3951f3a108c71f522b855e11cc9155241a2fe4a741bd85a694cf00b453352038bba2dfa463c69b118d479e0598564905720ac5578cab0a6e1a6c6508175146a47362b280b324bd230e19a88c2a377116c20c5175890219aa89ac6f10f0944763fc82dca21f40a42884911855e076c48850f197562d6c5e583f70be52abe5578bd30a6e2d7a861c45b082d40de07f819c9ffb0e54803482b82ea14dc415852a9e7307245834aaf94ca281c78d8a05156639045d68bd1055e2d741fb867b17a6175c5e68aaf07793c6e1978ea09d672d747208bad1f522f42750c35b06d53a162398fa89ceb007c01683b49cdb0e9c2d34e678a86184404990c29ccb2a6418f89989c832eb42398b809c4312545c049e993d232fe22d856494cf00a42448a6698b7009411f80c097932e0459584ed17352f0613e8b6181b60aaa5afc66f0c1649c25abcb2f06a12d1e06d8994965f0b14163802e961302fc05982aa960f09f41234aaf8af24472463c8c70cd52a4e083908f036929fe3378e6c94cf19bc34d82c50b0a19aa502c66f0d361504353860b17a616842a08a049487045c0d14a4183b60b3a51bc46107a128d605d8a2f835e408a503c66f0c222412502c505140927962299090905714dc4158611264523f679984b91d6517be1be841a816f02dc49c85ef14c227a44f2841908ba23d44f489e508360e24010802d1ff617bc05b82db03fa2ea45e889ff178623f42ed81e1172e2f24593854907863cfa502c117095927a605b8533226a02dc299869b140a2794650860b13d128162f78bd0910f183c93845ef910e02dc50289af0832106c05e845d005a00ac2f7854102fa23d44e1865d191517be50280b7110e26bc20d83890bdd281605b888713ca17744f4c505124523f627b9300910f02dc49c8a65110e279420c845d11ea221c4f2841b06fa0e2405b8953110e279420d802105b600b40fe84190166027422e8bc716ba24fc501808103c223f24f2c9af016d162e345858b0cd5276e02580db013127462a48b9a9287199432d8942938b270c32e8d690ba9270e7fe8350935f19c4306853f24e1254e2a081170955251e0f089529287084c2ea493b817a05f249cc539226923ee2a48b92910f02dc33883f10a66221c938860f0c16183449c8a6b120628ec4e98577010223ec1cb8a2c91f723ec92d4939816e221c49d893f0ce214cc938860b0c1a24e249dc0b7127619c429992710c1e183430589230a06280a49dc0b7127607842bb86710a6649c4306860b07e2248c4a1808124b60e5c2818b2a9287140c5ae47db8e921f5c16a87db0b3124ee299867124e2183430589230a062f1a49cc503124714cc23c84a523720df4490c053076d2406344866a8fb70e3c07f84aa877b17cc5e6438b8fde1f6c2d840b7877a0e2c05b92ff16f90b6e30582da816f24042ee80b7077a24041c5892125fe0fc44f68b7903c24b1a05bc3bd0c1a02da490c3bd07164bfc51f43bd877a106420d80bf08ba00b447a8246923f2de44f6921f132524061c583bd120219bc3059271123a14ec5c0485190a2091a48ec60b0832106c22e910f05b524061c5890125fe2e02480c38b077a106420d80b308ba00b401088f503fa02745228b85168627bc0f08b8124ce24ac04088fd9c3e1aac71048f58c1e443a41ac39924d61ffe92087de87170e2c30783bd0c1a23f2388d08d23d90e2e3ff85dd077a24743ff871107163fec41a92ff11fe499c20c841b120223d44a1892308ba08d4016802106fa07841cd8a7b03fa176c7998f391e2216b44a3491d8ffe17741de87110ffe19b41c58921127624147fd8419083602cc016802106fa07f47e68ba914c22f0c48e891f0a9232ac5cb4921877a1c443ff8ffb016e106420d80b3005a00841c4837d03f63f345d48a611786247448f8549172e1a1427f84de923f3cdc7cc8dc503be0f8c4c1491d87360e6458447ff87161c443ff9267129521462c291ba8fff2f44388c8510cda1c443ff853b24e11ffe1de871110a23fec20c841b017e02cc05e845d005600841c493031f9a443c47f9267027a05f40919023206e054a388c8510cda) (ReplayFast.packedGroup 6 0x36ae7a38ef91b554ba6347866a827704ec8d552bd8a7a3282958c0ef01e219aa881c609220549e615882af14f1496e4d9820717994956045819e9a070d7468152258c121a5c8b0c53d0d4d42f67ed90bd08063f7a887c11f0a7a024c878c4eb0ae535666ac82cea0eb35bc1f18ec0a08705d42965037941607845374c7f83c2077c4ab49cf8a7a15aa402c37b07a9185e1fb8b488127024c08f853d0ae6140c08f455980ae22021dec54724cd024e08f853d0d36024c33482ad0caa0ae415f89cf0ab223fc35383bd0c2e201463f8a0d16ce2ef455c81e1073620c43d9874f059e0c7c4de4c7f8aee31fc23986cb0ffe490c0f0867b13ad1b2e1cd86ca98ff27e45a98aa903c20e6c0d0831f1351201651d8a73142a296c1cd857708e619ec92146178a7a05d429692b10c2d0ef608f853d13de22645c48b43148a07842bb861716ee0fdc58883971b7a496c07f83bc8c2f14f40ba91610aa615446978c5a8ab3024c4e78655023e14f434d86170ab22e2c5f2811f18fe2efc2398835167d156615f8655055a19a408f853d0d361a9c5c5903717ca047c29e85771e6a2efc2ac86c1100a1eac3e5849101fe06740af922524cd40de0ba92ed0a5925460ef89509f5348a441846178c2e1a9a63fc54f18fd28d6552846a812728d40494f9d941e078453a4a35823e23e629e8c288fff4d1c41847c98a7a15ca049c093139e1f2447c87ff17422d9c5de84710736152424787ab205214440af8a348fff047c29e857711863e7492a839b13f22e443ff8a5a9f3b2d4c5a48a3b0ab2152433c90371e362a52697d1110ae523e608f80930a7a05d447c47c98126273c5c48b43146a057c0ba8b770ab20fdc7d493110f9128d608f853d11f3270c0ce819f003e47e4415d19706e11ffe23881e10ffd024e08f853d139e20ac697860d0ade28d42b380bf08b610dc21e809311f20ee251ac16d146934be5f28f9d0ab22e8c2bb811f0a7a19e42a48b8b141e230c53a81e1206e2aec994835b02be0db428882911a5e1f2281bd339055e1f1c40285110f62057c81b84909f3b20ac5df4f43863a0b7279ac6790cf62a7a759c33706d5384661a87a2939f40d408f48c58166159a41fc507108920ae0ba835106ba0d7c3ccc11f02ea270c8098025018210142a8887c8d970e64585464b8732492a2f5c39724951566239847516dd144e2a084a6823f047c41586cb178d0ef603f81a2823f1b2c08f8bd083434d2c167411f907e15042bb89cf057e0ae415686690d96280c45f8a65156607843ed87990f8e1fbc5e9867b135e192c5ae8559175a11d41fb8b9b0bd60ef430c86ab023e144c255815f071e3acc0d045598d962f4c4e782b914ca19a441f854114060ab42bb81e10fb61fbc45f817522c24c0c296855907e223142f583bd0c32047a6dec1e1257a47b262dd01906e127162f592790a25047e2a0865524e20b1c1628667023e00bc1e689c5069619041b648c58a8212ac0d0842d1189273e4e786cb17a1273e41f903d18b61b2c50181e1107e273c5d68577173611d46de8ab30d02192a6dec6cb107e273c5d68b9b08ea4ca40af8bd313a226bc2888b5d0f920fdc988464b855e192a63cc6890cd616262c48dbc96ab0cbc1b549cf96aa273a1d2c3a50955316e36588c314c92ea601681f896ab05d462d89c2939f11e4981483f8d9620ac5e386cb16aa28145e88a0314ca15dc0f0883f0cd2195433382c5057e2acc5e988ff18f22d747208e1102ea14dc29687d907e24ba43f183bd0bd618644e2483f8d96280c5028a6503c22f442bb8b5517a6273c7208c7915664ca40af8ba906b620fa63cc2af0cf6192e325874f059e0c7c4d949cf8d96280c0f08bd10aee05d463c932913862d745598c5b1c220abc33d8b9b139e1f62759c07f084d316e0ba802d06a20d7c29b8c7f08fe15642968c5b2026105a41fc64d107d34c61a6836b06da0c741488d25059d31e60ba89c306a20d7c80988ff18b6194c83a930297870a4412a4ba991fe2d7475990f11c212e5e3068440972712042c4890096b312048ed4b558d962e025a0caa508cd24a6494922e93d3035c13a9078907f0cbc41f48ff8c1a2412365ccab262e1b2c47f882b0d362f0c5558b93178a2de4238932b16aa410c52e89e9174a0fdc2a4850f0f8e4ce42bc932e8d974c5c65586ca93ff48a424a49f5a21e1d12388cc7905a91b2e4158f9d20864d142ae86cb16b227fc5be8b9714c22ea41cd81e10a924cca365c8ff1f3a410c9a289f50e222a444ea8a1115362a5c1fb839b03c2152423a86cb23d91c4647f8f9d20864d144fa85770aba34c405b882b0cf607dc79a82af12aa2d04239932d0e212d065a08b6b07ee3d0a79ac3b3139628cc51f93491e6927d62bb89f5171a2dc45508a51264e1a0423893229a63298c5e78b7f175615dc2398b5b17322ac41fb8d30a11b42347084f9d91fe1a6c2a19307179e2dfc2bb8f9d175611cc8218a6306760dc41488a0117322ac40f093390e6209527cec69b0a864c1c5bf8bcf02ea4be4809846f0cb61994334835113860d7c6b48c5b080a21f422f84630baa4a7c91787ef0f5a0cec34a8f9d03394d3697b8e109e6b11cc1cd83f723da1f64814850f0a8e02dc1cd83f703ee3cd27a1c5491e854d2e91d91eca69307840ee895e9a631524698532d87364cb29a3d2f723d9))) (q (ReplayFast.packedGroup 6 0xcbc55982af02ce0db47308e590335059e0ec82cf0e9a1ec42a185370d7e3a9c07f81671c823882753c19b02aa06940c14e538ff614dc0398e531d07230c08a8335057a066c1b58e61834e060a729c1611ca63966089917e9ca701cc0cd85370a861fec0b08dd10306069c1b5831d03b23ea26e8c02921cd1fee2a185370d3e0584039866f0ff608f40f781f1054a07ac812836d063a43241ad8349069a066c0a5810b029e37445e48559005e160c240866b0d123a0a6e8c2a50a6e08f42a1816103de24745e88b5d13662eb41fb8dd08c2f2e4430b8ba09ba33d9c6e882271ee91fee0b080731ca628145e484eb03b229948bf8051008e066c0aa813714061fec5594e53940a047c2c085430a6e0584039917f039201440cd815f069a0db4154863f23e60fc45c08bad02ce40aa0b0c0730c1619bc0b092710d4e197c2d38d999bfe067c0d1937701da454402980ab1a9b0df4017416182c2305619a9310968f106c2c1837d0b4d05862a185370c1601cc09085d702c20dac1b882a9182a2d1c6a68bd115ea36645324d4d9a9a36c260ac5430c16047c2c085a704860d3431f91f303360b6c029932082c3150c29b860b00e604842eb8161182a394c6a6863f06da4d9c75c828f017a11848a993609ca7299430581210a6e150c5a385d71b622f4457a8d999c822d745e68bad05623662727d367051e44aa6a6c60b0b024d2c698c01f005a4c8260ac60b00e6048429b854302c20c749bd4b478c16247416d85812642105400f8acf817e09120b0c60b00e604842a1811f0b02169c197816106da18fc6d882db076a014c0cd8a651566280c84c87fb855e34c21aec993040e2dea0ccc129001a44320cbc0e30251058608f85370a86090c30585810b4e400c34f85d700e619bc1a683490336014c0a0814f2642490416d8c5f1b621a3c75c84e682430a94136407382c201cc305866f0a82048435386610cc612ac2d282e080e7065c0b0807303310bd611a841c80e707bc026860b0cde01cc35381b98cc6230a039c54300e6027405880af0166036c62d836d06520d920ccc19702c20664305866f0d4e06e43318f42833306648d84197940a05820b3cb8116ba0e5459541618cde058447f8167204a0dc45a3937082cf182c8c085d702c219bc9388197265223fc3fd835d04360d7c1a981990a8214dc34d9161067a1e1c0c2831d06ce394c2c0823d0b4e265402791c7076a02cc1bd837f0ac60d24335867502ce29949b0812515660abc17a87530e8e426416741678d1e12bc0b38149213230520d9c44f1f3d059e0b39099159e393a0b3c167036639842228d4c8367038c09490ef0e2e42640d94e5382c2182c3379271032e23fc2eb85410a6e1a6c8b08ed683673b146bc80cd0365353602d8e611a9a395c7298e58959f3ab47538eaf1ace2b3c7544ed7a6523a0e5328ab3055e2f447208b5d179a2eb46ccc3f725f530567418d991e463c5c7788acf1dad1fee305835106da199c15280db132a169a0b0c66f0c1630542a086a70d321a5c32f903f23162474337860b0a821a9c32f85a7009e462c8cd866f0c1615043538787182201f4055865f0b4e0ea42eb869706ce2ffc06b907d049e4df49bc921126ee45545fd920902c21fec138916d21d140fe337860b182a1504353903f0cc215040c985a5095548262a09110982b182c904831d182a4dfc2a1902506e2036c4ca809d0b4e007c2c0824aa6ff182c60a9209063a19bc35386970cbe169c8e380ab204a07fa60ad209063a013460a8543233530560269209063a1e1c305866f0d4e1a5c34c8c15204a0dc40fa802d038e499c7ef9222982b0134904831d182a466e8cd902501393056337860b0d4e0134904831d0f0e025c0fa802d038e4ddc9bf8c1517920dac331904d02b606ac853537f8cc61a5c284904d06d60dc48539223017a06bc8ff5209a30206e429b853d0a864dfc1c7804f238e0ed4016802706f63be404582a526fa0db41438db106a6188c75c91df1a320d8c9b08b811c822bd45329279091e48243d5538181b64d129bfc60b0b4e16142c0824b26fb0a94880836ca6f73ea484cca0313661b460ed8a648373182c2eb8787030a19bc353865f1bfe300c2d391c701560d9c5ff8bf301ae42640ce8bf102822fbc07381b90e2a1c6c863874102d2158483e824f01160a5c67d92110da142668e380ab0d2e42649bb9003012e092a7d4cb8116ba29945958bad15ea0e547d49168a6f30a3c47a5377805a00a434c8183213202f49bacaf901554dce1c48414a6e31a6c305866f22c2047c2c085a7009a45fa462c0af11894dbe189814906354db609b904d23524dae1458216997f32fc2965369832605729b3c28f0c714d9622f83d2a6c712e4900536189d6139c5e4535f9b6207249a552d5a5aa361a9aec16f0a514d6e11a8418a6b31a2c99c866aa6af00d4037535586f64d1a77cc24b269636c26d5cdab1b223be4787535383b645a29a8c31701ee19aa9a7c68d24914d2e3128244a693140c2b9534785760af4017533985824ce29a2d2970c854cbe0d6815aa1ab43541244daba65e36aa99cc2c3005d4cce1468216a5d70174975532f845a087c6d053278d1a120c161866aa64705340cd504d8d1a413298dc13706214c4608a82e2a60719a418951ada35a142297ccb6b0a922dc2976d31b16fd) (q (ReplayFast.packedGroup 6 0x19cca195435820a246aa19ca4f0cda19c45b78105126150c63368671170150be49f8105170150b6337867118d150ae326865300c6019c27248e7820a239aa14c6a30ae546fe02091bea27f035c89f52f38d160c6a4e2c9c507ee3ebc32292f2938b0fdc4e25427847a090c0fc52c78cfe4b1a463c34f11aa231a7f0c6711fc150960ef831f055e4942a10c5d528420c0c3355423898e30b2a10c28b251d507e1a9833e9947007c651541d80960282a0dc28b05f64a3aa0cc53f0756129243ec40d10f9505e231845b213938860d48e20a6e711fc9b95415840e0acc179541380b2016c02f8d70863309cc18c541188ee503e346813709c9503633886990a661a9a549c0e31525502e298853d02f945b6021916ca8134dd41be80aaa80f05048c8515788ee455aa02d2370a7213d4a01c0530949409e8028471204d50061ab82b3067d4fde23a922c9d93118c9f34e0ba7ee382c0c58ec8a7ff18fc31953fd81da03c429453fb8c4242729fcc6a303394fde0c68e0aa7eb06340c38df8a7e709dc10753038cb64c0a9f8c28b042920a622a88289d9703543774e7385120932256c53f09593836739818b030e3832739cdfd031a3b2a72fce5f1bcd395e72b8ddc9cc737ac73181891ce539ae72e81891cdd397e73881891cbd395e72b81891cd5205e6f28ddd1bce11540e0837507ba205a705ce0b030e37ea9f7c683107d4fb64da896503c2255a9f5c1db03ba29aa9e8c03727a14fa601b806ea7cf0a3c31a473f8e321cfa9f2c21b042e0c0482753e381ce04a29f0d20704894f7e22d852325254f7622d9292a7b7073c9ecc5c1042d4f5e2a680e10a1605f21c0c381076d4f56903900ea7a716ec33553d1845a01b29e7ce1d17e14f3625a84eea79700cc0374893912606ea9e2c01d27894f261598340a78f06a40bd53c580560eda164c02d00560b2462f53c397aa43d29e0c53926911e063c086e2a77f073c9dec28504294eee22c838307b14ee60fb8729276f0adc194805105bd4ed687583c70022005c22b53b3903a482c2d353b187c2119a9d7c37d21854eb620690d8a7570a3410d53a9820a48e29d3c13702b54e962228468a6db4d1c017810d05bd3c8e19582b71e464db29d1c45b08293bc63398ef0a7431a5c3038ca0a73f0d841b4539d846a188c300539b86c60dba9ccc48309c94e5e197836ea72b0ca469453938fd648ba7c5c6991f154e4602a8d4ca6db0cac9b6502da05a14429c7c50d1db13cc61388f30a71b0d4432a89050c0e1854811538b81ae11a29c4c19302f9340602c8d008e87171c63e429581ae0a5423487a90e854e1e0fa87fb201d454e01a80e5030e03340b4915300dd4a8e22992a2a70b111c25a92a2a7070a14060537f889a0de41e252c581ca05a20ebc249048a075c30052ad81e63a3a8dfc37507ba12341ce4127872642a40934f6f8bfa3dba701c5331c0544e60678070a263077c8df4f61865e0c5a639c2eb18b922fe29b8175222122e60ba83509167150489848af8bfa105a450c06500c63ec244ec0cd18e5224e89c806e90c337fc353484f8cce196418b483385621b02196c8cf0b65015e419832d00ae21da196c8bf00ce01941968861063e213c6558877113a22bc32e8683116a22cc450889307864b143488f60915f22fc1968cab113a22e443b806700ca009c00d8c8b0bb6177444983b91166228495688ae865b0c7445f83390a8e22e4033806500c6009c00d8025065a17748238687109e07ec457831703be21dc33491ab0a0a227444983b9073223f29bec4b91c951fb63f6922ea6ef174499952f5a4ca07ea041c03b0105059622381649e2b09d478a41b38a8e06ca821c5372085453e30a914ea31717f497a4d4f8c22462a66cc1af19b103260648d4e887f181c21f4eaf8a623aba43dc53310f54b9e34d9376a48b1a1c1999244a5a301749684d0d888a343221dc05b25cd10e621d86a50871205e2d6881701694dee1f4803900dd4de639386d326e301b4003820a9c9705941f18fef221200540028e4aa6c301ec900530d808e411297dc2a3053a030293bc10522e549b602983b49d4b140c752524984da0a74126524190921752904c13923e713949b284e2a33704e418b517582620c5a8b6c0d9013945566a6852ca2a7431c36750e788e6125223ec47908fa060a84cc6210c52093283ec9d1175940fe05e8419015540ae2c28d309f5300bc0b88b569eeb12041c64f678d1a45d214fc26d053e09327a1c1f51e47071c8264ef1856e476a76bc62504fa190a757c54f11293ab602881f49d534d4c93b85ec9d4f1a6c8b04e83875211ec2554acf83922b3a72cc689249134c63058d309ca74c341224e21835e0d42664c69926723322670c27d0491332623f926c82cf1a9c670819e82c309f4122407380e6182c33781610a7a45840cf81a302ce4544889416180e6182c33781610a821a9c710860b0a82059a3f3c03f1991059e33786a70cbe49c46cc87e70b4d0586039860b0cde05840b392710d4e1f9c710c2a521820db268ec1c904951f9e0cf81a326ee45443f3836a8ff70ae416f416782c201cc3fd8167054a0db41a99025063a07bc0ec832f21da066c07f8a6515660abc1698745225a333c57a41679ca62f2427587fb02c201cc0b3836b06e21afc150815b026e34720b3c5371d0629946e884eb063a) (ReplayFast.packedGroup 6 0x3754a5c82851bb952e602d82ef19664464097913b00260842659c00d001e32caa5bc28b296b005c6ee5485879a5212a59c445088e11242258de91bce37b46f7838309b228daa58d4891bc1524625784b92921172e1458c1f183a00a407c85cb0cd64d3c344821c8b9700a414585cb042d3f1e2248fc6a8af06bc2fe94570acd2dd60338b74a93b187481cc3671bc12dd61a6852108be06bc8ef8c1f183a52746f48c2d0a462dd426b81830bfe40e2a4ec45f035e52748ef54af8bd20932a4ec0c300b61114a4e497787ce25da941c0471bb6087c6ef94870442378406e8dd902a201740248de5004235ac6f782791baa37ac06a90b707ce112c6f48c2d08b220dc257868926c2375c0cc8467083e4a0c9b984e283331e943d090ef033142de222807d01aa40043818fcd1bca47ac6ed80211ad637bca568ddd00ba09e41108de102a237ac1f390b6a95b171c8eb83d2a95716a431f8636a953018406e80c0a94f01ec05280031bae0d6444e833d294b06140bd52a9818602b461593e900de08a46ed80311bba071c6a64d6380d20c740a994a3026e030c05992a7219e379c85183e30f1a1b5c61593e900de08a46ed80311bba16946b152a7818637948f5937b07d2335273bc7a908cd3096139910c8c670c241468307061e307c60e81cf0bfa18cc95492a70b9639da319c28d039e17f431992a9254e091c6128e72a94704dc22384451bce52866168de8a93f08bc1118de105fe37728eecc5f23b93f2e02f844500fa03547e583db1bca41446ef93db0df53f2e7e5949f1bbd3f2e82891eb01aa0de422294a11f960f1aa50c3f120a210e48f580dd0b5252846f581510e063f344bb8de11bb6007c11082ed1bb9528606a8445276231943d3549fa7b6111406a805f293b01f437d549b816202cc31b549980fa0f6c6f290511bbe4f6c6ec80d5088e017ca4953db84de09c413a8ddd27b637baa4bd0d71bb15256138844700be035c22e8de900fa524e37d8dd8a92304f46ea548d8dc202cc01685c707a5205e8a68ddd290e205a7fcc0d100e1358e0e392f4984b1474443479181ae1e443d08455184927364e68fcc841f0b941b1835b1ac6463487a40178b5a115406b948f1a6a005c1128de102a237aca3683e10f4a4454a4683c6802f083c00b873d1e29005e2d68455222a44ec1e380170169083ea478d3504f216b41f08deb02a2051c6f08dd505d63c547fc820ea91f035c13c822710530f8c41441bf84e2017422b86ed20f206fc3e9824f0c3e472c80785e90692270a8c2d1851ba95236008827501ae111c02f8fc6a9170f8c69a814707c237aaa44c3671bc5521e35f8ddb028a08846f0548587a21364a41c6b11bd952068c391708b6f16f42db547f8116068a459c4a7116622226e1c3db07c6370aa3ec189007a206a72dce99170113367058e5a898b1334262866aa8f732d42128c26a8f3137433551a9a67246a2a3bc68d09c54d7629b935ca8eb11d491a54738a8610da698c425084237a2641c0d119064e920e9c02d03a634c41dd547188c24ddc2e8802d07b151be25a812ca8db111c1f0846ca8d7038c87d54698096048aa1dc04f0cde19c4a1d546780a6048aa1dc37d28754e9621093a4a8cb03441f6846d210601baa16c04f2859518e64d843b28c300541e2451b8352146c0bf545f8d2e0d24335514988e64524287545d81f205eaa2dc475097949ce0b1902e8a33141c27f855c885310a428c93dc9cc711dc4804c3d987a398a91ac3f724e6143a762c6151f69395691a8e549cd3381c762818b1cd1516669293529d9b062c7044e5f9d9a397aa2bc5650a6214b2a2ac4a1077150fe23f852ea86320dc21e50e38a7e0eac8718d4ea78f00ac24290d9278e149aa13c02f02f22d5a9fcc61525f610147ed514b8c260ec48a54fcf81b6026a732c58503d6353a5c8cc2f0ff60144a134127863a0dc47e782cd063a19b43388b9116de049c7324b919f9e19b45c8943128a24fe4a19c31f15654fe6a28866d13652e467e782cd063a06f407f86a30cde19b43398127286622940d193f906d60d6c1b180db02be0d4c1408ae1018245c43b387ad287e32f4337866d173a1a8c3388b1d0a120e642b7855110622e42093c2e501fe04dc0a980dd28863f343c38c9118c201246138cb5084a049aa29c78702a53f3e3368673149e3f3ca28c6a31851513e18e83709f9f19b43398a648fe33f3c3f85429a8522912a26c3e3196d512e2038600a88f19bc33685e6a88b0f8c68f5431953e0c7c4cf5429873628ea732c66d0ce219cc7328a449433033c1138a1904e2080a65cc95f14ba07744e541bd89d61a8c2b981bc93f7015465c83b8837b19cc3368a652862123427580ff288e1a8c082944b288a068ca1489fb037a44f4339944d230232d2a26c66f0ce20eca0dec66f0ce219cc0fb8bf5192232d4066804f18d232dc0de871902c927ee9fc86a3034619bc876836d04c225564aa89fb03b626aaa22d43109d650a4a22544b81fe13aca23832f02b950fe13381f6a86350fca185449819a01baa23c4eb288e50a4a18544789d603fc3518787034615cca22c66d0ce63a6674c8a64a88719cc3379441808e4622a1fc4eb28511b96372937ea87b023c136477ba1761deaa1dc42d07754d0e2ba9342a873041451d4dd381964dfc2118dd2a86f03449bd54338cda)))) (q (q (ReplayFast.packedGroup 6 0xba42e38ddc8dc30834137827516010ba622f83d109b2375426884af26ca16a46ec8061041a307c60e86e125a216e42df880f1bde09e49b094b905d2375c6f1928306963f349ac9064960352a46ef42e9a6ca16a422f83d1095e13646ea82e91bc64b449b08b751bad1b862258d6b1bdd0ba61778e3d27e508363708ddd25a237641068ded035a06bc0d48dd51bc6463417793c2841b376422492d10dc2377402e820d1baa06ac0d28de31bae09dc03d86fa841b112496882e91bce1b846ee80bd041a069c6f1827705de46942d483d7106e12bc6f4807d212d0836a378d35160202bc1068de102a237ac80083e71bc908363708ddd28de34d4a4682711bbe1afc6ed81c11bae11241748de7017a0bac67182210dfa1bfc8448777041a16a41eb8837095e37a4286854ca91b375c03d918d089251bc69a92d10dc237749b094c521f551be58092d105d2379c3708ddd017a0fb41f48deb1bca31f486788970b5216fc25784cf1bda37bc6ea844904f252e49b08de3034e375a66ac44529192c063708ddd160211246f681af1bc606b46ea82ef1bb206a48c692d127852c066ec8b011bc606ac0d381af1baa46346f68cd51bd612cc09486ff1fdb1ea44034cd5a5a2376466a8d351602378c0d58dd5034e46343708ddd02a2378417593c296034b445808fed1bb21b846ee805d04ee1bea8d2c6e11bba01749688fed04ee446489d82ef0422004c87d4feda5a20ba46f386e11bba02f403e807b014a37a46eb8383034a069c6ea8de329723c1625783d099ab4b443708ddd19aa01ec001800d1bae06940d38dd51bc63c147f64cd5a5a20ba46f386e11bba02f48d28def0b7e31f46f2946f04e2377c9ff937b1a623352a37c0bd05d2379c8d28def0b7e31f46f292d10dc2377402e9119226e4dea8d2d2d116020ba46f386e11bba017405e82792232469489b822326f601bc6ed8de5006200141bd85a507a231a41db84af25ba326c2678dd4a5a303546ec4b018b520ba46f386e11bba02f41e983d7106e0dec1c284af1bd210e403e91eb026a37549688de3034e06bc6eb852f1bda1434580473980de00241e342e98dc237741748dd50356378c13b81a51bae01ec6ec80d5035a37b402e87391a6a0f8c7e3473985d237540a387388ee70f6c679473985d237540d68ded1bd615c41f084b1026a2c4a174c4470dc237746ec80d505d212e46f681af0352378c6eb918d04ee0bbca6342e99bb2035422382e91bc6069c6eb93610dc237741388ddf05d2378c6ec844701aa392c69a87731bd61b846ee86bf02a2376c6f0822105d61ce2174cdd9088e03547258d350ee637ac05787031bb60ba4474c1511bc11dce6ec80d517aa1b846ee946f0ee623a2a62c2eb09663784a4fc1511bd552366f78de9070635aa8ead207049923a61778de28ee706ac0d381af1baa463438f8dec8dc323a43b986e1293e37bc6ea80af017652346f394c50b524752a46c0bb291a53562e38216a93f5354057801f1f9a1dce6ec8dd50ee637bc0e794d48ee734d4225949f006e1dcc6ed549fa93e534406694d700da003490654d780b2527c06694d118ba43846eb827b034e378aa66c0371bb51b8605780bb0dc20852a4fd49f1baa23a60d581ad1bc637b447486b11bdd527ea6b94cd293d536637f878d0791535e05d8215003e02bc7e6949ea99b53342d485c10b8e37bc6f394c5815e40046f282e51bb211541ba80d507b653141e38de30f12069c0d78fef231a327c6f654cd815e02ec8ea549f817634d4a6b92050436376ca4f822f1baa378417d94cca9af17046f794d71baa06ac0d694831bc5535e2e38d3529b2535c6f681af2999536605d8215038e376c69a822f1bc208b46ef8367299b53346ec54d79bce12e4172812d1fde0592a6ac0bb27b123a605d813311d1534e29c84aaa99b5334a68c2e5277d533e1f193e8a99b34d40668de3299237bca628de72997171c90854c98b824842a62c27b08aa531425c8ded0352375c8c694c780f643eaa62c43b212e530e00883cb297f16a490847739a6a033405d81c710aa4a649028de70b5217046f784552122379402a85a525e91be612f82aa86b311841ec430f835604f2183d0511bca0c3c1838c1f183a20743358dd90612378c17280d50df2171c1ac83db1bcd1be613f86f9042d0d662d485c70b82379c6f7805f088e0dd413d83c70f1244543b9911906b201ec358833d1bae14846f650c5888a0ddc1fe4ecba18a06ea632c2e91bc6111c2d487390ec348446ee47399bb2035403087610b5216b46f78fcb1bd2319406e8ddf04e21ce475e4c6588ba0a3c67d80c11bda069c25c8dd700f6480413893ff1bbd1d860e0820d0e733194393432585d2378c110822b1bba377c14580dd139a3f3400f82170b52083e40e830b183e3074181866b20a237941ba84471bb23f2c1ed8de9078e1e247f7820e85d3376402f82e9088e0354a5f8ddd064a08ac6ef905101ba09fc7e68de5003e0dd41ed82170b5217041e38def0f121e3413d8fef29763b2a192c05f1bb2111c06a94bf1bba0ba463287390dfa1d8419254c18b824cca39cc05f025a43d425c800d231a37b437381a904e609ec6ef8def01ba1ce2632cdd901aa3192a5fc2e90382088413b8209297b1c9c89d8fef223252ee00690f4a90b37bc22580d70b5209bc05f84af290a) (q (ReplayFast.packedGroup 6 0x17149e94359814e01dc6ee828b0522204a03bc0a7016200741ac8227002e34d403b8de686b3112c02e80d7014e03cc6eb807b014a1bb43a0820f850e378c3fe8dd8814f173407b80f5183e30742e985fb014e083c31b820d01e60d646f185d30bfa37a42e580230182030c6eb80a501c20c341b2833d2032377c14c873b218e4a346f684db0e09083e60e8c1f01ea03dc2e985fd1bd216a42e4820f1bcd174e05383591bc603dc07a8c1f183a16dc9b3420f8b96008c10680a70182030c1078ddd014a1134a4593b48b97029c07b80f50056307c60e85cb101e379a2e5c20d014e0d646f1820f1bba174c6f780171bbe52a42e545d3841e377405380f701ea307c60e85b70c6e18e431f85fd1bbe37a41138d351f9637622e5cd35045240e226ecd350452089c6f083ff86ce377a053d2d10886083c6ee805d01e6375c03d80a50dce44643778707222a1e540538def07fe11646f385ad09ba0dd46f280171bbe41448328d3489bb110c26e43ff81e6375c03d80a50886083c6ee805d0dce1c1c3778795014e37bc88c911501c200a46f483ff049a0cf49468ded08be379c2d6837909bb522c1e343ff9bd237bc221807b014a017437787950dda1f4c2f48db107fe14346f6845f1bce16b430f43ff888600ac00e840107fe0ddc20f83b71bc9029e22180e100521184231845d1bce37b46f4850d251a0de40534359841e377402e80f31bae01ec07a80a500520d4c2e692d106b2110c230846308ba1bbc6f38ded1bd21e5428683790ba610021acc5cd01ee03d460f8c1d0b6e1734079835301ea00a41ac8de90bfa172a1acc02b0b9a0d642ff8de725a203cc6eb807b014a083c6ee805d01ea03dc2fc86ef0f2a0de431c820d183e30742f484010a1613742fdc5fb0cd5137626d856686b3173496880f31bae01ec052820f1bba017401580f501ee17e4377879506a600a460f8c1d1bda47fc6f4850d0b9617ec2f4866b08020de46f384dd06b147fe2fe841d082e14d429445f9983e30748ff8ded08a6113c6f38de906b217e4a3c51ff8bfe1af62238de68bff13641ac45cda5a217322e9c5e90b9517366f7820f1bba0174079844b1bae01ec05294928b970d44126420f826247fa0fec5cd0ba619aa053c401067a52ba052c0a5014e37ba052c0a504de00a410a82751bbe09ec6f181fd1bce029405480a304de038401482e50612375410b85a90b96083c69a45cba12243d46f28fef1c5a1b4ca678dda83fb09bc0528029042a07f46f484590d7a17fc0158c1f183a0b0c9a783d083fb1af4052826f00520fc49ec82c326ee378c18481fd0b96403c304909d042d172e01585d106b2120c2e580fca6ef0b0c35e80a50056307c60e827b1bde17442fd934f06b107f619e93d905ca029407083091baa07f469a90f50dee431c9bb845f1bda4a341a68dd6a6ef029401586e11bde17441e941fda7b202941848dd505ca038417d90f51fde1b4c3fd830b05860fc401481fd26ee37ba0fec6bd014a0074014861904ea36c46ef823d270607f4a6653d9814a09bc8ffc02904291af6052826f0052085405280a71bde2a7413d835b1bc518d61f194991a69029e052826f00524f62052c26f004600a41068ddd04f209c46f78ddf014a029c1238d2b0c69029e6ee82771bc6029c1a6802b0046007459780a504f237bc014820d183e30742fd86bd1bda1c14241927509b603f2382d457090e159a35ecddd04f237bc2fe8de90bd209dc6f180a7069a375c19e80a901c200ac286928d0e121e543bb84010a9a0de42578a371bcd029e6ee82711bbe083413780a504ee378c01180c100520a8c80740a59bba09c46ef82771bc609e46f780a304de0384014820d183e30740528365049a0b941618dd906ce17ec9a8830d27863752052c2791bde11746f484611bce0de42318ded004609c46ef82771bc602a405380a501c200ac00e833d165e0d346eb850d251a1c143848795080235cc2f48de51d46376c0e086bd006e414469a45f988ba17e48ff541785d60bbca5849438582250c2c553f380b64b44366800d221a09dca648ddca7af016c968920127061b3489b90bb21ca04b487a84af001a00548d28def28e2379ca5f87f6a7074b4460f8c1d26f6379462f806f07c60fb46f38deb103a171c26283d4a403016c96880030012001401b90f51bb61bfc877920b0f1a16a43fb8de70ba237bc8d2c44b04f6446289cc227227146361178ddaa237118410690ad850652a21fac4b300ba01f422492d1041a09c41fa86ef2402326c0c2877727ae375a395c4af0a161532393cddd1bce070405a87271fde44ec22a827900ba4b443958deb02a2051c6f08dd522320baca5d472ba5a237746f381c1016a1cac3d4946ca0cb4b446ec90ad23391d8613f82ab0ec2116c6f4921104be4efc0e78263282e49241ad8de304f60a6a3b0c5a90ec216a42d6911b1bdd38f61068dd91f9637a422d914d2952377414185ad1bdd34c638181510162378490282251bb92c062d48dd91f9637a40308b011a6237bc2d687609a6317f494b4b0188b608340608b011bba16b45bac2891bdd2c06106938290e310ec1e242e985d21b1e010887f1bbe4f6c6ec80d3070637a403e837b1bca10e46988445160237ac1f3846710e21b1a580d3db1bb2034c8e885c71bba054402e8de1221a089489942e9a6ca) (ReplayFast.packedGroup 6 0xf9c2e5c97d250637722e4c44902f2377c8288de525a20c1c2578de707b60dd41f9c3f307890f1e22e90ac860f3764011820d027a528c0a38deb078e379c1f081791bbe41446f28375060e37b425883c52176435a183c023041a04f41e38de71bb23f2c6f481791bbe0c1c6ee90511bca037496894a31c7a116c1769487295209bc87543c7828e37ac61683019bd237640bc8ddf20a203746f2843923d642dc4bb4179828a05e46f041fd896a21c20bcc31d22b501c66ec8fcb1bd20efc0a381511baa37840bc911503fa377c1808de505da16a48eb8071045634c46ed430180c2008c02490011a9a02cc0e380710456376a176c44707b631da0fec44720a2037435f89cd1bca376c17283db06ea0c9463283c682f31c5c6ec92d1037501c66f3827500c2111c02f92d1041a3c543a081510dda316c41c40179bce377400b8ddb292a37bca4787271a69005e138805f25a2110c0598023041a005c6f7845d08c637a46f6807d06f218d4376910d223242243669115078a524417280710e0634d2097c1cf29a904ae1178ddb0b82482a07dc2e505fe0bec18082f91baa4f5c6f140f38b02169a053c37b1ad50296030872480ef09fc03b8de7042e16a42e08def08964b44848407784fe5352011c0f31bce111c05380fb1bde05e4968802300ee375405280e1193503ee0978ded014e4b4401180f31bce01dc6ea80a501c2083407d8ddf1c9634d4a54845b1bd201f464d40fb81e6379c07d94b4814f008c07d8ddd01e6379c03b8dd5014a4b441448def0b5a52e46f18281296e377a011d2d101f637740798de703fa378c0118281051e377c00b8dee804712bc01180771baa03ec6ee812b05d637840fe8de301e6379c25a8deb025e37b402d80a5223244dc2e480a707fe089c17640a781f637740538dd700ee375402d80a50052115c0e0834d2396376c8f8824f20f2377a2e4c207078630ac5808d34825712bc09541fd80ee375425780fb1bba0bbc095c12b00ee375405280e121f6008e0978ded014e375c011820d00fa37a422d8523118a0302095c12f1bda029c6eb820d017e04ac03e8de9037f148c2b3412b80ee04ac6ea40fb850a029c6eb80fb005600740118029183e307410a82170b764d62097c0f31bce038403b8dd503fa327c37f878d037e377425c80a525a2530c09741fd837e37741728029277906fe03b8dd503fa0bbc0df8de283fb03cc6f381fd1bde16b403b8dd50972029407092d1196604ba0dfc1bf1bbe01dc6ea82eb207107f60df8ddf00ee37540798de709720294070828325a2326c0bcc0a71bae00ac014807d02f237a20dfc0771baa03cc6f384b9014a038406b81fd1bde326c014807d1bd206fc1ecc5fd1ce507f607980171bcd06fe0538dd701e6379c03b8dd501c20cf41a68de305de327c3b890a082f311742fe824d02f21072053c0f31bce01dc6ea80a500f607f46ef80d7014e37b42299362814f03cc6f38447014e378c0fe8ddf07b2008c10680d70b9a030403b8dd500f6057c02d80a501c200ac00e9179218e06fc1728365067a2cbc0b580fd0a1617220dfc1fd1bbe035c0df42ed82a234d2053c1fd1bbe029c6ee80771baa0bbc2e541fd83fa37bc0538ddd00ee375403d80f31bce0294070820d05064b442e694a91a6a18742238de105da43ea2e6c1fd1bde01dc6ea807b01e6379c02d80a50886117423186ef1bd237b43c68379097218d41e245cb81ae06fc07986bc87b3035c0fe8def014e377403b8dd501e6379c1478de305de111c0df41fda5a203cc6f380a71bba07f400b8dde83fb01dc6ea80a71bba505c0fe42ed85de522210ed0a31bd107f607981fd1bcd029e01483d9014e035c1768dde814f057c1ec821d0052029c0df421d81e6379c03b802300520834221845508a637bc6f6828d043a030416180fd090e172624188c487b34b442e094d101e6379c6f781fd88aa06fe03b8dd500f604ae07080a521f503ce03b8dd501e617246ee82eb1bc20bbc6f183ff00ee37541ec8d35025616a405280e10056035c11381bf08c24de47f78f05025106fe05281fd025616a41ec8d35044e01dc6ea80f305de378c6f780d7037e0a6400792ef0e7917262e3812a87b303cc17280771baa00ac00e802905d23f3405880b3042a0f447f98ddd0906138c17588e886b311246f641fd8256112c2df8dee825700ac1e980771baa0294070844308b237a403e92d1193600ac25783d481e703cc03b8dd508864b4407080a508b237a403e90fa81e700ac1e985a907a2029496881fd1bda131c6f582e91a6a0d6409583ed1bbe1bf47f780f321121b4c6ee806f000e08421acc02b07a207f46f684c71bd6029409586fd1fde42241f686d306b217246ee41fda5a200ac1e985a907a2120c25780771baa02940708c1f183a1124097807b1966375c6ee80f903f90d6606b937b0e863792079c02906b209fc079407187b201c22e4c22722720f660038208825701dc6ea80e1095e04aa1acc27d00ee375405280e10056008c1068c1f183a030406190fb00f6375c07c80fb101d03ce2258def0ba2085a053c2e5043101de0538b75014e01dc13e8dde80ef029c05f80f701ea00ac0148c1f183a01dc6ee80f31bce07f41ec8139043103ce0798dd700ee377403d83591a6a016422a802901ea03dc89f8c1f183a08c46f082ff0432))) (q (ReplayFast.packedGroup 6 0x37b422484cf1bd601c469a83ed0ae2525c061805912fa2a0c43c82052219006ea4b90bb003602d425780711a6a0f8c2238ed526fe0f246f78de90b524ffa0f2d4972176005c05a84af016201c469a8c1f183a48442d4928f09aa379ca5991e28383030c0dd40b5803602d46f38023041a04f4a5182e5002e030c0388d3507c607046f1830905fa37746f0822918561b348668f45002e02cc058820e8383005c05a8de70046083409e94a305ca02cc05881c11bba0794107c5ad295637ba0f2c017018601c469a82771a5a376c8488e2d1bc9070600b8dd9016a379c0388d3507c6008c106813d29460b94061805905fe48446f085a92122358c6f28de9255218cc36691371bde1dbca5391a4816b008c106813d2946005c05980711a6a433c95394a08037377c03880170522037a00bc1c1002e379c033801b016a377413880711a6a089c06b820d03ca379401c83e903a2340436a807d0e8237a422c820f0181079600b8de706f6005c6f38067003608340f283d323be03041e88de3051252120f2c0711a6a016400d80d7016a377413880171bce11646f4822708be37b48fe913283a300e41f48ff8838311246f6801b016a377413880d700e234d411381c1230a378c00b8de700ce112c67d8dee8383005c6f38023041a528c09e84d906b1005e1df801b016a377413880711a6a089c06b820d291e005c1f184471bde0a24060881900b241da05ac285016904be3058642816b006c0388d35041a307c60e812f1bce111c90785a90b8217142dd8def04ea02d40e0822d0462376c6f087912192215430f8de305f217a4358866b1bda0a6c6f4845b0a3e23920e0c0d700e234d41808031001200e401b87f71bca376c3c585a5038e1d048c981f8816b111c0388d3507c6035c685401b9bbe006c05a94cb1bb902d60388d35016a088c6ed92d11bbe006c0338059041a3084716845f08b211846f28ded1bd237bc1f4807d04f23f1a05ad2d11bbe006c03381d1041a308405a844308b211846ed8de91bde070403e827908ad02d66ef801b00ce01c469a820d184238b422c8de51bd200e40f2401b816a379c0e8820d003637a48a68ddd00e234d4851878d0dae0f8c968829b04ee378c1b38de1045230aa00dc01b016a08348a68ddd1bce08747b78dee843b01c469a8279064a088c6ed802584fa1be200dc0b5041a45346ee8de703a201c469a863f1bde09e419282230452376c6f082a520320d9c012801b00c6378c0fc81f51baa0bbc2eb832910c902d66f380b503a201c469a83071bba37641748def043a1e241c3c71923390ba60388d3504f20c9411182e8864b01c469a92d1105108760388d3508ba0872183d2110b8237bc05a82a5088601c469a92d10ec237b41838de3277e0c249be8dd4860f01c469a8761290502d60e88443017e01c469a86e9055637bc96883e3064a1b1424980b51bba0c1c6ed80371a160c02192c0711a6a0c946ee83071bb608bc6f080fb277d0c960388d3504f208a46f083671bc60a6c6f4845b29050c1e90587630bae4ee2180c3e31ff107961f48c8283a352fc6ee85a903a218fc6f782790b5a379c22580711a6a016441b8de900fa41920e8c1d104fa0aaa0e8d4bf1bba0a7412785a900e234d42f0859103a2379c1f181e505d3097c6ed41e58446070401b8ff903ca07f639086d483a316a4a5f8ddd041a20dc0e881fd08c237ba0fecde9088a01f40388d3500b209e483241d180ce03020ccd04f042d05e613a911880e34b446ec81791baa016c1748ddf27b601c46f781991bce16fc6b588370d8e37a46f691fd15e106660388def1bb23f2c6f4845d02f23754011820d033212bc25c8ded03a201ec6eb8e8f0a4642542af41d185d2377c9ed81791baa016c6ec92d11a0d06666ec81791baa4b441748ddf27b606646f5844708760744a3183c1212e0f6c00a82e51bca0f2c80085a902a202c410d8de105d637720e8c1791baa3764968800d14ad066622383e1096a07f4008946280e30ba46ef93db25a205e46ea805b089607446f380711bd651b425a819880e3379c03894b483fb0f840fe41d188960ba46ef93db25a205e46ea830103a23774183807d00f637a46eb8c2d106e12bc2d48cb32972378c17290ec860f1724968844b02f2375402d82e91bbe4f6c3778777060207446ee90b9083e0c1c6f48c2d0e563f02183c2e91bbe05e46ea8dd907ea527a0e8cc1f183a171ca5691d703a2073c1c383d71ece0862180c44b05d2377c9ed92d11bb205e46ea805b1bc21dd438d87130e82443478a800d044a4f0ca688ddc85d34b440bc8dd500b603741808def08960ba435f8fcd1bc2376c0108157060e379ca568ddd05d609e4a5e8ebc860f05e46ea83bf00e20c9439343019bb2083488d83c71bce3f2c6f442e9a0a2379406e8fcd02a20c1c0108deb07ce0c046f382e9295a15c42e543019bd60f9c257844b25a237640bc8dd5077e3f2c1ba88710602139a183d0511bca05e46ea81511bd60c1c25a84b31bce17261748dec860f37ac1f38dd908964b440bc8dd5162615c41748de71f960dd443883019bd2116c3704179860e08340bc8ddf20a2037418083c70b9237bc6f684cb08b613646f588170d7e376a180c3071bb237a47e58de7099e0c046f545c98a8e05e46ef90511bca0c1c2e484cf10fe0e0c6f58571295a) (q (ReplayFast.packedGroup 6 0x6bc38d81a300ca02b462d919708c60a3c38d81af033e01940568c5b22b205d48a240ad815a1a840328cfb0e36067c05c833928a2237c21e4339918a148c96d40b9815a19bc33686710d42019467d871b035e067c1d9833928a245640ba80b921d90ce60d7828f118a05d41b280b9865e0dc48f892e2815b019467d828f035e1c6c0cf81a301da454423180ad06ca05d41a585671d721c9c93886890c7a19ac2618572815b019467d81af0e36067c0d180ed22a2118c1ad8521015a073c39386a70d1618f433582f718b63b2430292450bcd02b638d819f0346454480b871b033e068c076835b1cc2153c6558bd280cb0a3c0d7871b033e068c8a88463015a02e48ac856502ea0d9403288d90c762182032c0650caa0cbc82640b98e36068c05c8cdf0c7e20aa05cc28f035e1c6c0cf806500c6118c2de80b90caa1c942b381751ec20d9205cc71b033e068c8a880ad0e562362056c0ad0e36151c650833901721824374903306e11cae31d91608e4f118c66f84dd26cd1c9627e942a8c7b162464980450c7a037a390c4471c951c6e29b853d1d711c261588d58887f19bc8a78cc882f31844079843f0392013413281788617116c185406780ce4d52382c17b030206a429346fd8846370237cc6f90dfa263237fcfc907a11bf64c486f9072a25fa37cce9113111bd608288a68de70cd416e46ed866a1fea1e5c45309720f2a370d087211e326236ac44f23c11b1e0cf804b03391b16078930a8d7b15542b84635866a4092319c60919411876307940c8bff03b40be45fb8096026a2fccfc907a9174e2a9935c8ba3181c96945cd805a0914125828911b90f260ef83c905ad172e014801d03f1172629f93068b6b18347d6401383e6004a28fd3131761137634b8852892718946784457a68e0b8221dc3ad18e90ffe9db939487eb0adc1959176879348ec2cb43c780a2011c0ac438b805e043497a4381856e0cac826435983be4942192c61504d90c2e1be841c860f06a495542ffa006502a17cc65b0cd20c52177c66f105d0ba61e185b4853717cc2bc838a850b0a941b4427d9b860fa46e5421d8d3a169a10ac6031b620e04300421185620784885888d03160b52107c4772831083627c91908417041495c849682230af408891b28413094c54782ce8407184c2d341e58de6041a0e7c1af0ac905e604c80b12012091a095c0db009a02747da8ad681f710b42f740b581da4e22054c0d302f101c622480cb084614340b487090e0e1e5436f83fb00120212018c50d0de9008e0d3819a803703546904017809e3532007c407001b181c84e4007800e0b9400793bf1bb9001e038801701be001c6f1800f1bba003400d8dd500e234d400b80c3004608340e780771bae317401880371bb6432412f9386800f005c0078ddd001a006c6ea80711a6a001c05480c304f648046f7806d0d9a4fcc96b4077869a47dc8e581830a6e51fa007c0070046083413b8de3001e375c1a691f7254a060a007c01b1baa003c6f082eb000e005c1388ddf001a01c469a80c318ba00e401b8de51c5a376a007c00704ee378c13883fe801b001c0388d35001a37741388277045252c46ef400d800e01c469a800d1bc609cc13d8ddf1bde4efc07d812b1bc100360388d35016a0bec006918d1bc1001e00384471bce112c66a400d802e02c40e382170d1602b40388d350046307c60e82fb060637848ee82311bca01dc6ef4007802e02b40388d350046307c60e800d000e377400780b505f60c0c1858de1046208bc6ef8ddb038e083c03b8de4816b005c05881cf0429004e15c82e0801f00340038ddd001e006c6ea8017018601c469a805921c2001401b90fb1bb60b940f2400f802e008c106807d00f637a46eb81cf069a47dc8e581830a3a51fa003c00f002e030c0098ddf0406003c00b80c300e234d403680030026377c007801b1baa005c06180b300e234d402c910d2232438497586cd2276001c2578c2b04160f0c2d483d71bcd004e006801b1baa005c0618071293a34d2007c00d00e21372006c01b1baa005c06180b300e234d402c8de3001a377c05a8ddd05de34b40098dda801b00340388d35001e08b4113821d1bb6071c6ee400f802e030c0388d35003637546f1800f25be3772007c00d00e234d400780371bb607960e3801701620852007c0711a6a016400b80c321c200346f1801b1baa005c0588003001e07946ed81c9043a084436690cd041221546ee420985de082210ec017016201c469a8227042a3772108c017018601c40368d3483cb003400d8dd51bc601c469a822d016a3774177882c816b4efc006cde3016a37740f282111bca008c0e7807d1bd2005c05693911bb60034172801b1baa030c0388d35043a377c87a909327a1087600d80711a6a03ec0a9421183ca003400182e50036375400b80c300e234d41f4920d00dd0796038801703ca037a107c1c723b9079600b80c300e234d402c801b1baa446487782e5004608349088dd90d1630dc9eb8dd7057e529484f40b585ca006c6ea8de3002e030c05980711a6a016496f8d2d044e376c6ef8013816a443488c90fb0d9a44ec002801326f601bc1088de507c616a463e8de6816b005c00d8dd5018601c469a800d21ea38b47f78de50da64dea00dc0b5026e02d400d8ddd24221a240f2401b802e02d400d8de709b2) (ReplayFast.packedGroup 6 0x13ac8a0914511320184031815301fe13f4452847109221ebc39987dd10ee37fc0139025109621b4433831f10b619cc08a85b506e22094447926d052217ac04088c904ba076430591c490db156418e9145204a212c75f84eb22822264030806302a603fc27e88a508e212443d9874f11420d6c436914d10b6076c3b0514d8ab20c748a2902510963afc275914111320184031815301fe13f4452847109221ebc3998dff0ce6045469485b506e220940ec888f05222206040825c90ef21dc2ac831d110245162838ebea283140c75f45598ab20cec031806100ae141c0ad513f8a6215ca89cc53109b944ce29991b4a237111c1e251198a1610527f0c6131fc1445e2a79262a02b4054168510f812e0c9287ec6132579363e1128d8ea1af1f643f0912d0e6e1d3c10850498cd60d3c9f048b588ea49ca052c335023a46c4052921d209222d427c8d9906e23fe635f8152814b047419a80a5023a46c445a86690952015415e865d19163fe401783a921ad43ee300828927c143ae1438dbca1af46c419a805503f2434681285e6a13342642f14ff9857622d2734c5751ff132e627e857092ab255465c4e559cd23952864c9330a9224b2528c2cd14a13e5e71d911f0a761e0a734ce69031a061c6fb4a519f2e2942862c601249142de1b1836aa15b04dc0ab50a38a6214e424450a18e6e095284bc081000d1ff63fe81051b95021e043846aa127183432142ed884a00fc1ed837505da1dec1cf4871918a15c2008d463002221c2700c07900fa3802848cfab209e17fa781d4d902513b8e7818e3703123b8a847c4450846119c043caa5010d42267c884aaa0f7017c22a9116a0ef14bc2a250659ab212a2827c6990cd641162438485005d40e62318566a067112c236502d81ce4f0a80fceab28ce169a7fcc7dd0f1e1fa42cb83ef044616ca199c3330d0e493a7efc433217d3f66532876115e93f2e1e18e5e862721240ff8312915f1174457434b834e0d2ca2e4f3187c63cc27e2ca83155a0f0c54d4f978a922922642c671190937b66f68fd89edf042c0cd4f618c06190a7a2c44b23453d0e29885510a553c7e0d5836a9daf3b5c0cd4f158336068c29b8e609e0b3fc49f14ed7a54a069276ac6a50ae5071621e81c5086d3af62ba9260801b10340064e918dfe1752731d4190cca353a725c47709f2129271ec1a902fd38b623b84f9094a320c8ab837b26c9384623b820d09f2320c6ac837b094937be0158021024537b69b292e49bd70dec641418f82c649dc80f818e9bd3058c239902d27910be617c828b1311378e99c8de29bcf04146ef4de5a006519a6f1c68d21a246a265dc0c51975228e23b88a29bc316e463e4ddfa572200a0d8c0c70361377606380869bb7199c3a04dd985620d626ebc3990415335e0718cd69bab125c91487609b9748a416a4dc38a9e15ba44ac4cb20de22526dec65d0caa198c33491d49b3303d41874d638e0a14b2400c4750a9212f23dbc5d717a51b2627c8c2d07aa141428186c918562f4a364cd630a0613e42828bd1185a0f4422f8c5d09d60ab41df8b9b08ea41f433c86c9097a2d743db900b10022f1a364c4750d91358e27c83d1185a117c62e85050a062eb26acc10f023600ba2d8c6770b61239637488e49a6b0354a364d318ce2398a696c409278d3486225938a9a1b180c9ce4d078d363662680c591221d024e2c8809299e311349664cd5884243124bbc65112ed18ce34b86328ee7111c3b94cb38c2a3e2a5e0c2611781273606e89cc874b14fc1d24c9f8c1a3f12649c0c52795320e27c941098ef11747b74c7589624a8a633c18725893196197939a8243183c0904c5d8a664502615c60327f5307e23b9404834b069483d4c1d80c24c325d8c2c326a10a7e307829e93d3112c4f44b758c164c82580c683236d2a3e2218d0c94e7180c76b458b8582162a538c60d046929b60f3819694d330b421e44618c02118463343078a460c1a530c0512089295e06390fc949b10b48e3903d1c7504ae133812a9473113c2108d731c222022514c04f06fa10b41db4a138a463f7a4c6c2890bfa441a4c4c65b1e3d09f613e83e11b8509f613e83e707da36fa13ec27d1f2d25de32c86670cbe17e210dc28b0435258e97b9004920b047410649018c1e3f82472c8e5023d23a634083c30aea081c2d948e58c2a241246fc67f2829204e4098a60914f0724739487f8c1e462409048658e660972430c08b01bd2156616878290a71a0c4224813902629c241cc61524e120be2ba92c6905b13f4273481987362064984482b8ce222aa409c81314e520a61038f589027204c342883e903348843d748138a0e28a440985dd14d1204e52688131472205e29d85729027176c53683c30aea19f493087d90faa16cc4b18207248a284a3fec105092d1e5633482bf058205ec8aa418f820a063a3c8c3b30772013c7ed478d8b2a48ec3b0478b97c6186c5f245b18af2186c2d846378c020a2431b47818a7e12923bac05328a91dc66e88eaa8edf15fc480476185620b523a0c315062e0a2c0cc473b8b421782395c3370e4f0b7432e86948e4b15d42c9471ba2da054a374c607120918f61ad82bf22ed03ce30280f28c770d5c4ec43c7826e415c1e393391e8516f67919394898700fc1ce878101090ce61c780ff1b7902e61999212815b06b42b2406588c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x453a9e5c4f908ee1e02963c5790c364b1a95dc6130cde4aea9e3c69925754ede3c3905104d94ed61d59132a7630e9c8c953ab8c224b8a9cec1df26814e467ee93ab0c854aa63178f8c9527035454951fd8afe4aa28bbc60d23f940ce2a19176914b1a64452480181ae40ca0e9c6791001071e0e381d2a70703549c14721819a1c8242dc69710b521de0d38876a1d7155c65c4d2d8a6a34b2683c69f1a0d380603d8e009b330d24875447b860a36621d2c47b07494e2e34f8043008a068a1c5c38b03f5438602c90e0a34b1a6c8d2479585861e5214dc61b053501de0d38076a713118ca2b4f4584ea3d12612c0d31849074e00f81d284ef09dca5c48b388fa22ca9c3d07f27a94e0e22393b0971f0e547fe8831171d4df6307882aa6f302540298440a56b1a243339379232549fe333865d0cd20e3495a85d4a4eb49d420b80bd111249fa1ddc05307754dee3358c5f093649b29bcc3cd0ba94dde29e909501da067a0b7c0af02dd4db61408b60a2bf06bc8924ecd84ce457a763c15b061e14ae0ae80eb02b5018634d806082ef05dc763852b0cd23882763c1770a59395e72b93f51d9a3b1a916c47324594d8e1a581a711120b7a9aecf1f06d606bc2745359835e06ac2735355816202bc059836520354d46028802ea69f19142cc5349a4ea46e29a3d0f306d9156e23b85330a4e14b4935855b28b94ce62818816a643057c03f819ea62702ec883530d8562202a985c5311ac54bee15887fca5eb0cd41af8c5aa5df053c1b552e5811e10f296fd1a306d903de07b8314a5af013402881a2905b04dc41652d38906482274ec3a91d394b460af910aa59f0d8418852cd81764b1605782aa9d3b15fc1d88e9c8aa714c42a9856ea57b19bc34b8581264d08e611c8216a5730cbc1b1813306214aae0828a48a4131a34904415980920562954c5831bd948d62bc9234a3131a6c8c452a7a3ce0712951c5310d4d4a3e016802103f14a3600e809ca50723ec5d2527f9c06116c93a416f8a6e05bc92e527588f214cc939cd6301da14b209dc47f0ab604ea4aec94712b9479e05791e6a4d719c434c84790cd5498e91190f29d3b19c474e91b4a4b300740488f14894f500c253524f857e0d6c9679328a483153c92c49f593ea45ca8bac2c322e9477e2a89266a29b09548918cce9bbf04c40174dcb86c60302405c471020a372c248432b856e4994195880b05b934be2408c7891932cfc5468d2f16562b1c59993c112360acc1ab8b111bbe28b4464914d23be40ec16a514da29a478618e9024a29b377c516835720764ea26efcddf164214c434c86730b6a13745858b3d0aee50043b387d70b25377e159867b02c611cc8ae87670ed61f143e585750aee377c87b4d2f9a5e2caa6efcb39229a2cf2697cb3f166634bc8e58dde9a5f2b1c9108335145a0c7429e8a8d06ae49048f0815f1a5d490634c91130c62194c2e9917c9bbf2c445639221066a28b418e8b212482377c91384eb102e1b2a920cb3f16662b1c9108335145a0c7429e8a8d06ae03fc0ce815f23c243b4889522788e627fc8b948a389ea228a910c37106d644940d79266a42713ac3e4520f963e1524589520d89ce13841e68836a403025c2a1819ea30b14ec8c2462d8c5618b40605159a2b242728ffd20704950c6e965831aa3fb0aa432151eb922225fa030c9010ce2150403049f582c627d28f1c7d90fc648ba71ac1db03ba28926a4cd49084610847184d499ef2109471a46fd8dfa10842128d48929f253c4ac51e1958e477c89749239246489a4a7c1e1129d477e8ef8a2c9d2319943348e90a3bf07844f151dd834e06728e5c5412691422606d809e804f009c8444da7804e369a848c0272121413e013904ea08b009c8225065804e4192708c0271c2129860138a609ab3009c6ac4b57804e2d5a6f1c0271bc511860138460878f009c1e34795804e1e5222bc02708ad0e2e013838a8d8b009c3624589804e162263cc02718f110fe013843ea037009c80d4493804e124a00bc027002d47160139390a353009c8d451b7804e4fe28dac02726b146ce0139426a28f009c8a351a5804e49d28d1c02725f5465e013936c9f53009c7d44d4d804e3532664c0271991340e0138d02a327009c9a35019804e4ce262dc02718b52cbe0138b2e9843009c6104fbd804e477a695c0271a5533ee0138cfa9f77009c80c480b804e202a7c8c0271f753a7e0138fbc8183009c060402f804e00ba74ec0271f21394674e8e9f097239428c6c7e5258d462629e863109ba024a8c2c615243145de41c86e91a01456e04f80db0c85456661685d4a2ab19cc26e4b45968a14aa8a8c615194145361f88c2aa28b161c92051418a864e82850c0bb015e0aac6324f199e3248c27b7d24516513c6685087e09d7f0d4c1a04e87805249aa6ffc163010206426aac105203e001a255c3b124fe12aa46cc0a124a6013407946cb96221b2c599458f804e163a464d4351621229629a8acc914314d4206860722c614ac7db848702f505c60b88f6e913318447ea488f8c1a3f5217dc2fb277d21de1a6817e8dfb1bf46a2486d86ea0e72433c15f2221212e308884a90b7181c425c53b243120ee3068c84904b08bc1148f188ab336a41108d9a80c7087c5fc406189ba047a02bce871aaa088c73d402780ae156418e9145107623642ac831d1d7e) (q (ReplayFast.packedGroup 6 0x2c8458e85491ae90f2e6d18d3f05da3692190c2291c0e3bdc77d89e51de90a6667f843307961cf46a2829906420bac61b473d886636f439e43cb8866504c7048d451b12410403c81bb0e2e1c4c88a90ef209e0f2c61bcd6f05da35c21e5c3cb186e3602827c20500353b1e19b85d91d663b1c7f143379f4e09542f38337172141066e283db1b993f8e19b83709f4f0cd48f883709ef7014c1dc406d84e201b26d6c335209e0daa12ac33506e20cd46d68255054a30bc67040319ada36ec6da8d7d1a8636dc21180309e930f8c7944dad866a36b41b84eeb80a23f8c3358a610b0607e2764c6990a624862703c0cd233a1c5c89b8c9300de00e471247f98b4a1fe26dec2eb1f4d36b612a82a50542441a37dc0c70df50a663ac875d21ca1c5c7648d6480db033c1138299234201b2580c3351e19095619a825516023bac12a45cb97422e242768b3c8867381c85a425584aa10cc19a91bd1a71095612a8be48867172c19a8c2f272a402c2e586f30576199c32e8663066a30bc33984331b792ea62838b2691031ccc44047f997520ee22e5c255167609545f285cb059609547bd83350bb236b41b845cb9e92179c2e5906320820ae43fc91f725dd418e19a85e70bc21a0c8059059866a499415b93b902860c5a7f2c44108313d260f78dbd9b7a179a768c67305b204347684f398ec6418c1b44dbd8a0e09545e744338406184c3539249009e10cc7ef8fa5016236f2788c5c30dfd3c365808eeb866a486a6cec33506e11d7e19a82e302320b7415d8eea8e7b3824190875f0da61d7438b81bb286e4b22149c0cf04e20a4c39e913722764dc2170c25f1e71095612a831d05c23674580c2e3008a212e82c8fcc85c3095418e8d9d1a520b8418e8d3885c3095418e8d9d05c6046458085e50bce0b743318c2f1a5215fc284837110960b848054eeba7560e9c8cb4ed18b86387e7e48fe50dfd367658085e703de3ffc90e4d3982b63c7c0b94b0184aa0c74580921b1a7108c6118822f04523c326c9cd951b3a34f46c68d930b5a0bb26f9c22f04523bac7098f111da2062468b4d779b2a0f6c6c940a381463d2411483271aee1d6401990bb1be6386c1e58e1e9e930f8c7894df1a2564f9a580c255063a2c04171872b05ba366497740a3806e08bc0514b019d66095418e8df1209e04640868f490bb242ac05982a30b121ca40fc802d23b22c0285acda307b63692855c0251be1429e61b8beea09f0b7c23d81529e93095418e8df11d663b1e7a491bd1d8d3d262f081ed03e607bc14082ab232e00ac0578ad70e4e168c2cf85a50ce63d226d6cad70e4e17840f985a303da07bc2cf85a5063a19cc7598281055602bc05991971b5a00ac7a4c6912576429c09e8ca102a60b64827866b0a8a0e2421c4e098452381e1f483e31eb935166a283db1a8d37c6a2782549b5b0f5c13e48ef9b5a0f6c6d740a3864e1d643af90cd0da623bc0368cbb0146381c6f88f491c113e9e1f490749aef0c9c3af86d311de32ec6bb4ec9818e06ea707c05300aa0b8a69cc72b029a0b8a69bd1db0a5d338e69b8d3f19c634e26bbc3e31c1d35966b28d8519c635da751cc0907b6303274dcb9d0a922ed267fce9b215532561f683e11b691e2e9948ac68b7726441fb89a884ab16ec3938c95167e487419a83711d921c9c4a68ba317164b1423884ed0cf203fc086811919fe1e2c24887af0f561f74399912d1d4609545ee4ec99d9215c264acc950b750b8619a92b303de0b8473a8c2f1ce532562758727243a0d4c19a8371167e25345d18b8b258a11c407f810d023205342488c030f5e1eac3ee87330fd23e9c8968679192a3a8c5ee82550c323b24359856f0a9214c45df42558b120cd41b8829105c2283c85a939503b2095285ac3351576500457f82b9185e1fe4989940b0b464862170c3352566184c0f782e105460bbc1da837d1fbe39d461790c49d470e6475191ed055a07643794c95974619e459f8c9517c51c9e19a8371248a141c39386bf276116ee2dd8bd29d4715dc8e645bb866a16ec429862f253e4bb47c645bb866a19cc2758ea3272a499415b8687029a050c1b88c03062e482c2dd85d90cd611bc5948b7f106a2f12751c93d1d660cd475190b5066a1a0c339912b27ce4b540868119029a0dc4601858927a6366437f52d5866a4b529eacb990a922eaa751c2b9185e0dc48768ea2a7a719cc2ea94210ec619a416e50b5866a42d482082b9185e043408c92ef06e20d7c751817d209f19cc34885e103da167c82750b58c5e178419a837120164b54959861303de0b8415181190bf616741da8e7506fa431274dd0b51d3544ae05f912aa5ab3acc9628370a553053496a4f7b9ef6204a3c5c78b25513dee7bd8be509d60cd465590470e56486c9d8c3351d8e48727bdcf7b17c94b163fd82e326c62b5c2664f7b866a4b14429872b0bc2169490d8f7b16754b162838bce955f0e64557916ea5770cd49ca9265056e07b40a192ef26d60c5a8edd1d10719402e1b8836b224a0a049624e838d324aea732d14720323b6a013d0e3075614fc3088e83088201340138e65013202cc20e900aa36b476c2c491b49a9f438c6a7810f0236451a170c2e103de4acc16e811927614f462bc88329cdb14247aa44a98cca12a222bc64509290b860f7861505c2115c3338e6c88af07bc17084570cce) (ReplayFast.packedGroup 6 0x3a7c27e810d02b615c426d8eea80cf0cd41b880a305320cd416e8025248e0a7490e85e7256613f40339359081d0a6619a8c2f2015073627a90f88147009465583350146073481281f38d36198c16e86971a3907360e683350146198c16e82df0d32198401285e703de0a6405283f5026e04342de90f306c6056c5848563235a0f347c841ed8d3e1a6434e8697015650247f241cd866a028c33182dd05be00940f682990d32195c34b8661039a3fec274845b03e64d1a0f6c02519560cd4051866305ba07a434d900a83d307bc2f341cd81563044879876305cd028e0128cab01464e540e681ef03d200941ff8f23056e19cc5ac838a839b009405193951e46028c01283ff272a2f4c2eb87290701028e6ce81ed01460cd40e688370d120b8c16f8ad708151a260e68bd3054a028c0f680a513b61a2402888370ff210e2344cbd3054a276c0e681ed106e028c19a82dd0817019c21c41cd97a607b419a8025079e3eec78f8c7717a60cd415281ed004a0f3c7dd8f1f0d1219cc3af805105b2102c0fc81cd02b51d7e0128689054a0a843398c2f05ba19a49f041ed866a0dc45e98335004a07b43fd82df0cd219740f98283a2560daa0f9d35d1f7507b65e980a303e60cd43068f8b054a0a0c02882a10bc607b48cb83a70c7e2374428440b85b219cc74f810d1dd50a0e0128c2f05c60b74334865d09d20dac9ae912b0ac507ce012833503e60a0c16f82dd00a23ce463c8029192a18fc1b84283804a1a24333837106d618fc9e941f3804a028c19a875f03e60b7c0288c7903da179a0f9c33501461d7c01286690cce0af415c85e703e616947c88f7508160a0c01286890ce6338ca10836e99c737c41b742838cce179c2d28f7508161d8c64a828324fd133667184cc8ebf1d7c2f34c798ce60b64362810d18f1337e0d783648147009465580a289d3337c2744ce39a7608a472b40a381462f4a102c20519fd337e0a184de81470cd40128d9d054a028c3469395274e16f42eb905881470cd4051836a987f18fc23240a3866a367461f80bd224a1fec150840f00a20aa415280a31ffd325634485890ba931de7fc82e2987f0cd41b58c3f1b3a0a8415482a50182029401286731a0606bc0d38c7726e60e0c7f99386987f367415082a90182029419a802506d606bc0d38c3f18ef50fc2a28641243130fe19a802505420aa4060937326ba197416e8d0323e1019e707806684ef035413b4c378aae15547dd438d871a34ea59dc67f040e2cea2dcc5bb137913162dc84c4839b07342624c218d2e161c5804b3b87ee0a6a3acce5f1a760f7c70680070eb2062472e4b019cb234bc01749e5906e4a6c6d84915a52618da3adc3e907c63dc23acce6f07be39c2395c6970b0e34c2393cd51043e354a2dbc0a70c85156601583b88797129435285a685170a2c9f24025804a0cd41e5921b05c5009608a8024881f4e5461783648797009408a8dac804b029401243a18c4245121c6ce550446395a038cc9500e10e26301862122b10c861908da084ab41d41f48254866f41749058368864f0a04155429995ae0dc212ac3db1ae1081621982251c1223ba0fece091aed078e9508b3a804b2c0419a8255004a078c3798c2f057640940b0837081470cd4152863f0392389c61080a3232d078e19a8dad204a0dc41b580510c7e07248f88e27232e4bd4051c40f1b6100c68f88642804b00949ca8031276101c67c183e31b7100c612a80710bce19cc34b80250de6197433486050cce0cd461782bb2362046415e80f31a9a43ec2f28db11b3a1d7c7e7824f005e0dcc1028509243a4c2c90c856926c62cfc8d881430bca17042d485e70ebe0cd416589bf01464aa40f180308147028c14c4071804a46c408c86f305760af43348335185e095434b872b0e4e4bbc9b180710bc21814079802f194235341d38db10a8a337c2974071804a46c439592ef1fc60a0419a86f30576199c617825500e230b42df86010c120912038c5a9004a46c439592ef1fc61bcc15d939527e20cd4617936302861c9c32e8119057a199c33482550baa18ac0e7900b049e18cc017837318ee14bc5e08545083e01c44be920f03fa0bb67978dbb04463d5a0fec825053101c637982bb272a46c497793f102860cd416582ed2552078c6be8db71a8636ec0388d6c83c703341908f49187e07f40f1432187c63d42176c0a305320c9c3ad8759224e43946b28ce31bba031c01e8089031235e214cc2990ab10bae1108da885330a641108d971ace35e46c180711a790a666c68d851a7e51f46bd407181ce06240384025866a0092102cc2d0b7e36c2012c2550d2e3e9c19b81ed03e6167c76385e5232e08140128d38840b1fec15c86731de21a2c8489328804b095419b8ec70bca3e9c0f981ed232e0dcc34b87fb1da216a42d1859f0b4a07bc2c882cb09d614240a1885b06e2487490c85690a62028475093bd004a0d340618299130e0bac1028d431b660bb46da4205859616a41b982990ff603fc15c82550d2e19cc19083890b6e0e341f88a8b040a0f2c01c806f0d9e1b4c3be83a113ca3b8c8a4891493cb27947708e331e02062463543cb9c623dfc7bb807920f50e2619083730532504c1c48a8d040a0f2c39ec4451f3d0f2e70083cb1a923e8a1e5ceff0df638c2190cf511eae27947a742eb8b520c841e58a8b05d6))) (q (ReplayFast.packedGroup 6 0x75a6b0c501208d2b369a68e9c8c57161c31585d5159a117c6b04fa38a6215442b74eb383c23aca41ac47109da20d26f6caaf15c128065008b9914c637b459449fd964a297c5ca89fd1bdb0784557458d8b1a37b27cfcf3307c635da538c60d018229c40e24ed182c62b1a38dcb4907862d921d2cf1b281a1c6c2a08117033a290c77b83a50f0e054c0d2835b1da2047a046c60d011a42f2109c2c1042641321d0cc2b185a0e821c5c53d1e42059c329838a9f171e1c7e680490881377e345901926de0c541098dde9f0703048d1939e9b5b0a942f34159826e13e464185e31b5a0f3416090191b2a35640ac4c4998f62fd46488c4918c118e605d80bd0c7104ce09981529ee30ee47bd933a9e9300f4316c0c719cd003e316800e9e73181c7ed8601011a369a207c40f0c013cc6089802e9de3025c30a91851a0e3f52729cef11ca539862a18793033e042c7304f23a14a0daa78fc3d108be499a786cee314c13bee30690109d9f195c7674ef782264cea77ac40d20853bc630390111de20d7c77a80b3011a0aa406f8c5b02961e4a77ac35f0c0e340c249944a9de3150c26e865506da0d44154816d0c0e4044249944b20353bae2a18097033e18542918fda939f150c04b819f26ee44f47dc823d139e06a47758183236e0db24e7d163139e39849774eeb835e45f2729d35524420e2c88881a91ca53b8e016930e9da3090c7d44d798352499a66fc90d1af2060a2e8c6150a6a103445286530ca2149c86c85d103524b94249462591ea189411e911319be4bfa766c6210bc508de11b80c09d8f1de48594eb3a1ae48c265fccbf24913a7e2a494749d3b0e6c24a4d838a06360a748c1dd04b539c61cb87089cdf22cc1b84b599fd620dc5ac48d584421be2196c575065906e623c81b885cf23541734e6b863e4e72732c02b25a5381e1138e069cbb1a5c87d4e318a7a0672707d1652091383606a8fc69c0f111c7984e019a0607fa6f8c1a301da39821c5d1df0715377630c93929bb719c434b86091155371e1978e169adf494ca0e809f226635ba6e1d23b257d36f673e941d1c2d36e613a90b88adb13f42b64dad9906171c8264da9826e503c8d584fd1fed368e337869908f221ec2c58e9c8e8304e43a04d9d8196423a6bdc4f91af5365623b84f920c934de238883296b31a342988d37112a4902380c70116b236526cbc6650cbe376a6bad329242235d26c4c477075248241d883a91cc9361640285ef08c9360e9a491b910f60df493a4d7b88ee455c641813726ca47f41d483ca825711e4299812a94871504521471b8a820cbc08b819d0346069438d4d79a51a3c82486c53d24b922ce09b88b309fa24340ad4d75a5960c426b7c5390ade15cc27a88c492871a2c0ff8d69049609247d991ff03aa02fc4a192f309aa3a426b6c0730bc9156e3468477112a376c2ad4d67a7822f4a6b1ce2d0a66358a6b2c56508c6190a6b1c47709f21a3409b911c9a8b0d6c8804d378a62445a459c4fd215904ae459812a9a630574284813702a51c1673a87049977181434b866f22c12d162988dc293ff04144ff93a890cb21943a540878196021a31bc40d0ba214d411e863708c602f45a247f18fe232ea697c2791b8d346620685d129360712671c68d0cd6139417e80aa997f17ec058824c992b027c94b915a990b2d0c04089ee990336c412280bf252531e634b8c788b4718442d14c798c0a16042d14bdb973a2ed45ed93f716c531de1ca902698c73e440794c2f89f2465260ac8ed132202044ab4b598e02369410f8dae959b161c8ac49c596c62ed41fb8bda922b478c91848ef809a3b3246ec16313890cb633f8207065a487a3f6c5770fda4632013d3b5004d1fee4f9808116911d8e5c0839b16b91d6e3ad88ee8b47168c2d3475fa4e6105c86180bd111214a2365cb6f170e0f0c588429b85361b2a394c0bd02fd1c1612280bf1229045608a8b688d7b27bc5a1808112551a267068e6b000d174e2cc91ed0aea2f822dec02f0d8a03ac2714301806e0c022d1cc5f18c5163e9c08098881f118c31b41f38c0e07ca205c58f24d50ffe6c483e925910fd659e8b0b07ee2c821c5c5d301810e0641b8c810c0107e6276892a83df20dc0fc802d03dd0b9e747870482e74cbc0b942e388e62e220f7c58d03dd0aee2fe824a85370a6c15d8b84857b199c3348c2d1a6e0f5215dc39507322d8a14dc39707322d0a14cc69715990a0e34c92a283f30f4c94d8837017e075a0f9c697190907be301934b0c0107a66a6934b042906e601585330826358a095ccbf0a5104561cd8b8a804b0cd401240a38c16169a012cf0d0049019e7e484e4804b009467e8066804b019c0dc8067066a028c812802503de4c42051c067140a0cd41b88067066a028c339811505c6168c0a9812b1dad045608a8066821b19ec103829a8147367403388c3014604349478067066a0ae416c9193009a0a0c7dd802306d5043603388c301460b6415d81f9009a0af415c810c804b009465585e6821b019c2f38f151d65028e60a8067866a0094051924700ce198c16e810d066a07cc033410d83de4342033c06701460cd401284fd274d019e19a837100ce0aa415080a3066a00941b584fd02b61af468c4067866a0094051924700ce07a40518335004a043427e815c821b019c0518335004a19cc16c80511c4e) (q (ReplayFast.packedGroup 6 0x19bc5e9860b1406299418e8073127e00643468103179a040434c89b30452076c5c0834b026e18f40828d971fb24c9c3a5874d203e1fac3d8813b09222f44322861b0bd9040e0cc81590bae2f1a080c199175a05645e38073127e280c532831d13662df40ed83c717020d2c082880324523f6200cc19917a605645e38073127e280c532831d1736175c00c89b303b604045c08bc910160ac47508af48203182ca06401983322e6c5d6847520fa2f4c0ac8bc700e619e449f8a651406230445e831d179a0f0c4d98b7d03b62bd415881630a221f1c3e687490f721f143b68fd9098215ec2be91710202040c00c9060845311fc346860b0cde1a64299822924e2156c44a82db1b2e12ac664413b8d1a11fc09b8d970c7a07bc72e92110276104c208931b1f7633241b08fa700ea34c21e3cd7b09f20f1a1a5c60b09d604dc2eb91fd1cca407c0ab42eba0ae4d7c567841485770aec77c42298d3221ec6d18d88843b08a41f741998332176c2ec85ca8333066418e8ea1043a0d848f7421d863a0daa0ccd0470d0e19b40ac831d0332177410e8cab19163a848658b5505520a84320863f278e14641a5851f22ea0bac3c3814d1e290bae17589aa8a3f4dac3b0801f25ce1a7c04e819e869732ac99591411dee43747e6851f11f6306210ec31d0d0e06642ee904702b232ac6458ea10e0a0ecc1b5837106c618fc7dd9089043a05340a391d7062e0d2c40f421d82b226ac343831d126e08748ba817b071a37bc6f983d51b2622d421988248e0b0c740cc85dd02b21a1c64590471d4232ac336836b06e20d8c1548fbb126e1c1434c853519d91c160ac89ab0a3205fc382911f029a475c40ece550442395a382c15913560c74175821da6d60c2400f80292581066618e904709d61a1c336815910ae42dc6558c8b1d42432c5aa85e10e0a2c247e1836107ae159415594a901b6238c10e8699278e4a942d080ff1362066445a8433165106660cc846f14c62dfc2488bcb15e62f3c3d5867727a108762f089b112a64dac40e87611cea08724a9d3d50461238e2a1861102cd22d611082291b2522ce2a188e28e0b19b4302914101e616049e3870490af0c7465586871916411c75090a1289e2c241b5866d0bc20d847e194a90556036c42b88b303fd215e2b283d70d0e19b40ac831d02fe22d46cb815310ae37bc4d8841d12a649b42d3869d0ec208c46f9920f1b262626110843292a7184421e901f0d3e4ac245ac143061226c41c690c9046122ce07988a51cea091242bc66d0d0e1a5c3b0898927c1209671a89de85d74a0c118c231104a0baa3b0c761042d207e40f8e55126d1d8674381988b972f140acc02502b108961fb8e4883af50740ae415982b208940eb831d0683409453a4159844a075c4e98159063a25940ee8a2d278229147378aaf149d0846944859a83af0564112831d03ae40949e08371137e2e2c0ef8b3f11662abc5d141d782b2089418e8c7f03ae16440fb8f1b05ca06141b8853d06d642dc8e5829106a60d042b782a918b633ec2a8845f08b63c8466f8c9f0f0e183477d8f7117ee458476785e3005617540c183091891075e7378f1b04221d8434583a118fe3c6c9e081d70b96215a0ebd2310fc2075c45a89531bda2b6a4a9c5770f1a3acc50048b5926220d4495485795fa252c5d0930d17111d862c885e2880f2bf44a58ba1177a0e9615888b4842331fc78d8aff137e283c4a693c1171604143b0874b0fba492c1cc8b3e83af1db43a787371236278c1088ac682b308945328b71044a0c740ac90cb216e409478d82a105523eec1d28c7f0522280c5c089b31e322f44301849303ae0fc42088407175a39043b18b5d24963a143ec928909d640a407f850f215a27421d2d0cb05523c6c8128541022e290c1d2819d0c1a11f44ca895282b32dc4112831d204a3c6c501893f136631fc57a8159170204143b0874b0fba215c92541598b220564501893f15ea3acc5e8859113f934de4a5810517112ec65c38105129127f64fe85e288fb3eac23e4b7d86b635d4345924e96e308945e94b6b820a2662500c9ef020a23da4fec68b074108969228224939345844e0c64106e125760ef81dd13810896012822523c202e419989b116fe2e645318b29125b077c5574927878645bc73487ae91fb29245578a3e8b1711dc2c58e108f7725744a381dd13910896343866d208e13ac6558c8b004a08948658f1b140223f42ed8641278e1eec4fe857511a619dc3ec87df0f62249c5898a231a6e2afa493c399155e20c45c647bb95aa2dec5b58a3f161a2dc4158857525f21eea47eccab11f908965008f1b208e00943438c8b195613ac47e85db044a245c5898a23157e4c345864225844a0e642cd87df0f620e648b78497255624b2112c59103ee249c56a8b7b13262dac51f89ed123e15d433b83c31d661f643f0878d16fa1f5439b860303de16cc7778225031a097247ec02511f92806012859112a923f65008b7e91ab1a1c3368029042e2ec2118c8251b3508ae11582311b1e3632117c8fd1e6d08ae1158221045e367a40fc3b3103e1a2446a8e569aa339ec6a88e811c0e39e23ddc4750f750d0629e8a75141e2bfc0f082b11f521d8407f9095033a01fc0af825d22460d027d4c74b0e8a1ccc896825d264245c27b4c2c32335356e7b48d5a9f4f180c0608493046a) (ReplayFast.packedGroup 6 0x1ffc03f838f04b651cc39783f10fc6441218ac5350c0e18dc68c430d8a6e103477a887d02ee199479c430983ba25b20dbc66f036d083e23b8781071e083c29f92dd178e26cc07f890514ca077c2cd87e10e9e39ac16b82f9801e2aca175c5bf23e90a762228421101108a687290bb0972114ca30871e83fb00742ac41b78c223eb20accd3b07c6397a074c4630dd502564dc89bd0af20baa007c025001d00665a484ed1615003e00c80e90c2602543378283063a0dac1b1837105460a7478d82e5001e06141c59161244a07f43c3826717e62d1c62081b724462fc438b830921de429a007c31d00320254074836b0c263c6c0ac800f06e20a8c1869025278239bc922822904be4b8a114c68b0c26169473a9051217e37949248153061218aa007c6130cde0a0c1b890250a76003c2b78bc12179056681292450bc903a604a831d00324094922815917b90256114809501d21eda04ac09501d235b411440e9817203a418e8019204a2f4a109c66f116503a618e8019045219bc04a85d90bba411c2758e83216e4c5c0fe8b7f16b64f545e58b99165219dc07441fd8c2a025c2a18166826340942f040f78d120f6c72f409580320c74812801904520d2c0fe80f7026207f404a834b0452006418e85d90c26084c971921b026e176417c8def1a610be60f8857f0b5212bc337802f1992378c07092bd02664c9c20d92990b8230345f78ea319ea3c0a109cde50b4a176430993b71a6104c6098809483fb02541a5831d003208a409882130c7a04c42bf914f0bb207f424083cd1bde34b46d48fcd1a6107f62bf8137229e19bc80c91a9209a436c58041319956179207bce7505f1025604a82290bb22f4a04ac5e5069602546f782290b0600ac00c831d0c2619bc75080f724224ae41b5817b0262169490d8ea100564ae40bd836b004207f49dd91cf07ae0e1429780b30a8a026c9318ca083fb008401681fd0d32411408141fd8aba15146508c191d46483a098c583005a184c2d38d4506fa0dfc319840f20ed03de18e80190452184c04a8583074e169c1b8830d04ce100c21c40958bca0f541a58019063a08a43438ea1012a03dc00f81f103fa379409841fd8c26484407992490f0e26c4594898903f904c618e8ea1003a484495c817b009e012418e89b1099a24f207bd019076a04c204ac31d0d0e411c75080190452025407b812325de00a49b59174812b184c00f81f1075e02541e340f78d0e0c7400c901901ee04c617c802f026245d49b5831481ef085c2ae8613063a16949db80f717d630645288bf681ef16742d286870cde168c07b836111a90f1e0799248874b1a3480c8741005d0d2e1998bd2864741041f183e91f310c361b5837106c6468a17cc6130b0a07ac2d342298b960c748128018842f1a6429a9150801f0dc41b582a306c6003c7c141338d1a3da2096cb3909da2e1a07bc0f70cd503a61e18c7680330d2c3378019063a08a4074837106d642dc750836124ce04b40398b090ace4f1c30281fe825b153c2aa8f2101b60302074c019063a39bc00c834b026615fc114866f063a175c9e0821721960c3407486a50d3e4b8c1b590571ba21afc3b890a3020733740a940e980320d2c1148133063a175c9e0821721960c3458490a11d420b942b9856f09d6159c1e383a50ee237bc0a180f307a21d7c59f82f907fe09544df82ab018606ec9e1871701d243bc3ae812d0646283c5c5810312990f1e64494a9028e4b3a1d2c5d72142159c2608ea102a641bc1d2905707a22cfc3ac894c874b1a64750866f01e6250a186c5d7063a3a846f2905102ba13ac1c789bf14ea283c5c58aff129a076c97d4217863a00641a581330bae4f0411486112196085c9718ad71131085e2eb8b090c2214ec850857f0cde0e9c1d783d1061a3f4410b430d8d16519c4ed9175256241c47ed42178d1605740a98ddf06121a9c66085d48267006418e8e6f09560c7400c834b0c16432c09982a12782071c95c8fbb04523a8410b87711bca37bc7d1836b0b4e03cc1ea83530c7e213c48e813f0286119413e8547163a246c5168ac7074a2c8210bc4ab063a00641a5860b0af6432c09982a12782071c95c8fbb013e3a84114851f0a6205fc10b87031f9a40042ad802101e60f5431f891d078e0c3440e8931125613b448d430d987a24ac48d8e3f1249085e75082a12782071c95c853106d61a7c7dd866f02ba054c2b48131061a0c142fc8217123a30fa175c99f132226a474f89bc842f19bc1758c78838f182c9d981c7042d147e2b791cf0ae60c7430590cb2782027c7508fbb08b6118c2a8855b02fe147a2adc703028e40048eb884f0b4d147e150860b0cde147c815821724461a9a28fcdb1063a169490283c7099a246c4928e090df90f1e4ab88ed137226f41e385bb1c86395a0f4c5810c1640ac5ba85a7005607a2099c34b0956182c00c831d0a764bfc2ad911f0af6071428f907308b604cc7dd457b863a467c255455ba5fe182c337888f1fb60e9c22d8af90b69147e29d939b272e0d8453844c1a1120dc2255c2290bc90f1e476808113210d2e0ac831d045229ac50489b503b63a8457b837106d60a441a9914c8453491400c41d794b6240c51d8a1b11ba204a0ccc6050c0104ee59c8b9f170e3ff45b2410383b6202a080d11f03ad006600c8199165500660cc8159178e)))) (q (q (ReplayFast.packedGroup 6 0xac40bc8bd7050a2524007903722d21d14896884924de0cfc0af816306a62ee49d6865b0cd2469a0bcc28512923c6c57d800f0b020094537882510522e7c0bc800f071e0eac1d38b87176210fc9138bb890532524414838f07562e1c096820a905325240bcc0f302f207645dc816324dd20961428949141629bc4dc800f1e362bec0ed866f24de058c4528bb8903f076c4dc428597c23c6c57d800f103a29bc5f1828506a607fc66787670ed223d43a487eb0c3245cc91780ff1762009c5eb428597c60cbc3068f1b050a338486a481d86524e540e482e122020dba3ffc1910102444c50547818f021f160128a6e8f03281c57d82b10eb21d9c3a483099372076c1678911001e0c223acc2b122160cfc0af83530eb11d8629e812125ae21fa186c53d0d2e216c0db8a6f17ae0c3404b823d033e273c57d815f0ebf003c4dc81df24dd0c3642d8697036e2f5c81b80ff061a17340f98b870a7a0a6459c8f7b073207dc65a430d90b629bc34b81b717ae40dc0f98b871e360c3455b8bb9055e11cc16a874d0f62484c248475d940e34045eb475986da0dac29e819d01fe067c03f831d05221d6415289b91416076c3af475986da0dac29e819d01fe067c06d807f0d8e0c741488759141602743ae8bd703c21d7e43282d68ebb422c0db47598a7a067c04b85df0cde0bbc7419225015646ec9334741819a427a0d8c03f03611ca633785a70d3a19aa383c5a507650a362e0828d24091c1689b8c928dfb24240828a988dd72ddc5a9839516411b9e082821089e312c42784689863e293a278c3dd18ea1e243e184f08c77148c9d14455831600ec072807b00be115413a86e722f21c1c8938169010a142c20f841480cb336403246378a161572319c00f05ca3b7c77f8ebb01aa40b2317c607038918ae50089d28b97172c9f641f5a5ae07d22f6cc7f0b75172e2dd93eb18fe274a2ddc9b527d6282228fcca917ea329450c8d5083db00840f6851f0d2e1a6c01685bb220202aa2ddc6990d2e0084015802d1ff63534751451f8af600840f686970d3600b428f88c90bb616ec5448a870c3639cc60d45bb804207b4016821917f61a5c2dd8b2d13022cd40129425144d16ee34d85bb0d2e081c4c1861b06ae343c7278c048b7729dc4b78207158507b634d87871f9a02cc83381ec8a3f1a6434d85dd164201cc48d8ed10cbe1a5c9e7851f1f9a175c94b45a3801e2a0c18f897c8b3b40ec8b9457b967e078e59481e30a0e214c2f0452f88ea1524699420386623a820f1cf6f0af62a2c0f18ac50676009451585d9166e16744228659130a14bc3a98747268248e49a981d901fe27840ae8613040515ee2bd8a8a83c72a2c0f1857b804a28ac18f898483c7078c148902083c715ec54580251456078c4f0833b0bb22cdc4c281db040e3c747ee8f0e8b3b141c594457b99560cec594850706e21afc69c41e395160cec2ec8b3703c608f43178f6d1fba20a44c241e3847a078a270c4e1004a2882297c35711bd138658e8b1b09c2177458a44e189c2077c4bd44e189c215ec55e852f162e15f62ba923d22d115ee270852f162e15ec58c861b12f6077c48a457b92f62c742978b17047a277490f87e10e9e497c5899245150114be58e93ef1625080e9db820289c325ec007831f150111760ed9458862334f46a0821f1a7d0bb6007857a82b302048bd825c817b444c038c05105b6106c9d18415065e02cc05f85dd00e61a5c007866f26060c44965929123de09149f080f320561a348008939136641f4176405180a202cc20a911305b5014603885a503b202f42ee80730bae20dc3058703263e138482b8415017e11748bf91ef00a20d44156836b063a190c148852f02b210cc4848949040e23b22bdca8d130e0c7c516452f93c628b4585891b01020822270c60b123a0a9424dc5fd0c8501c62ee80730c162d1c0799293016642fc090860b168e03cc2ee8073252602cc80085810d2e02f42eb866f0af60aec0ea902b06fa4f7441b852f09364dec25084a30d1e1384a03856f13662cac559807114c914be94980b3217e20dc2be84770a5d15f6752857c80e30c7c038457d93660e3449f457b8c162d1c07985dd00e64a4c05990bf20020df49ee8697017a175c41b8b5700a60ec41a886690cba17742eb8a7f0a8a4b8429740bd8bba01cc2eb88370c1619bc70e92cb0af62d1c2c080f325264f741be80bf017a15f40be8f932006383c34792d909cd15ee2bd857d0056060411e8e8f016d15f620d8415047a1ca22bdd0571ba224ec20a41eb83e207ac017455b8c76275a2acc5310a4615ba297c52f1372261c4768fcb133d14be1c6890911ee240c498891b1292076c1e182071e25147e305851f0b4e4144321451f8d7e190a266c0eb18be2982260c22b1b5512ae02a804f2491114e08f8248881f25744a742bb85763202201c33517210f1e6db8dbb0a1a35f21c5cbb91552081c4d4434b871601cc1a543af89a2203a1c5c5dd069700940fb430986960c240398aba86970d2c2a18615012e067c97f81a91e4208f485e434b86963bac97f434b8d3206dc184cab5157618347db85431566205c97f830914e6394a184c9d707162a641a58673142a2acc40b83090a86340453e9221063a219c937438ba3962aca1a5c3090a860a645598abb157216d440b92ff0c1a1a642758aa9217a) (q (ReplayFast.packedGroup 6 0x11241aa800b0f4a1e8c89b877f186a449c3778f4701b6037421f8e228ddf09cc13a8f4d1eb21bbc71187590ebb029c7a743a7874e3bca3accd730fce142c286818510ee3b62377c0d91b423d641aa80a71e9e00e421081d106ee33541cf822d1229002e1aa80c308ce108c2108e231e9e036c7a38275001500067ab84490002388c06c85c31b423bcc1aa80c30ba701643d287a1226e006c001806e8b870d542a6c0c308d900067ab844906aa030c059807900023ad402d910d0dde1e843bb8467083e10942118f4f1ea63f04262c50b0a9a12bc867400180023bca005c0a71eb1000603c8f5708920d5405884c5095e170c3bc801b00b200040058da101ba3d1c6168f53084636741fe824f04a217a48838f0e8b870d5406187a108ce108c26acc2d1ea513167ab807908920d5406184d5221a1f443d0850b08ce107c21184c489ab0d544398875099e15c21aac0b3199633341aa8f5507da0f9c1f08da11e9e3d4406e80d906f6029c7a38e2307a23d6425782750eb23d5c2e9880f0b86135402d8eb48eb30d547aa83ed1b4203747a383e11ea20f9c7a780a71eb209d422580b306f60f442578ef301b2388c03c80c3015e334475a805b21721d7c84f84230e733a2430fc47d1ea5174e1aa8f5507ce3d3c1f68da100920f847a8837b01ba1ac41b745c3889201e406190b90fa2107c211850b098b3f047a943558ba602cc26280a70b7e3d3c1aa883701b23d4c6a48e231de60eac36c877919aa17a439144c58ba6030c0598ccb199a3d6422587390eb23d3c63e837b219e37842d484c50b8612bc2678eb500b61d746d0861f1e8e036c7118ef300f21d7c74484a100a64ac495a86b128ce3d340c2827b0e811d7e0c6909b032d1ac605780b1165e40641b2461f815e02c4148861f1c46013c597901906ca0dba30fcf5904ea3d5c22580c300f24a2c35887d31e9a187c2f48d988ebb112c06180dd01b23d1c7118ef304ea01e48c180828eb3112c06183e91b4203647118ef3084a28d41d547398896174c061889728463d3c7a983e900fa10846d080dd01b2051c7798f471c463ad41d5827500b6460a2e9c0c306423d4406e80d900be111c1ed8f471c463bcc7a780790106449c2358f5904ea45e2247c1471d6911ae06e8f4701b2388c7798083091e1b8c3d48447018611aa247c41f08463d4c1be88ae810701241d5841f08463d4c1be8083076a128474443ab8726053474440838756020c2d28f0e88fb06140c48ed901da31c222bce8f1db110fe6498da087570edc3ba841f074f0e4c74443559b420c841f48c7d1e9d0ce638980cf03750a1622380d108ce1e9488a91370e7108d66929168843f0ac40f092311e3249443ec8291063a44b4a0f83688417229c88741b196de2b841058a4e81f71a7c30980fb0b4a099422040fb8d361a5c54e81911c3a1d5434c86630cbe195c330841f0c26093c39483a7276e4f3c5fb8bfb00ba03ec1368be7244600f48c58d2f183503ee34d8697153a2fec02e8699083e093c07d808f04c202ac6088bff088a035c10f827113d2306c6b58cfb181a30641bc8c3b0da906460c885a51c5d06462a1866f012e184c89e920101da3bdc8a385a71a0e1a9a09dc4eb231104b60968be311ea04ec5e6418f863e4ea209dc13b15f6063c1a68be30322188c5f08463025a183c15282350c320eac0128a6f0d3620ac2b88f43170e2ec42758bb910061ebc3f593931f5e2f5c0db8b64832304b409d8afb031e08f49b3418f825a444c5f1413b8f8a04b42f186130cde04ec19c8bb8827704ec55b8be3075604b42f189b9063e0d5c4a486130cde058c0c7912f179a2e1c0ec88ab02421e1c9e7418f8756252409d8ab717c604b44dc831f27521d343878745225a40a408282b3049e23440b1818f08e6489c14290f70a2245c40c8844f06aa06c21d5c5e300e62f8a19cc283179904b60968bcc861b48dc19c88a2825b04b42f143098b3205e63d88456825b04b45dc813b156e009453781791292282c1848afb02c645741d587668613282c0bc8949004a29bc09d8ab70d3606dc5b28081137224440ed874b0e66096a096d3c114162d145cf813b156e009453782af02f225245c3812d103e202a0bcc7c5179a282c0bc878117ae0c243a587450e6644b421f830d212a01fc446443f979a1d743ac8afa861304ec55b82af061105e65e687c9087e11f45cf875f170e2f5c5b2813b156e282c27593090f661d3c0bc447d859610fc5eb903714162f3423e87ff0e961f742e98b65141610fc5eb82cb206e12bc5e6847d0ebe2e1c3ff848f0a7a13745f147ff827605e455b448f8e961d343ee87b10b32191474e81bd091d1d7e8e58bcc88fb0e3c4518e44887f282c21f8bcd0a7a1d9c3ac8afb0d3629fc5f1443f82762adc1d5c74902f324444dc413b9e362bec09d8cfd14de0cbc007837105222f8c1528a0b08ba26e209dcbe31e362bec4a4817916ca009453782b1075610fc3a2912d0e9a1c3c14281631772057c3d88bcd1d5e4f0409d43ab9e3625240128a6f02f20eac00780ff17620cbc5e68d6f1d4a11f4705443f8756282c78d8afb004a29bc158800f148226e21d5cbe3062b0a9486542859d7e1ffa0bcc28502f2216c5e641799e362bec4a483151772058c53781790ebe2f5a18ac3ab050a174418a865111490eae78d8afb14de) (ReplayFast.packedGroup 6 0x2a47ac8d9906924e2407c928100ed002e034800106aa030c0378301006a072c2d2800a806701a477988971ea21b5406d8f47088e0ce2008c06900b23bcc001800106aa030c057847b01ea04f47a682c100223a240ae8035112e01bc7a886cd088e1b5406d80171e8e3d4c03e8c248023000400180af01ea04f415b82c1057e11ec7a68ef302864a147a9807d088a00440c2946726922312008d08706721c5c7a3846d01b6388a004c0010162093c1288f0f039601545978244800b142c0084003895e000c7a780091b4250dc36690bb21ca1dcc7a884d9000a3ad2008cd731ea500260018f4f095e00041aa80c3015e037406c80091e8e388c7798f5100f2109426384d91eaa3ad402d875f1e8a3a247ac804500221b7436f90ef0f821c649f184ef036a3b64245818520be41b2008c0010cba332c3f38fe7030a06241278ed9118e37d2004c0031e9e0364711803f084a12bc3b98785186a449c1d540038006112c2238f59014e3d42001c4af00063d5426384cb1d6a00446d080091de500467a88355018603747a3801104ea11aa001c003006613ac000865d0cd2012404484e506f61ac2044cef301b2388c02484af00020d5418284d91ea204fc744818d0076374c7a9837d165e419a019c4af1b423bcc0198eb509b23d440b28719038100ce77980c317aa001677984af06aa030c88480051125000e0018ef2801707ec16c8e8880073d340018da101ba0dba001c0031c460d5406180331125000e1aa80c301b2036c6d08f471de6224c00183388013131c21f8f50800300041d78e2308fa3d3c0e78009199633342258447088a3d647a88f5309a2135c216927a8013002c7aa80891b4251940e784af08fa3d3c77980891b4200046658ccd006a00dc7448f0f00123d640e88f510e423ad426d84d30999074623e875c801300140048003039e12bc1d78e231de6036c7a3800106aa09d440083c10f4a3ad488a84d9078a3d420e7c5c31ea2111c1d78e23001602246d08ef301b63d1c000835503a251240018339039e3d3219cc059184a0ce20e8c1d11de5073e05988c5227e073a2e1c47d1e9e02cc867447d811236847799437070e1b4a22ac4451ea50ebe77980891b4200cc000835528921b3c36986d7224e1c643d48a571db20ebc7a78455083e108c2e1445586aa030c0578393010a119c74484450c3d0ebe0448da100660d54a2486d70f521b3c8938001015e10943f3829d07261ce20b4c47d1d1102260008355018602bc06c8e231de602247a7842502d206140c681891d123b6423e85ff1ea6142c2228ec71ae505a606c8e2301123d3c77987e70dbe1c64843408981123d4400080b3199633341bd83af07a1022606c8e231de6002c7aa8001018602247a785d3083e108c7a9837d27ba18ec2858ed9031242bc63381691d12039c22a45d3888e3bcc06c8e2300163d54000835527061e943d19115186a449c1c98e89075600241e2854d896a115609f8eb4875703647118ef307263a2406180af010a15340c281890a1617fc76c40899de60364711842527061e9488a877f270a46fc75a813f1d11002e0058f510112388c37784551e9e10941d544558dde03747a380891c46002c7a88001018602cc0248705083e108c7a9837d0c760ed476c84a11d1211542e98f5888d711ac7ac47058dde0224711800b1ea20eae779844706aa030c23387a3224e0eaa377c00100163d440448ef30dab388c6d0844706aa030c23687170f4a13147a7846714ae107c2118ed90b874f7c7a9454d818602bc1c9808519e21ce2262c447084a119a044c00b1ea20d5406180d901b636840648f4f009e0224180806f006a3a242508707011e1fe2044c00b01123d4221fc4af09960f663908eb4819303646d08f5106aa030c01c806f01131b5c3d484470b85002e00080b3199633342638f11239d00067ab80011ea2002c7118ef3087e01e402f844906aa030c044801b0f42119c20f8423084a15347a94089887e11241aa84c51b4203747a382731e9a170c3d287a3222a30d489380891ea60de4211937f0daa0fec25c8ed90a163ad41a681a48113030c05885fd0ba6032478781c9220e0f64127834d0dde02222e9c41f084a1536457837d1e9d10fe7ac843f1e8e03746d084c59de60d5440387a508db0d54382443f80f2017c1aa82751c1a3bca005c0011ea2017c7ab835501b63d1c779800b1ea601f421f8f5904ea383221fcf5306f2036c7a380d91b423d5c1aa861908da10fc7a7446d889200e414e84211e961e943d1822d0efe30d41cf891519a910fe0278ef301b603640e8830104ca38a2180cda109820c0478741d1818642c2005c00b0dae1ea40e8400b88920d54061800b08d9105e004944883a30d54224854c80173bcc06c8da106aa030c3d291150ba6036c7a380d91b4202cc13a8f590bfa002c20b837322d61fda005c0db1e8e09d47ac80d903a23682000cf57089200040058f53070610fc71180d901b636847a382750b863d643d288af226e0746047842d131a3d3c26081d0887f3d5c224843f0dc61ea42e1443f9eae00040058f53070610fc6d080dd1e8e3bcc13a8f59115e17f420f8ffb01920e4c29a8f0f1d124ff40e49350887f002c7a9844906aa030c059843f0d9a1b5c3e787a908ce107c2128fc1098a3d3a377c1891db110fe1aa8c928017))) (q (ReplayFast.packedGroup 6 0x3440958f4f094205a420f828508ce16a43d2913719264fa47118f0f086a14ec2d28ca10bc505a60958f4f01a2039c00090bf24da388c1be8c931ea61b5c2118e768257039c00b943721062022073c1851de6039c7a780d5036a1c5c89b943702563682073c0090a7a039c6d0814d0ae5039e0738e231de600240c280d5036a1c5c89b8001199633340b493e91e1e09ac8b041ad883e10b422a846682d301a40b4800881cf00240c280e71e9e04ac6d08ef302d205ae06290df192505a629e857324ce225c19041659b420fb419084cf1ea904ae004814d0f91039e07380c71de5045e52b8ef281cf00fc0c28425010a1b7c38c81b51de502fe64980c51a2502a62118e22810742ec87283c5002a04a203bc3870f4d012e85493e2807b000405482731eb233ec7a640339e0a1dca00bc001083e1094008c5fb1c4500267798025002e00cc00881431d6a01dc27f8001029a36840048f4f0072016427580ff199a00f4a1b84e10d9a1b3c872877d0106012c83985fb28d241b420f80e11db243d403d8681017e3d4c2179150817f1de41bb8cd51ae60e7c1ce86b50aee11cc40182b5247d020e7a794370dae1ea40668e23098a3d4461693a51ea5004600b80091e9e00f40c2814d002101de5958017001200f47a7401780123d3c7aa80831b420fac59580091e9e000400b92151a1215742858da1286e1b343bc8d731ea6116c9978564802f3d5c90a8f5500123d3c2788f51185a3d4c00b8da107d6483c2858a38802f00247a7813f1d6a12cc1f384e08013000402980771ea2002405f8f5501ce3d5c258801681cf02fc01980091eaa2f2403b8f5107c213842a6885f02e502fe05f841f0066002477981431d6a05346d080cd0a1201dc7a88321088e1c8425c8f5701ce3dec1be85191ea6142c7638cf081cf1424064c5dd03c502fe0a68da10066002477980cd02863ad428484eb00ee3d4402f8053071e03fc6658ccd24da0dcc1be8f5300fa11341908721097212ec25b8b0d092e1eac81487070d223c3c7d2803727d20ab436686cf248642ec3bc81c30fee1ae42bc80e70a221002004c0771ea212bc004814d1b42050c1ec8ef2801312bc03b8f511eaa02fc6d08009083e3bcc22383e527061e9488a9137082e0f12004c0771ea20f94019800124da0df47a9800926fe388c3c490bf0e323bcc0c29086817f014c0008fcc802f13841f2801680ef014c0198ccb199a31a40648ed900ee03d401480e101de03ac75a80bf0afe39649588683179239b205fc37b106e0f541e9936513ca3d4c25780bf1eae4f8c28686f7218e05ac19e824c81f303ac75a80f101de0dec6658ccd101e3fa4406844308be0f547a98f57095e14340f393e281eb0094a3340d99996333435340c98066014c634837b076a18446658ccd01da03247da812281930dec8c98f9105b901de019805318d20dec1da8611199633347da4033806601dc041815a811312bc25983d108be3d5a041c0011a1101de0198f5500ee0fb409f8da080ef00cc03b8f510192045c09f80891b42020c61640c999a221ec7fa40899ea63d5c62e8b1f25964e3a041c0331eaa0fb424584af09de1f047798717233901de041807708ee00cc7aa83e1077e13943428b2a810701dc25780331eaa0f8424584ef027e1f0c0b28da080ef00cc7aa83e10002332c66684e1096212d47ab8eb50236043c08b81ad19d2157443d853308f21e548da8b250aca04ac22d84631eb2186c593857b042a08f4317406588721e0c88f403380ca107c27c803280cb12847a7803d091613e40a68da1007250dc367877d10da0e747a8837709a900f61f4814d1b4100ce2508f4f091600f47a8814d185a36847a983e9007250dc2108377006500f62508f4f091600041ed8375022e05342fd8da11c4600e4a1b842500674b0c36740179f9a3682005c2510fe100261f286e51925000e0658002800b1094261400396820212000c0c31de606ec0008f5706aa3fb438e400186aa3bcc0048f4f0016368401c889d0006231400b8e231de6001476c81871d12012c00080ef00123d3c00580c91b4250dc36687790066142c6b98f530706464ca3486c910f500160048f4f00163684a1b86cd0ef200cc00080af01f205f47478004802f00247a7800b1b4250dc366877900663bcc00080af0312005c76c8f5301f205f42858d72801700cc0048ef3000202bc06c8e23001606240c68ed91d1203e482f817d008a048c0a6887a806700247a78355030a00cc06e80d91e8e388c21287e70dc61ea46908f5900ca0dba019c18500123d3c77983550023368401c889c801700247a78ef30186036471186bb0fcd0026779800b1b42012406c8e2300123d5400880dd1e8e030c35d80828023000405781850312063476c8e8920be128483640098016368406c8e2300023bcc0578009030a062476c834f28b900260058da101b2388c77990870e3a1ea4004801106f60df47a88f5308464e0a004cef3210e1c54893800b1b42036471180dd1e8e030c40d80850012108c1be8f528023036471180010cba19a46658ccd007a00ec7878e8901de3072005c0690022002c0ad4017831a05a2005cef300d2000444b8f510daa0754005807d00f63d4c76c80f9002d002e00080691de6225c7a886d501b63d1c02c8447009e002c89b81d5000619a405780331e9a) (q (ReplayFast.packedGroup 6 0x39437040c7810a388c0008ccb132a10a488193ae817f02147118001017e3d5c29181a9018e0614747817f003a00ac04c823d1425031e7aa80851c4602fc7ab845b0a464a547a780111d12123402080c71d6a2a4c77940c7817e3d5c0428e23255a4da40428e23017e3d5c7798523034a116c94a8f4f035200040608f55018e107c06582411425032e1f380111d121234020837307060e747a8877f0f4a4e0a063c0851c4602fc7ab8523034a116c8b6823d083102fe7aa80bf1de603540da871d0f52031c7a78005100d031e06a81b50e3a1ea41f38806817f0214711803b1eaa11240088e89030a38ec20f842d1e9e12341f380bf08ce1e943e084f2817f0354779408580223a24041c0031de5012e0088e8900070634001403b9eaa00447448da1006a1124a32401586fa0e447e0400587c2012c7a8400381960044744803b01063d540018f4f07ce12343f380050dba00540f2400381063d540088e89007600040428f530846111400183ed01f10216042837b01063d540088e890076012c05f8f570892000ca32841f1b423f040248390817f02140418011018e055a042c0831eaa3d4477980cb1a6a31ac3d3408381960044744803b017e03ac25780f11ea203bc7a78083028e3d4c75a8423032e42a404240ef888e03ba078c0cb00223a2401d84cf1d6a038407186f7224e1bc43f38085020e3d3c20f848b0092329a075c0cb00223a2401d80eb1ea230b47a98423088a28d404240eb80223a2401d844701d63d3c077c42507b6000a075c0bf01cf000480040bf81960044744803b1b42345c7a780e7192602fc36b84230f523d4c0418c2d22523d42073cda11a2e3d3c065832100960dec7a98a8f23ca108c51a40e180223a2425784cf032e3ad2054c0a90002004407040a989f2471a041c37d095e004474480830096133c75a81970dee3fbc89386d3192636840248ef309f22f641c940838152368427c8082815302a477980111d1206340b540e1885a42fc17891c68107471c71180a906fa3d4422384af00223a2402483b5083e020c7aa8ef307262a949c1408380223a240a38ef31d6a0e4c04186d881530df42578f5100223a241f083211eaa012452684f9076a388c7798147083e0e4c75a86dd21de065a025c0010096038407c404b80023d5c0549001009502a61be8c2d01523f04285851d095e0044744844901ce29b475a40e78022133c0b2919100920ed2054cc2d095e000420f842d1c4602a475a900102c902a60088e89032e1bdc89380a8809736840708c2d095e004474480351db2039c20f842d02ca388c0658eb50316012c04240e7906e30b47e08eaf1c060ecc2ec87b681c3508c1f68f54818f136461640c598ea44d464c40b59d6a038c38f4089896212e42478f5480670004019900100660dec6168f5300ca0f4422f8da101a23f5c3d19127016a022471140b580220e9a054c3931de502261bd804f25fe0ed2032c41f08460ed40278e228073004474481a91de63b640c381b480673d3c77980331b42005c26a4033985a3d3c7a98421088a03540088e890d86388c7cb8185036a352c38e4017a86e420c14e40118002002407380f501523d3c0088f5100663ad4075801721f204fc6d080c50256388c224844520e651a47ab8f5309b20e0c1958172806700e46d0803301da3b640088f5101523d3c6658ccd025650dc22586cd1eb243942e784af27c500e601980111ea2000400480f50152039c2b8845f01da03bc015801d0052332c044936507a2388c6108eaf0bf63fec29d8064806700cc76c8ef301523d3c07a80e70012000400b80d50072388c01f818919cd00e640b85fa806700cc07a8571001100ce02d80111ea202a47a780e70002117c0d48e8f0bfe03047a9850b04de01f4779844501aa4c62008c0a91e9e03d47aa80e700120f74019848b0a72129407880111d6a12d49e687bd21764394114937f27c63d5c22b8f52802300cc05480f510f6122c7a78f5507ba039c00092cb1de63b6409f8da10072033403786cf0da61df438c886d14ae107c008403381ce00240008ccd01c2031c711907300663ad4075918528d100ce07a8f5501523d3c1ee84b509c203d47aa84b5024a031c71183bf01523d3c00484e70a9e155c05a80331db1038600080e70bf6388c063c0f51eaa02a47a783dd01ce111c00b80cb0256119c6d087a5027e44549c28eb4815303d40048129018e3d4407080a91ea610a42b840e1818e3d4407a83e11ea9031e00481290a76128c1bd926c8153039c00081291fbe388c07a8f55089a0de40548da1027e3ad425a8ef3078a031c76540a9889a039c00081291fbe388c64986d70f52034407080a908cd031607a8f5507da324c36b87a90da61c6406280e708ce11242228f571ea63a3c08b8ed8825303d42b9800881f340046d040e181ce00042fd80f51eaa03441f681ac811303ac75a80ed1db2038407a8f55011204a48778717022d03d60738009199633340b480f903823d3c02984a106f603d4634926d01de14ec3088a69286215fc72c41c182d205346d0812b089211147ab94231ea503e6004800101ce17ec29d907302d203e427a84a110a903e6004800101ce17ec29d907302d205346d080f91e9e1e0c095844928463d5a07cc0e702d203d407680f91db105a6004814d1b4233347a88321088e) (ReplayFast.packedGroup 6 0x240c47686b3102a244205ec65b090201d48d240519e3600c62c0860b018a169c01885d700a2182c2c086970cde18fc05e89e503de3d9c1b682f7204902f62c080c50c7e188c2ee80730bae01445ac92bd0d1a484401286970cde032c9b9866b017a0bdc1b840cb8b02182c2d3935f1eea07aa028cb4514e643ac02840c7a6be415c20a40518b02182c06285a70bae4844012836500a236c49af862325bd03160e685810c1616945a28a730bae0e0481582bb1972155c2aa8d2b018209b40278b7506fe36a41b29112817f04b44cf83c3130d02a6337876e81330264054860d0d3214d490c933f03ed02de30685a50bae2e5c026858e815314d4306933f015102d62e58cac815b183421e9381038902a634c883b0a6a183490c80a9081a026405686a70caa270c11f918f1c421e6420293070812195471083511f7a45dc32a89c3003e00a40918d690c7e1c8c2d485bf07722e5c88f85cb0a3d02b634c85230d4e19cc05b40a98c1a02a429a92708153183496d86532086436404c834d0a6a18340e280db06d902663068535015202640bb82a5015a09b40478da70c8502b604c860d04ca4b6a04cc0a90c1a14d434c8523080a02b43538655054a38841a88fbd011e0262056c0a9081210143068029003a0b1c8d98e211f7a34ac047826d0a6a1a6453f8cb31f1d02a605485350d3218348cc8526815308f465980b6813318341368b9704764712044c00f004a285203bc19f0476000a037c32f1cdd019649883c31235017e0828936808348547e6801d008a0c3c0ab403d807a2de49018b80807b16445c0803d0bb62dfa01ecb81008200f44f683310261010e90884c08083010454b8993063e2a5c021835d17020cec025cc230001010e5bf85db170101060128a3e807b2dfc5c0803d1326093c0128a3f00822a5c00782030bb62b545bd93532476247a020c03d16f2264c0128a3f03ba24443a587dd0bb6234c5bd403d8bba2e0201dc95b03ba271a01cc9750b9649bc4b2403386e20c9c1b5401b94ca50cc4d940158ae62f4a008c02b0052465a000c0011de50016231936680070d34880400180223a24000800500960354711803b1e9e006c20f90bf030a06d438b90ef00063d4400a80b48007012c711803b1e9e000400d841f217e013c04e80031ea633341bd80651fc20eda00dc04b1c46006c02c80328037001406a80031ea601f401c801b15e100e601d8f4f007a3ad40218015014e3d6413a8040802b3d4401c832107c2005201cc0031ea60de489b911501aa0044744911b00724d5c6d0404381aa2a9a01ec03d00833d1c0258e2300763d3c0278ccb199a357c8fc403d800a03540018f53089e01f46dc8f5900223a24071803b1e9e001406a81bb014e1c5c7a890ef0e3d00ee0258e2300063d4c00b8032807302240024015828e3d52002c0031ea611140028f5500223a2400a8da1006a519200ac04b007100167ab8005002a012c19080398f0e388a00acf57002a012c711804f000a3d440088e890072368401a80cd00de1b3436b87a9226e000c7a9844d00be01f4886803d1e8e0104234403981ce0052019c7871b4100560018f5300663d3c01c80150f4603549d240399e9e000c7a980051ea211340088e8901aa108400b84671b421e8c3d391270e320e4c71190d31f2d00560018f53186a0052019c0051ea2000c7a980111d1212bc265937f00863ad200ac6371ae5001600884c7112e117c1e88385000a534c0194005898e117c1e88021002200047e680ad02a5000e0088e891de600140018e22800b0014218842f01b1001677980151e9e0354002845908b63d447ab803b07b606d40c28e3b1b4201dc4034005802a3d3c00280111d1202a401c84af098e132c7a88eb5088e0f6c67980439fe2065a01cc099015200140088ccb0072368471d916d008615a40ce91030a4646ea021c0391b4245b41278e3b0086111c02f80a91de6035400883071db2067403d85370abe10640d78f4d0bfa47e47ac8f4704f643a201cc0151e9e50dc3698719088e017c0548ef301aa004474480010072030413780bf037e3b6205fc07b030e1d02054cef301aa06ec01dc7130076026400a8f4f0e2e44dca1b8da1222a3d5c0448772813330b47a840859c7618c48b640838a161072020c41f23f100ee25780151e9e001485d90e50ee603847a8401580223a2400a80831c4500560278001085a026c4ca837d199a0ed47f08a28800b00440428e230076010c00280411e9e10b400a404181960214711803b008602fc76c8f5500223a24000809b085a3d3c1f3848d09e6004474480e50f7e1bc404c8c98800b0214711803b008601047ab8f5500223a240008f510962001404d841f085a3d3c3b9877b237d00160208f571eaa3d4425880111d1202fc76c80e5010a388c0c280c51e9e02a400284e08077010401d8f568083031c0428e230082025c0088e891eaa10b47a7848d07ce12b405f8ed9122600447448099830e3bca020c0111d12021471180c7085a3d3c256841f017e3b6407280010082032c04c404180223a247aa848d00820f9c021804d1b423c3ca1b86cf0efa1bc41d1810903c22542063c0111d12031c7a7845b017e3b640428e231eaa03ac0108043082a368428583eb22a63bca075c0c71e9e021471180010136032e0c28ef300223a247aa80bf1db2))))) (q (q (q (ReplayFast.packedGroup 6 0x296a063c61b0af20fdc06340cb8c3615e42dc89a9018f17cc94e80cb0fe6062c99240198bba175c02883bf018a001400c882d0d95006605f80310bba175c0628051025a01cc03880c70c3615e400c8b2107ea4a740af81630f15006601885dd0bae0314028812d017e01c40028019004a247400783bf07860e5478d882d065e06c430b83e51b6d032e1fb90e723d217ca063c025001e2ef459e8b8910260f0c1ca8105244e2e8457e868d057e4ca41ad9211063502fe01280c500e217745a18b5308e6175c096803116ce186c2bc89910cee28ec05f8a95040e0abc62640bf8bba01c402885d716161c6c1df8005105902de41884eb0ae1014600280b7019615c403885d7018e00c430584fd07aa0f5c0168021017e0142065c12f018f001465c82ea816f00140388031016e110c20c873c816f17742eb812d018a00640028071006202dc31f80cb0ae2031c03e83f50b7203343ad80d3040a10cc0a4814f044e09c41038d7128d63572069c5d7051a40ac99940cd8b4a39d49998700818f006405b863f019601c4305803126b6175c2ee8f731b92031c9088f951ebe169411382711e7620f401b90e0816f03142eb85dd00e200c43058643016e034c06c80cd1ebe034406385ef1eb9033606a80e10b4a17bc79d8f09044600dc066883d21c103860708f0701a2031a06ac27901aa3e82070c0cd018e03547ca40d981a601c43058643003200c46e480d585c22d1a069c071018a175c3058643016e0014933801900fa034c6c58dcf1b4a035402e82792172108c2108d471b7e036c85f40d3806201c42ee85b907ea03142eb860b0c8602dc00c800501a60c8c7b185a504463cfa069c071018a175c3058643016e00c42ee83f50b720364002857109fa034c09640d99eca088c1f48f410b4a3e6a069c5dd0c2e152430d8bbc8197032c6c580d31b5d032e06780cd1df9031ea1b83e91a15031600289388187252c4708934803300c430585d700321c0c35f9344815b41441b84019800a15c40a88071278240ac018878702422c1c1b84005803202b40028019207223d2056c1af2225025681c8642803300140568071006246ec305866f018e17742eb8073192a473c04a90dd035e190c1b386a7105615a400c800f018a457a00ccf891c723e1c7c6842300321b2a04ac5dd0bae04b4056803100e2001404a860b00e63254063802506d60c74061836d0542408c0d4817d00522c1a061c5471c7a075c061857901963aa44f589f31d3e27e2065cae115d651d456840c7800a00c481c85d70c71001661b85d70062182c1b680050c85030e5b38bbd15fa252c506808102c6381205fc025256d02de13f81c6815b177405f8c370062009405f860b0bae04b4056866f0186458415282a10a8e02dc06281a9145d0316305866f24e214e415282a100e200c4062902305fe2142062c60b0bae0a9415080310cde1a9c29c835b0d1e299c12340c380e200c48dd85470d3602ac0d785dd0bae3eec0968073004a155405b80ac817f186409740bd863e2ae205bc61b0d5a101a056c61b102501c62ee807325fe14ec018860b0cde01c42eb82830d4e3b3c330865f0cc603ec394830b0159021637e8a1480e314ec018860b0cde1a9c07d80b680cb03ec1774051968e11946c289770b4d01362c185a6806300c4337853b053100c6028803100e2011c0268085017a037c2498553018d00c601880710bae160468683d700a217743059211025a169c024807300ca190c027805301be02fc6298492817f0e3405f8e5e810b01c402881f10b02182c2d3804f04d9014603880310d2e19bc0618fcd00a2036406588c480a3031406180711f9a4f042ee8073015e1604539866f0d2e02142eb80311a1a0f5c305802500a2407c07088c50a6244fc0a8814701ca0b9c0f485a506de03dc1b2892b124a0e5431940e581863f3401880e1118a14c45af40e1818601c406cc57102a20dc2062c0c327821774039866f0d2e02142c080251616278c48d80811622182c0288d551459030e01280c50186177403885d700e62364908917f130e2c2c4f18a2d123602040ed83111c26089c70a40c5818619bc34b8631006213842ee823d12362b1c06280cb8a624bc2062cb2102c6152423a85110f9a1db4012910b1459030e03885810c16031429e85390186169c065823d04da3f7c1b690cb20cd032e305864311b207a406f80750925030e038860b018a190c01885310a7a175c2c08d0d07ae16943ad83ff01ae030c46c80df0926031e2c08d0d004a01d406340c380e2175c01885811a1a0f5c2d2875b242210cc138824f0185031633784dc818706ec39f829680cb23b40328700817b04bc038c025018600c42c086970c1619bc15282db0bba175c90880bd003e00740b08f1b24e244e4851807106924ba205ec0c3004a0a9416d85810d2e182c33780bd11562dd205ec25f22fd00c601880bd018718fc6d840bd817a156475740bd8062009405e8555197102f62c0860b082a4a4c16d825f0b4d00c6018860b093501d61af836c806336c401890eb0925014600e802b1ba22dd2018c66f0b02177401280310c163a9c0288d0d1fd6090c6d8823d11b2037c05e80c3015e1864257836d18b60d4c43b834928be052c0a281510cea01d407e8571005e151c26b8373018a397c61e844707c20fca062c8f71212) (q (ReplayFast.packedGroup 6 0x43c01783831905043e08b8671021e128c881410f823602a416082c30c12199c0178601022e0afc34688a31eea0f3409b903d22ae043c75c82391f61046e08d81178c12503464186090152199c23b811708763f0430080211ad5045e05482c1058600bc6f58c2e81531a5c76d813709f2045a015c32f015204e4099802b003a00a434693990b7a117c3a140a9858600a40158483003a003c3ba814d0cde300c05483a483830a247b0824a837f081c7b141bb9b86497a020c33b008106e62c986451d3906d61d983b9009e0c920d8c1df03b6279a0bbc1df07360b4c3a5874d0fba0c2201dc1770076292a0bbc1df02ed06b66b588f4834b5104136419789da4cc2004c23100123cbc1118dba831f23147e6417f82ae05748e9817e8097081c0254041a42a411c80e8d3906e20374020417f8f0e30f20bcc74520522f6a0bbc1db13e105ae0028be482d345cc063405780ae1c9c11682271cf1059e0b3833b242a1a5454d8683155a05a45588061007a2abc5414169818e059c2ba88d30f1a1f643f080ff0e9e19dc8b48833063a11bc90a8513153611c401e41679506141427f803d155e2a6a0b2c00f153d05661578810827f15d473581df247904c60078331180504be082812b83be0b5c1e481790e99043e08d810f0372406420541298a8606743c9878726d2514c27f91d281f303e44d8412385960bb208bc5870b19004619a8010821b0cbc31e41098c9e387434e869f25ce07d41338167034e1a6443581fb00ca1a5c81f410780f21bea033c48100cd040e113829281fb02bc96f40f9937e40d447589bf19560cec922850710a626744b589b72782265c23890310a7614c41b8836b131e269c4388353050215246f482ab12e608f44dd86db246903de4c380f70a0e25f207bc02512b2261c8238967055e19ec19d8cab10a613844c089850bba03bc4be9025081e233423893c112f103d62bd80050b4503c60028b2a81df03bc0078a85004a289418f897e81df03bc56080f113be00945128b3304062a148f58b331646141c0778ac10d362ccc3368b3101e2277c0128a25164616d458287450ea21d2c3998203150a0abc33d85db165a25fc1038e3505e60d4c0ac87c9123103c6599833b01ed03be0778025144903be59882cb166619b407880f5150a0cc407780f703ee32bc4e48b2281ef409459840f585ca03c4599833d16460cec91040f192322ccc07891690e8a0ac407a8a850ea20d5c59885db165a237c4bf40f59646411c27583311ac2491c587880b09c103c616580f113be38d44bf40f181de076459882a5024225fc3c393bf06761302077c1d916620cc44bf85db03b6277c021c2a502421e1c02140eba4b62aca073c0e50bba175c55989b3025a034c33f82af040e444c1a982f30ea61d5c3b287e9199e031c11e92c717a1039653280e194c6257c51180ef14be19dc6558a490bba297407280e1191628cc32b85c881cb00f41cc8a4924fa249a070c57524c21f643ea80bf11d200f41998a10816f298c0788a5f01c229944e586030bba2974511895f0aea487c3ec87d501ce03ac300861901ca02dc05c8a4881d729942ee8a5d12aa288c32c80ea81cf03c453288370bba07dc4aa80e71446297c19d8cab1e520f0c52440f194ca03be2ed8a6281d732ac64588fc81c3038453140e7801e284453289cb12be176c52f8cab1492288c1e1832d01cd038653280e10bb6297a070ca6501c2039e2ee8a5c81cb19f48e440e18b22204c30d8955122902de50889cb12be0cb41ed80b681b30ac40f091690e961d143f5912d245e1ab419f40d3801e006a066d47f24aa03fc0af94808197003c18f8aba818f2bd457985dd15ea032c33680c706763f4a065caed01961a1c06640cb92e2009450b8af50bb6032c57740cd818e2112065ca7924f20c7c89840c799562b7c2758505157e00f406580c715de1ebc33e83c312e2033457685dd15e503361cc8e68818f13ac01e8471092203fc06340cb804a285c55f803d019a25c2063c971067632ac06380cb15be141455f8025007a285c0668aef01a629e410d80d5863e081c00040d399562b7c0638abf12e20cec282803d004a285c0668aef078619f4275800f01a6151c8f391d1204e3a541c783950732041467f8acb15da242c7338fcc81a7032c1b083630d0e003c6558adf018e2afc4b8833b0a0a00f40128a17019a2bbc1e1866d01a6432c06a8f850a922b8c9e392a504d219045b040d5801e0f5c1ea8977016600841c28fcd1806040a069cadf157e2bbc1e1890b020a313c74a8e97100a17e42a4945d057a2b8a065ccab15be031c55f89710a0a00f40128a17019a2d5406540cd8bb224b457640cb92e2009450b8a79063e0cec577820700023f741b740c7867625c4823884510a629e432e8aef05be081c50b804b863e012a062cfdd04360dba061c7fb126102fe8b792f71d7902f629d8838816f20bc467904a80e3003c4de80bd102501463058282806332140409438800b19bc3058283000900662ee8072800b03142eb85dd000a01c4018812d00e600644a58925123624ac49a80c3072a17cc3f787ad016d00662ee803100e2175c062812d017e00640638051167a0f0c5d080051971031e0638b7713322cec54c40c7818e1bac1ca83f7130e043454640c78196031c1c58aa90b621f943a38025031e) (ReplayFast.packedGroup 6 0x63a0aec17302ce01040e2831f05da07345228395030a0c740c7815d07660d04088810103ee172c70c41cd839a063e0f5817382ce0104007801b02ce15c40b3804102e605942aa855700820c7462d800f1575057618e88f9000a15ec2b885570aaa063c0ae815b0a5613649e0946704f9063e1b58371050252a20b9c16703de15c40f181ef02ce0c740f484af001e1f24020890902fe05cc022818e83df059c02082f883d30104007801b0082003c002857b09da4f0454c41e382ce010400781e315324f040b3804101a5078e0b380410112003c55a81df155e0bb20b3c00f09d6078c65585050a0e07a40f78aab01ca00f45418a9b03be0e648b781670f5e241c3ee85970c8e202a0f7c1e30a0e07aa0f4c1e30a0e07a40f5c31f01c907a60f185dd0a0e003c55841e381a6078c091831f001e140c27e8a9902ca07a44968ab483d3001406541e394ca13f40b2850305da0c7452281e3000a29d20f1c5e714d640942e58aae8397078c18f80250396079e020850701c9004600e801083cb04d479141e3801e2aa400780410a0e2a820d2c787034907765298aa3175e03544d141d78bfa10e20eac291110107465b58964839f26a40e5c00f15520c7c52d41c785520dba0e2c00f1476264418f8a948197032c53a416582ca1a244cf416d81760d7c0b68075033a067c9c691fa8197032c4df41c38a7a067c6bc8f208383025c84a417b8c06487c09686211786190a0b4c34b196904e62a182a511fe23d426e820a822328ec481808113a503360ed80f880fb07540b0407b9dd23b742d68ee680f338ac72685ad1c8d014609c805100ef141c02040518272072c03d805111ae04e487f87f50fe61db403c884d019a01dc437889b0d3620aa03cd0ff0fea1cdc03c883c80f704e40e5883d00a2235c87f87f50e6e01e4426860f11b501e603c8e9080a3014430188da80a30444426813900a2217441e869700f2486429c889b00ee1cd412d88db03ba00144654051859617c4088884d02d21a5c0288827027201ec03e80790d4e0a0c29c88ad0e16226a0b4c0790ce61a84338866f10ba226c46580770e6a2232088c1391bb6182444d80770ed6033411e886e819b01ec4238343068a21741a982b310d20ca4694825f06d101de0288827027201ec03e80790e1e1f2c89090f710ba3b24456405191b6070409c807711ae4894328805110ba05ec1a9853d204a0a9418e8d0d047a21bc0b480cd01fe0a1c8ee80c080ef014442e81c102f604e429e85e90222232c87f87f50eda211c43788db0c1e0a9403b808b24ce33ec3214111838e04e2028c1c102f604e429e807d00f219cc0528ef12206226c44888d700a21e5c213839b24ce232c0d782ef0222414c3aa41c18386235c42681c50381014603d807d20521f8c87b90ff115a236c02888ca838b04e40e281cb9196071e00288da838b01e444541c3907a213409c8cbb119605ec29e81dd03860dc418e88db00f6455426e885d03ee49bc63d834d10dd070e09c8cbb119621340ee869700f20a4412b87310fae070c30188831056192c44d41c380f221340ee829104ae1cbc89690290e621f5c0bd828106a604e429e807b00fa0aac06d859524ce067c32286470a8e0d1c28b886f02ea22b20bdc17b0383009442e417b82f60704437813906d60c741b6829100f601f403c884d107a076c12982090e5e19241569029117222b41de851683830db41488079108e1da4399817b04b221320bdd11311b505a68c38846827304e446088a91956227c23a807b00fa009428a80e10f9a1db442380c70406218c0b48cab113d05a633d804109d601ec03e84750a923b0c3e387ad0f72141425e8879007a0f0c8b78168827301ec03c88c10cda010409c802501c232ac282889f10f200f42f8879f278e14d4410888522421c347fe4139838622ec01281c50bba19b430193c700821a4c34881390a6a10342e692db201218bc02780af0772228427b92a6827307dc30193c70d3201ec03c817b027221240e084790766071c6fe8df91bee1be41108dfa838f199430190ed0a4a180431f836e83834f8490382a1038104e68448139013d05ee30193c70d3221240bd80bb06c64c0c9f0417b9092003c34c817b260629cc9f0417b80f601e49c3900f090e007c0bd80a11bf5071602086932049070e012807d01c2031c45b88470ed21fac2f990ff02d3208c2ec88b08273419c1b7413386c2372a08dc53b2741043e0b480e481530dec4904067839209b202ac23b005d00ae01584f9026e015434684770ce24654252869f00ce481c6ac402b8056320c27c81370152328c9e2837b1ab200bc0248154805713e409b8477279633141d680a900aa1a3423b84a109ca51dc1bd845f26ca0edc015869926ea205c75b402b88ee19c401591b481f73e7c1f48d76815301540548edb026e13e48fe40a989f21a7c32f914b01f61a6402a80a9001e11dc33884a50bde02ac087811719c60bf41e794770ae63ada08bc84b1805043e34f8e2c80ab02e43338055021e452c4518c83022e175c90892b91ac5045e2f283cd2031043e81e805505860b0415f82b70cc602a434684770ce213e49e58c2f094a3c343528cbe80ab015416082c31bd600ba02ac2c1057e02a460f8055009e043c14f84f717a5043e0108477094e1a942558d94815302a416082c30236))) (q (ReplayFast.packedGroup 6 0x179c31f80890cde19b433983e307d20fb407b85cb196d03de06d80690d4619b433886a1185a50b421b8d15013a456c28480211e3d02d605a824f00d21a8c337866d0ce219cc2b98bc90b9632f205ac66f0cda179c2f1824f00fe01a433886730a1203dc05a80690d461944326800f277e15bc1b582a902de03a470040f78cda19c403485090d4619bc339814f0ade068c07b83b30b960a6c65a40f78cde19b42f3863f0bc601a435186510c9a195433886a114d2110421e85d503fa3a3c42482fb06a101a6034866d001a51444d9406981ee04dc03480f70192193432a831706ce4bca034c0f7026e01a408d80f7065e32b435f8c0080d303dc337866d0ce601a408d832f02a632b46d6906a823719bc33686731b5a172a07ec6a30d423e2a07dc399011103dea2380c90b5212bc33786510cda19cc15282a1055207dc31f80f706ce03ec56c83cf018204d42e58c9118c232c46618ca5089609da07dc0890cde19cc0fb80c90cda19c453d89cd0b8e007c01683b90b9603ea07bc66f0ce60a940fb80b58cda02d2077c3e319f1032633780b78cda178a044c08900ee022405b85db165102de5928089019200940778575011202dc07b80fd01c103de07b80ef03be03bc08d80f7001a4c5409f87e10e9e45a40918088823701dc04440b78112010408d81f30a0e02da0f9c0ef023608ac07b840f262a04fc3f0874f22d2022402085070247031c1018a82823715ec09182a5023608c499b82208237022407b800d008213ac20f866d09ba450408d81f3047a00f40638229122e379c070423181122ea4020422181de022407b87ed001a010411080e11506376410180c6809716a4025422b801a03da114cb030a6a2c7a07ec089008213ec28080fd09c108862838088842f00349a9874502d344b4a004123811215ec19d89c081fb022402084eb004a287440c8a1e81e330b4230858712ed02262bd80891e36085c59580f101de03dc0ef8a8d055e048c307867b01121a6c07e8b2110562c44239823d167a15dc99e412381e203bc4f18a8d0cf603f45908025145a0abc0f08123167a15dc0b48b0b07ea14bc270822116220c3459542218aee11cc846416981e203bc4f18123167a15dc0128a2d03c22a34157867b011203f459089af1a022c4448d8473020a1c42091c0f101de009451681e1151a0abc07b8123148204ee3a587dd0e6605ea044c13b01120c544f14089958e0094516808901e203bc0f0822a827703c446440fd842e03f44f18221045203bc0f082311656026409d829b076605a411bcea7231213ac76a413b813219c409d8922846303f44f1822901de07841658089158e232459580d9167a44e40fb832f195908a611085370d3229fa110c0f11236088400780fd13c603bc0f08229158e08ae8b480d90e962cf43ee873302f603da114cf1b044303f44f180ef03c22a3446480991616048c9a0821d8e961ccc8e140fd81fa00344c340fd81fa085e0128a2c81fb03f404d8315119103f611e8b3d013603bc10b8b0b0c1e03f430e92af16220a6c48d8961020a1f7c3f087b10e9e405210bc0990ba2026c4648ac7004a28b4158800f167a03bc1ac898681fb03f42a78b2a81fb03f432a8b3f0c1e0a9414180751ac903f659f8025145a048c04c860f1c42138404d82a50c3a3594588829b076614c42a8828308e233dc07e835b151a15cc4ff88bf123503f607e8236842b1274284420b9be2067a104c955040b03948b480c6836b21040da41f5854e50f2073cd4f0a11026e15290cb01cd019e739801f0136019a0f8c7870241039e002802501cd07be5ca8077025907ae1d4804c80cb14ec032405180a2427a0f4c0511849078e028842a839b014497541cb80a242e20c7c051193505fe028907882e70144874416f8b0e0e220b3d2ff19f6424a0b2c26106e1056e1cd81df001a05dc32386490b324bdc74e40f5a25a4c72044c00f145a03d4464404593660036044815b004a00340228531206229d2044c15b004a0034531401b869a3b5a006c02502b6022400681e70bc50036044831d001a40940fb400d863a176c176808902b629ac022816713a6006c3108c2b001a0fc420881c5072e17ac3ef879d1086240c0b78c5a8037056c00d81670112172c1768a6b008a1a6418e881324621f648969401143602640e2839702ca0dc49e085310c820ecc4794167801e0a9409093bf0f0e08aa0b2c15b14c90226012815b000a039200dc08900ee006a044c01b02b60094070401b803602220adc01b05960114020831f001e32ac0ae8507007a056c4ea8ab103b60c7c0078a8315361a6402084eb0bb62ab47e281651522026499592791016241a0b2c679072a3ff481387af0d561e3c3f4821d05d1056e020850702ba00f418f800f150632ac54d82cb042e2a447fe87af0fba2ac42ed80e7155a1c94555401b8596032c18f800f003647844eb401b801e0b2c00d831f001e2aec0ed82cb000a2ad40ad8a9905da0e643259289155e1bf447c816482bb1414020415b814a003c9e0801a808b059c0208173063e29940b3804102ba05940b9831f05da063c52284ed03960734481868108ea003c18e817f01fe200c3d587b50a9212fc092815b008a21c47e6418fa782063a0e6c17302ce0c7c0e6415d82ce01040b9831f02ba240c0e6c7c901c905760ae8167102e) (q (ReplayFast.packedGroup 6 0x482064c0b5001e077c2be40b580b2012402d8203004a003c05a80c922824cac5dd8bb314b22ba46ec80f88193012405a8203004a003c04480cf0bb62ebc52a8ae7134a03245a740cf809202d41018025001e02245d98a5915d203e45a880c983be39c205ac0490bba17645db405b808204c49c5905a809f036c66f4049804a073c0278049176a009452d81df1351013e005804f004a296c02d8b5300922ed402c8089072e2efc05a8aeb056206845de9225175902d6005869b009e01643188bac809f2eb44fc80b515d62efc00580590a7a009452d8049176a032406c804e819300940e740b5977e002c02c8049046e2ed2034c397011101260248bbe80b72efc034800b00b62bac05a8aa905662efc30680590a8613747db8bbd0aee02f44fc94010ece1f5c044802514b607843ed8f3d16ed02f60058138816b002c5df860d00b2150c35380b513f2025c15290c1272d02d600580590a862efc26e8bbd00b62bac10f881d14b5016e00580592066281c5da405980b2016a04ac00b01790166012809501ca02540ae808900b201042758203001e24cc01e8bab018e17746eb8ba4812b491402c405b80b62efc18a805880d301245da406398ca0cbc0e38a731f4d016e5df89f9004a296c02c800f1e362bac5d68005176a07848b4874b0fba1ccc02d80d91779016e0028bb513f205ec4d4405980b22efc031805b00b201a45da8bad00b224d45bb809513f20784053c0fb0dcd025602c8935020a2aa401282a5039e4ea43a5874d0fba1ec40dc8b530c4a424c6ee8bbc811b0e6c9a78e9c80d3018c02d805915522ed40348bb513522eb46ed9425177901a602c8aa9004a27e40f081cf13524d043a587dd0e660784919817b1779018e02c8bbf00b2012202dc02514b60166020850702ba32ac044802501c224cc550803d171a0abc08281970f661d3c168800d1341013e26e8bbc809300145d6400b801601a4350804f00921e1c136404fa886002a024c00b0f0e002c027814b028a054404486a30cda19c40d1804900b2016c6488c27197a06340fc81bc80b719bc33686730b9501660348c451896094400340498112002c337864d0cda19c43398653141227bc315839918b23154276804918d213944f9404f80d20dc2005c00b01120fb40058089288e01a4350864307c20f9c60580a7180d002e044800b18260234605804f07b6301a027c0c90cde19c40058673009e27ec034866f0cda1a8433980b517e9013e2d4866f0ce201a45fe94470d4219cc027943b0c860ee460785c101fa11147718bf903c62fd2005c05b00d219bc338805908be021c0468ceb1a2a0ecca16837b18fa107c61c884100c6002c65e408d80b6511c03486a1098e0bac321408787d2022202cc08900b20fa4044866f0ce20ecc08d4059811201641f4811b0111016609f8d1f00d23394338866f0d421a8c02d94470cda190c02c8509095e132c6378087087a346c0278445077200b4a6081cd19a5021e338944700d21a843218ce50112016c337837d28763dec4208c3318ae513464e80df010d0166a2380690d42190c67286710cde022402d8c9d00b2346c1be943b1ef6210406f8c3318ae5134043ccfb031a08b4043405980b63274a2380690d42190c67280cf0cde19c40fe841f00b20fc42228fd70f221e943d187a106e643bc61a81e907f60ff4682850b0bd233ec0d78095011a05f425784cb190e4f8c63740638b8e018a02dc0f700b6048c25780ef17da304c0928c01024e050c5f4412581de016c5f680f70292304a077c08900d2511c350864300b6048c09284af01ee193432983e307d205bc05384e909be315c0a4812701dd05be68a84cf023504965ef8089014e0fa4636412381ee511c03486a10c861a8c336867105d604940918c12824b0224351866d0ce25114091c56f0a11046e68883e3180d016e092944700d21a84321866f0cda016c5ef80b78b7e178a02dd44700d21a8432186190cde19b405b81d900b63b34336866f173a24545d0405b80d2511c35086430ce619bc05b8ee3146e07dc127828d01ee19b4338805b182e33bc6918cdb04e20f8c22382271c0e0a542d5816f1032266202dc05b097201a46728c0b19a603f42248271044e05fa05bd44700d21a84321811b016e532403140b78cde048c05b416f8cde19b44da412380d21a84321866f0cda188404489b50cda19c44cc88351379046ea2380690d42190c33680c90b82018c4cf40f78d46193433686710ca613ac2b580f7024a138c5e440fd80d2034406b8bfc81ef1a8c275856b01ba2fb407e80f717d103f63368671037a12bc5e440f780d2421206ec3ed0111018e06e806317ea089c6524063845a018a06ec06917fa32a41118cc6816b09b42e5408780d233946828319186501a6034866f0cda19cc2f382a503ee048c337867303ee19b406e90510f0e03f405a406980d2021c351866f0cda19c435086730bce0a940fb80f714d20ecc05ac0b50b9651ea05ac0b50cda27aa043c0b5011219bc33686710ce604fc97e83b3083e179c152863f03ee349c65b811b089600dc043413f87c6022205ac66f0ce6093c0fb80b50cde19b4338813f01ba41443c380fd053630c209fc24f016a046c337866d0ce6048e2e58bf48237022403486a30cde19c435080f707c60fa46198c3114d20eca07bc66f0cda) (ReplayFast.packedGroup 6 0x2f444a58163225e1abc28893c105c501c6012807080ff2f4403f8be5004a204c506816b002207840e38afd0a7a022c8b4912f0e963ea40af87dd0522052c5b381d51379052e1b6901302cd01fe5f28025102628340b5801103c2071c57e835303d2003c8b4874b0fba1ccc4de81f717a20db4148825d00fe42540ea836b02962d9c5fb812283ab17ac04441c7804a071a0b5c16b17a1071e5e8816b17ca071c4a58011102628345e8869b02462d9c04081d5011107ee5c48d3702b507561cb9300838f00445e88093a426024a0e1cd01140e00420dec69b057e02d20c6c53b0319067e0028a64832f24bc0828b6c832714ec0674191813203ba0bcd133009105be04c89008273064c02441098a4e012205ec39501110266048869b0d2e1a6434f8049013202f488790cb06da0dc489590ed1d6e10640ce814b0ac102f604c82610d3e1a7434b869b24924b9c0cf40998d3e198c461809904ce04240cf40998d3e1a6434d836d04ca082a048d03523960244027829b0122472c02783b3004a40d404c85e6812302248e5853d0c260bbc0c88e83019e070c0488787017a07b41da8fbf1d4613f478f40bd801e0cbc08b409982721d843c38c088117022c00680110f9213ac0a289be81170c740079220802302f45e3816f0022472c5c24011978e05bc29e801115ee06f455a83570132022c02482b108e605e4817815f041206720bccbc702de022c29e85470ada3a6a0b7c09900222bdc4a28229170a04140b7804902c611cc05e81fb0d5e27d20b7cbc702de2d145ce416f817a251404c8229170a04140088af724ee04663a687b1032e022204cc02514d5004604c81790d36043455a81c7057200443768335136a1bcc08c800d277e0724000802f040e05ba0e3c179009229ac0e38945178e08840ea856d17ba086c61b836c838f071c5e341d594d614e429d8b8508e62e140bc810d156a02f411141798d36088450481791e362ad45e38bdd0236048c29e8b63128a26d42018a6b0b76244410d874b03aa0db20bcc22102f225140e3811e82f308a41138a6b01323a6c34d8b85020a2f1c5ee8f1b017a048c55a8179247108ae276808884534f045e3422784420ae437686f30232389a04ccbc7278208845ee80bd01322e140458945168a2e740448025053616ec27686f514d502ee30680be81172f1c0458699038e2bdc05d8bdc8117022c5e3420981fe16720e3ca0514d6022c0de8a09156a26d4488874d0f6208245ee41bd837a003c29e8a09038e033c0b28ecf15ee089c1948a6b136a1174148907f06d9089e3318697062502ee29e811b024602ea0e3c69d0a7a2f7408d812301763c6c57b41bd862a2f7205ec00d1369022e04581f917b9013e778804e811706f429e8bdd038e183c88982a5218202f4048808b138a4d6c7e68c108177089c19e80bb0491089e19e82270552432c9aa422794120cf44868cdf02be499c2a8901b02660d4c55a93c90ece1d2401289b5122229aa0b7c16f0259088634d8bc717ba04e44a2869b04422e145e381f317ba26d478d80d90c6a003455a853114d601242398223853627fa110c69b178e4df45ee421b86b62ad4165869b14122f1c09189b50bda2d8c488874b0e9a1ccc3d88209201a2512104c69b02462d8c8e58b8501123ff447c8b9c83f70414a4041f98c1e064a0f9c6150a7602fa0f4cab906ae2bf20f1cf7d1ef2143476f41dd83c20b5a0e7cd7f0a1a3702005c00b202d0736005858a838f002c97841c18016440a0dec00b244906e60059286835f002c2fc41a380163fa20d0c00b0505064e00593c6831b002c14c417f80160a2a0bec00b1c3d05be0058b9282cb002c8b041458016462209cc00b0c6104c600591d48253002c3744127801620e2092c00b0dfd048e00585b48237002c26e40fd80160b2207bc00b283503be0058ec481c3002c75340df80163e9206cc00b110d033e00592708193002c7e440bf80161a9a05ac00b0cd5025e00588e4812b14d4024405984fa0222027c00b0a7a489430a809503823b1404b920126f24b9c0fd92488093012400680be80930164024804f02ba00f2027c04f016a02fe02c89a0809f01640278aa0816b02d404483950916107c0128049009e0cec1b880bf0766032415285db03ee03140ee87bb1e4d032602c8baa817f0164024804f0bb203140008207174d0166024903500b102d60248059206a02d405f8b4b00920164027833b203a04a4730900b0326480205fc025009217740208059009e0cec80e90250bb6086c0fb81dd0f762d2c094932b029a2fda05ac00b00b223945a5404f80b2012402d80b504060cc485b80bf04260dc479090fd009d02fe02480b50bba2eaa05ac0b50b520164024805b004a02242f0932b017e294c51883971d7a1f7c3d880c9147a401c6558a468193022401280bf14a602d4024805900b616a42f0932b14623af43f0874f0406003c6b08901041102fe024805900b602d42d485e12656080c0648ae5159202fc5698d61018d02fe0248203016a022405f8cab15b90326024805900b602d42d485e126560104275800f011203245a680cf22d21d343d880d916e632ac5c740d9809235845d240cf934602d42d480490bc20cc40ec81db019e27da064c04900b2016c05a85a90bc24cac198800f011203244c583970e1207644a380cf82ca)))) (q (q (ReplayFast.packedGroup 6 0x1843b180d3037503860498a0514c902ce5e9809391f2024c0b9853d023605b478d85df0b0e02cc32e82c5277a499c07481d4816706a407081d1012614f40b9816d0166499c29e811b03aa2c24840417583e2074a017c243005d02ce29e869b017e499c34d81a9012605cc12185f51c4214f40ce86c724ba15cc05981d50d8a132405a41738a7a05d40d28177048617dc0da81731e6238c2049c0110352024a0e8c1a90c0e070a0dec1a9141e06f429e869b02ca06a4305811b012600420dec1a91405069634d816f82de02fa0bbc177034a06d20d4c091005a2f4a071c77101c6001a0d0c14b02ce02fa0b4c003174608ac2388aff092205a43d540e381c625320c3c9d701022a520a2c07f05a1038e507808116d1036e4ec808115a1027607d8210810b355c0fc8e94806348b40384003a78201dc0018085020a00c45c54085804a01dc0188a748007000c03b80311299014e0c7856c80634f04001802500ee00cc0068005005a00442e5862b03ee00c440b83b30536166c79387e1065e1cdc3a780852682044412d403383a223b2018c4fd09d600940028077005a07dc00193c10c56172c0088031001a048c1d9829b1e4e00cc1978084806706ec2cd8a4512c6293a018c0330062000c70e865701fe20fc621894c8067009400280310006387432b93c101fe20fc0168011188600cc31540318cae00c400280250f0e20fc01681f70b962fda019c69700e21a6c487821f120500c63c380031c3a2fc432b8bf3030e20fc4a6400381fe000c29e819d212a00cc048853d22ca00c41b390cb21d900ce00180ff212a2f041b640038a7a046c07f819d24ce00cc1b687c900a6007c001405381fe4254048853d033a499c8b28123013a02cc02984eb035200140a28175002213ec0ea405381fe4254048853d033a499c019837106da4594091809d065e419a019c53d033a06a47dd845b00661a6c82980ab003a0d9c895800f022d00ce29e819d0f9213ac0d48fbb03420aa40028091212a048c04e801d03060514283801080630dc405f80db04d200ca010c01103be038c2e54013800a26ca005c1550bba04b42c0860b000a06f404d80730016007401089e50026033c0b58095203e236401888ed182a0744003403191b2160400e901f277e014c079804714ca00c41058b43152a249410381051aa607e4746420b817a2e02018cab3040e3a2c0188e2480a7169402986d11405014e55982071cf2384c018c62b006224fa009c021003a004c0298c628017160404d800b036606943058025019e05ac8bf8b748017026c34b8db1001605ac04a820b200603cc0128dd0841717742c08155037a026c03986971b62002c04a88d902d6090c31f93bf025a001401780251bde0db48fb89b31566081c72b893e837b1a340de420994760014034801082f700444e989650b9605ea044c3ef011108161ed808883f70f8404441f987be0222035c06b011107d61f5808883e30f0c04441e98a1615120eac50b0acd07362858488838f142c2b141c58a16106a0c1c50b030506062858180809314a402441b58a5a01220d9c40d00910696209804883431544024418f8a9e01220bac175009105de242804882e7121c024416f8a6e01220b5c5330091059e298804882ab11fc024414b8d3201220a4c00f040904f6007896c826b00340bb4121801a3762081c00d046503be0068a408063093c01840e3805a29d206bc1cd1c59030651d81c5247102de4aa924c815f3c043498f0a811f265478a407f85620abc53e4075a512439c2cc87b30c8e3142016c2a5005a01d40f991132182023c0b34075854a183c32186190136019c14d8075002100b6152802d06e2183c865836d277e026c033809901de0ecc0fc80a70112190c430807f19f6178c284814f029218842df84af1ab609549ad875b08660c8c07180d704e206cc0c7402d80ce026c00882a50c1e00b414d86430c3201d62f18621125201c2016c0a7054a026c307802d00ea01fa016c067004a0a9404d860f036a00b40108ee310fe07d47ef864301b2426203ac0a70112026c00880750732019c5c040a7804a026ca2081f080eb019c28484af0112026c00882a50c1e093c60480bf0a6a0124053842f011e190c30c85e30b5218a461585bf0b82189c06080710eb610cc03a92b9026a495c081827106da035c8b3825507f24d846bf40a78c1e302405f8535004a0a9404d81211dc6190c21c81d705e901fe32180b700b1019e18a861d00ce14e49be811b01b201c488981ed00920a9412790c122564efc3c3841d17fe2fec608827100ba0fe406b817280cf1874024816f054a026c30791130c860a3c75c85e30c4216fc313806701b202fc8b381ed21822be403f40679d72009429f81a5014e02bc1af8066814f14fc04480a720fa0c8c24e84a3278a04f40aa40a788ee13e4982407f8f0e1582038cbd100e22f941528025102601fc57e80a7009202444a5944f02964f0469b414b82c6323ca40407f80e201fc5e88025102601c434d81f316ce05ac4de81fb029600420b5c69b00e22f449be8be48297026c5f240a797ca01c430781a117a101fe0488bd080e3052c0e3807f17a201c40248d83014d052e5e89339014f2834012881302d600440f0807f1296029c5c44071804a204c506816b002207840e38afd00e245a43a2902900fe) (q (ReplayFast.packedGroup 6 0x9401580050042013e002801100060272024c013004a00ac0028021001a000c0168011148a27bc0ee874b0fba0124919807080930014008802d13de000c006813b03b9004e0158049002626cc015802d004a172c0088031001625d44cc8965000603ec6ea404980622664012802b005a13ac00989b3000625940058975056200442e5808d1322205c4d94031804a2594015802d1332267c4d980050006172c024822b00610126002802d12ae0dc4030808b052208d44ba403188e22594476849110161ecc157874f027a0b5a015cbd300562e2c001853b004a29d401880650c22064c57f80491976084c93390111f6e3b3c331814b0196013c913859d17460e3c1a985550e5202ac82b8082809318440c98aff004a29d429d800317162534024800f00a603d43d590f11005014e55d8b8b00a605a2024c61103262bfc29d800322e61d14896804f174603d40aa818f25a20122027c003023245ca018c02b004a29d429d8b8b002200c4027894d00ea2bfc0c981270c0e3e7403880fb11e101d65d1801114ea032c238800322e61d343d880fb0929013e0088a750006013c06c808b141e3e7457f8235192e1672018c011004a29d429d8003171601d457f803124ce022c0c780fb244d00c60128a75171614ec03a8aff056200444a680310296063c0f980fb01b63e7427587fc80632e2c29d807515fe009423980310a8e15b2018c94d14ea000c06589f48057009406e8bd300062e2c5b48a7500560244309894d0196068423980bd01ae27fc018402b8056191c3228a0f14ea2f4c0018b8b16d226fc077874d0f6202f424a402b941e29d40668a7500560ac4157803195fe3c6c55d402b96d22e2c5078a7501ba2f4c00182d50e8a1d34814870f01c62e8c005802b15fe11cc6ff8833129a1aa465d803081c711c433c86c081bb2f4c008800316d22e2c4df815b004a29d2037cc2b07e206cc0b190f70f8e1f5c0374089802203ec80287af0fd21e3c33c812d0aea07c481385b30b5e02242a5827901a2072a06dc15500920424837920c812f1244914810e8067025c007800d006602e204bd169012e0b5a06cc1290385035e05e9226816702cc0d4811e8183078c04383c681370f1c09f8f851dc214347c04093812636cc09f8f76812708140438db4810b0214749407d805a179203ac00b038201c434d82ef0022000c0f980d9002a15b40c7811508e649a2005c00b012602cc08f86a51851002e06b800b00ea18340c9407581ae002c0028011021a026c1658015000600ac03a8a9516860304239874b0e8a1f749a1807d025901d600180050022005403a89ef02b6255a03ac003002200540f080db055e2a641cd807481b700440f08003002a023416a821d125502361cd82d525121d343d8808c8017036c00a869b0136043406b82cb1702002c53f80110b9650bc06e400b81b600540f4800a81bb02e43a5874d0fba1ec40468b5c801700545c080db0136043406b8ab3055e280c49f89b316ba041448881350e9600443f485d7025a002c07585b100e1036e04d80150d36043406b8ab301760254a1780d3859624fc01e80d308e648e491589ff0e961cb407d8a03136607d400881db0206175c07540d7821a2aec5e9867b002a2e2c015847301360abc4a6914305961a6c06b8071019648e44ff87450d8215dc00881b7017a2da206bc01517162f4c0158473021a2aec04d818d16d20abc4a68b8b22860b2c06580f913fe04d41c7801101e62364071409b804a1a6c00a89d31206291453a8a65000a000c091802b1476082487387af0fba1ccc3cd884307ee05ec038407d8bae00442e5806f81f6166a015c16700a5005604d8015005602940fb402b81ae01bc052801500224f0406d806f014a005401693c1002200ac06e831d01ca03a44d780e100fa01c206ed3c100de00b427c80a5002a004401580dd01da039479680e903f64f2c3068f2920a216da076d3c101d903769e084f901ba03b6006806f1365037679680dd1b2103a60378b5c81cb0394559407d80de00542f1802d0c061cac310807d0c85039603480e50376280a070ca6500fe494206dca6517a60784054c02d1405026e00a806f00ce179a026c187121100560378015015200940158015246e182c2eb939109f2026c037804d0b4a280c55989b3025a081c53281db12221d2c396810301ba3c5a026cc2f002b005402685a51c95005600a80db09f20134305847703d6175c76791f2802b01bc27c804d0029036e02680db1c96168406740d780de359a026c4770d4a128c24f80d7079601342c28d5881af072406b853900de026c5e940db828200ac0f240d7823a3ab205cc2d705aa0034157896c815348dc5e9406f89ee0102015d1571906117c197806f0056392c0b590b7038d00ae27c802b065e04dc1d881570946035a015c025017200ac0fb80db015205ac2a0868d08ee043428d818120de138c076849d185d036e054853f0056150406d9253283a30ba06dc0a90a8214e449f80a90a72038400880db03c22992070c02b1405036e054853f005605ac0709329001e036c6e340e1801e058c1978ed281530ccc05440d7801e045c06b40a9841a392c27c8c830152205c10740b380c218140494097921e041456d409381261a6c0b28bd2812701cc030c093012e024c00881bd01c20b2c78d8ab30166) (ReplayFast.packedGroup 6 0xdc415486410c7e002434d8203023e0d7c68193bf02de03c42218637002a003437c80210a920042010c005003e01040a681471ca20b341174015800a01dc02084eb004a00040498015005601743c38279040a38cc08380ae801300141b88641203a01dc01285dd03ee010434884af00320ecc2ed8021001e016c85b816f004600a48ba8183004e024c01581af0df211ec004402b83ee25547934029801e0c0c8eb81af01250026257863722ea060c01381530a920022013c7872645008e0028371055204cc80e4021800a0dc480e828100ee12bc2ee80190766176c02080c506ca44ac0d583d7004200340498787029a008a010c019004a07dc1d986f9016e25a200fc005004a079a005c0050676010434e81ed20b6002a00cc15d0009002e002879f194244ac8af800b02962be42b040159efe08147c34013810e04fc7ae4011802237141028dcc8023021c09f8f988017069c7914007800a1a0c06481cd0345001600393c117a600140058007002a019c00c85d7135e004c34583a100e200444d98a650242031a009c0a9000a001c00c800b135e007c0388c2b07e206cc00984750056299200fc00700ce002c00280190bae172c00889af136600340704019801600640038067004202cc00f85410236172c038801124621f843a7814880432d7400c80110016001c03380a900d229940149300803f002c0038067003200444d9800d01ca2d7200cc5d70009004e00380151735001603e800b000a00640e48eac800b178c0098005000e005400f80e71cc5007e00985e3000e01cc00a860b03d60f5400c8005025a50745cd81f10016280c4d98a6503b600a470d4019800e178c009860b0032052c0b580be8033008400985e3000e007c00c84a90145006600380150bc6004c002863713a2182c01081eb07aa438c00c812d24a626cc0068027065e04b49c8802d1c56081c559402d800e0054061804d03e206fa00fc007002a178c00980050c6e2744305802103d60f548718019025a007c9298215136600340138151183202fa013c007002a3e1471b81f10185007e00385e300260014305802103d6438c00c80f3038a325400f40218016004c2f180070c160014096801503b2415c6e885a50b3e0f540bc80210d2e009c78d80cf005e1a3c023805914ca001c00a89d10cee13ac24c80b5055a011416787450f6a2e6c0f8945a804f008400380150bc6004c00285a502f218dc4e8800b20ae374400c812d03024d7c1f88027235e12b423784eb0a1e1f1c3a487b9005a178c0099211000e0054005905707aa16940ec8019025a46040e481d702c2403c03c807b00c63d6c2ad807f017203bc0c588ec805b001c00a8175149d00ae003801513a2143c3e3874900fe03bc4d94027959e4462010c0070bc6004c00285a502f2002c82b8019004e071499a801f80e2001c00a863713a200a41128b5c8027359c003400b814a001e0058021000e004c197802b005a280c4d980b31566085c06340078042004c012802b005a001c07f832f0ee2002c5018b81003e26cca0e8b5d0052076c0ad80112056175c10c80eb1c25002e012802114c9001e01280211cb6001c005801f804a00ac009831d00422994306801f012a033c0a28745225a00845599401018d007e01580250042299401680d31565002e1978012800f002c0188025005600b40108013063a2994014801f000e45b4844933506da0d4c1ad8f351566056410080571365002e01280211cb600ac016800b003f0084015802d0052001c050809f003e02c412240318042009472d4029940624fc0408b5c804300ac002802900c20082014c02b000a0094016801303ee172c00180210a7a00a405d8817029e311a014c021005614f40028025005a004c0fb85cb00060c740148c47212a06740b2916d02be00e4320926706da015c29080f70b8a05fa014c0210026053c3e4402180560014012802d002607dc2e580030042183429d8029188e02fa014c14f102d00860158005004a00b400981f70b960044001831d05360ecc73f941d1c321af4088812b1829004e012802b005a004c0fb8029005600b4010800b0062001478d8ab30096175c096402980260094015802d00521dc4002802103b200cc3a28a0317023a6449f8d1d26be031c07a81b311b2425c5ae402980260094015802d00e607da010c02b004a067c0158025002600b40fb4013804a00845328021002600ac016802903b6280a014c013001a00ac65780490052150c05d402980560124306802100260034012802d170224fc74c8e7d0052385c0278eed03123b4c4448df5034e3cbc3578f24809f002c067809513a218dc7974029a23e41cc4ed946922ee130401494c080930084009800d004a00ac016804914062e045ae893f1d3202046de404980560064015802116ba2e040598013001a00b4008815b073603fc1b8836b1e4e0aa435b808e8043004c012802b000a0084024805311f2013c0298013004a00ac0028021001a00b427e88170202044470b40538092004c0068025005600140108caf000639f40088053149e0194038860302ca37bc481806f28520eec793406f8056180c0128859000a0084008841f0326286c115806f011101960248025002600ac00280210006014c5278471005a274c00885e9159a28ec30681931e320a440ff836e80a7))) (q (ReplayFast.packedGroup 5 0x255200bc0171e4d004e00885e10032001c01281f71f1e27ec77180a71d5606b40018084800300340088007003e009400c81df0bc2004c00d81f71f1e27ec05382a51d563a4c6d983371ed600d4036800080370014006801f03be004c0088cab1e4e2014794813f015a3642009c00500820e3c03480fb0026005c0a68787028e3bb473e8e1719ae3ac200bc0871b2100560088042802700442f0802503ee3b8c05381ad012500460028007003e00642ed85d901f2003403b803d127a2f1407d812e8007000c00f801900be00f2005c005003e006465581968013000c003801f0032239c01e4007801200bc00480f90016001c00c8707000a32ac1b8800b000e23bc35f836b050206140498c2d25320bac000805d1a92004403580871dfe3de47bf845104f20142008cd871b66350c01f862c800f005c1b88261000a32ac010800b002e0dc4151809906d6009400c8041003a006c085801104c6328409c8195000e0ecc73a8ca7076a47049248db10d2233ec07e800f0135001e0028371002e098c09c8021001202641b582810032010407c800d012600541758c2d0d22001c84e8669026100460028017047a0064101804106d6008400d814302160074655800b01220dc404c8263277e3664876823b0272015431b869101be05f40dc809300220034009401b8336006c0a94021800a0dc400b82a306d601040a68fcd004e0d3492c401786d60dc4140800920aa001400c800b00460ecc1b8800906d64db40c2801f004a32ac03b8029001e024c0158c2d0df235240d88021002e3caa014c00500120dac1b8800b26da00746558b0905020aac011802900320ecc834906702e2162401682eb012600be00680f8805b0014341802d06920492016c005277e3232014c0090bc1008e004836b06e24db4011800506e20024966800b06d60a0415585d9161231f40148019200601dc00e9147238200b408f949b033100b6004900a805300140058019200639d4683836b0012003c1018f150e764a140b281391956479c0c1809a804700142ec837100122c24011800f012632ac1eb402381e600140048077023e402a010cd911b0e3d246a140158126005441b80c0803b001400e836b1956044c0a98f1504060c3a009c021039e0344009813f1e663b04772803718e5008604382051b9214346c0400b800a0dac1b882810322450403b84528013001400485432656016c80e8ef700160dc200ad1d1012500260048005195601dc1b88641002a00344cd4015800a409465580770bba04e401281f700320ecc31b802b0df200ec797803d265a23ea004d025000a00942ee81f7095e00641d98077203a) (q (ReplayFast.packedGroup 3 0x6403b804109d600940018009007a25a4238800f0406025a001c005000201dc655899a8003001400180070002177403b8ab0800700140058003001a006403b8cab0022007c02084eb01aa07bc01e92172471002e00380110189001e0018001000a1774101800d003201dc655804109d6009401e810f0e9a1ec424884711731000e0038001000a177403b8002800f001400085dd003201dc00f810516fd000e003893c80030014000800d19560044003801f008213ac01280190bc2004c00a801b00060e3c40281fd1e52519c73e800b03e2250437a8b828007001400980070082005c0a680031cf9006e0028077004a) (ReplayFast.packedGroup 1 0xa0cec0028001195601dc4cd80050006000400c80770022007c02084eb135a002401e847109221eac9a189ab0bba03e2001c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41941 : (runProg 6 (evenMask 217) (s41941,get4 s41941 0) p41941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h85 h94 h96 h100 h104 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s41941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5295 u48 48) u56 56),Z917,Z917⟩,⟨Z1897,Z5990,Z1897,Z1897⟩,⟨Z2766,Z6926,Z2766,Z2766⟩⟩,⟨⟨Z267,(R (R Z4506 u60 60) u100 100),Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5445 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6252,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z7088,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z446,Z4948,Z446,Z446⟩,⟨Z1376,(R Z5655 u100 100),Z1376,Z1376⟩,⟨Z2280,Z6560,Z2280,Z2280⟩,⟨Z3441,(R Z7446 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5133 u84 84) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1695 65),(R (R Z5772 u48 48) u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6772,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,Z7748,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4095 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R Z5354 u100 100),Z972,Z972⟩,⟨(R u40 Z1925 40),Z6036,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2852,Z6958,Z2852,Z2852⟩⟩,⟨⟨(R Z298 u69 69),Z4602,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1217 96),(R Z5481 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2177,(R Z6340 u80 80),Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z7151,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z485,Z5006,Z485,Z485⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5685 u60 60) u100 100),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2334,Z6640,Z2334,Z2334⟩,⟨Z3495,Z7516,Z3495,Z3495⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5165 u48 48) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1736,(R Z5812 u60 60),Z1736,Z1736⟩,⟨(R u116 Z2598 116),Z6808,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,Z7822,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1064 85),Z5376,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1976 u104 104),Z6108,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2917 116),Z7013,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4667 u48 48) u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1276 121),(R Z5526 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,Z6392,Z2215,Z2215⟩,⟨Z3323,Z7265,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z575 76),Z5042,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5710 u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6720,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7551,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R Z5196 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5838 u48 48),Z1770,Z1770⟩,⟨(R u116 Z2646 116),Z6857,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4342 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1105 85),(R Z5399 u48 48),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2022 71),Z6178,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z7062,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z4907 u84 84),Z387,Z387⟩,⟨(R Z1339 u94 94),(R Z5557 u60 60),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,Z6496,Z2237,Z2237⟩,⟨Z3378,Z7355,Z3378,Z3378⟩⟩,⟨⟨Z606,(R Z5083 u84 84),Z606,Z606⟩,⟨(R u96 Z1584 96),Z5739,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2450 u127 127),Z6744,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3586,Z7614,Z3586,Z3586⟩⟩,⟨⟨Z882,(R (R Z5255 u56 56) u100 100),Z882,Z882⟩,⟨(R u40 Z1823 40),(R Z5864 u60 60),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6891,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5301 u60 60),Z938,Z938⟩,⟨Z1902,Z6000,Z1902,Z1902⟩,⟨(R u126 Z2807 126),(R Z6933 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z271,Z4535,Z271,Z271⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5450 u100 100),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2131,Z6268,Z2131,Z2131⟩,⟨(R u121 Z3058 121),Z7097,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4964 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1384,(R Z5659 u100 100),Z1384,Z1384⟩,⟨(R Z2289 u100 100),Z6580,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3449,(R Z7468 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z654,(R Z5138 u84 84),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5784 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6785 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7758,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,(R Z5359 u100 100),Z978,Z978⟩,⟨Z1955,Z6048,Z1955,Z1955⟩,⟨Z2858,Z6965,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z316 7),(R Z4623 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1228 96),(R Z5486 u60 60),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2186,Z6358,Z2186,Z2186⟩,⟨(R u64 (R u63 Z3217 63) 64),(R Z7188 u80 80),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5018 u56 56),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u96 Z1421 96),(R (R (R Z5690 u48 48) u56 56) u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2344,Z6652,Z2344,Z2344⟩,⟨Z3505,Z7524,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5170 u60 60) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5819 u48 48),Z1746,Z1746⟩,⟨Z2613,Z6815,Z2613,Z2613⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4243 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5383 u48 48),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6120,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2947 57),Z7024,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4686 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1282,Z5534,Z1282,Z1282⟩,⟨Z2221,Z6408,Z2221,Z2221⟩,⟨Z3333,(R Z7297 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z582 76),(R Z5049 u60 60),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u85 Z1484 85),(R Z5723 u60 60),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u63 Z2413 63),Z6725,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3566,Z7581,Z3566,Z3566⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5200,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1790,(R Z5843 u48 48),Z1790,Z1790⟩,⟨Z2651,Z6863,Z2651,Z2651⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R Z4363 u60 60),Z141,Z141⟩,⟨Z1118,Z5404,Z1118,Z1118⟩,⟨(R (R u40 Z2053 40) u56 56),Z6196,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u121 Z2963 121),(R Z7068 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4915 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1347,(R Z5563 u56 56),Z1347,Z1347⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨Z3385,Z7396,Z3385,Z3385⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5095 u48 48) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5750 u56 56) u60 60),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2481,Z6751,Z2481,Z2481⟩,⟨Z3594,Z7627,Z3594,Z3594⟩⟩,⟨⟨Z895,Z5263,Z895,Z895⟩,⟨(R u40 Z1831 40),Z5958,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2719,Z6895,Z2719,Z2719⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R Z5320 u48 48),Z943,Z943⟩,⟨Z1911,Z6008,Z1911,Z1911⟩,⟨(R u126 Z2815 126),(R Z6942 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R Z4547 u60 60),Z290,Z290⟩,⟨Z1182,(R Z5457 u48 48),Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6294 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),Z7121,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z472,(R Z4991 u100 100),Z472,Z472⟩,⟨Z1388,(R (R Z5670 u60 60) u100 100),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z6602,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z7493,Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5146 u60 60) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1713,(R Z5794 u60 60),Z1713,Z1713⟩,⟨Z2560,Z6796,Z2560,Z2560⟩,⟨Z3661,Z7779,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R Z4154 u84 84),Z35,Z35⟩,⟨Z987,Z5365,Z987,Z987⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨(R Z2873 u127 127),Z6993,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4651 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5491 u48 48) u56 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,⟨(R u63 Z3231 63),Z7205,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5027 u60 60),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 Z1427 96),(R (R Z5695 u56 56) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2377 126),Z6700,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z7532,Z3530,Z3530⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5175 u48 48) u56 56) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,Z5824,Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6833,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4291,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5390 u48 48),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6134,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z7045,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4701 u60 60),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5540 u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,Z6420,Z2226,Z2226⟩,⟨Z3353,Z7307,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z592 76),(R Z5063 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1496 u94 94),(R Z5729 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2429,Z6734,Z2429,Z2429⟩,⟨Z3572,Z7590,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z5204,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u100 100),(R (R Z5848 u48 48) u60 60),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩,Z3754⟩⟩,⟨⟨⟨Z164,(R Z4469 u100 100),Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5412 u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6208,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4931,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1361,(R Z5568 u48 48),Z1361,Z1361⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6524,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3413,(R Z7407 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z631,(R (R Z5108 u48 48) u84 84),Z631,Z631⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5761 u48 48),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6757,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3609,Z7705,Z3609,Z3609⟩⟩,⟨⟨Z909,Z5279,Z909,Z909⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z6902 u80 80),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3903 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5336,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u69 69),Z6020,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2825,Z6951,Z2825,Z2825⟩⟩,⟨⟨(R Z294 u69 69),(R Z4582 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5471 u60 60),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2163,(R Z6312 u80 80),Z2163,Z2163⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7137,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4996 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1392,(R Z5676 u100 100),Z1392,Z1392⟩,⟨Z2323,Z6628,Z2323,Z2323⟩,⟨Z3472,Z7498,Z3472,Z3472⟩⟩,⟨⟨Z696,(R (R Z5155 u60 60) u84 84),Z696,Z696⟩,⟨Z1726,(R (R Z5799 u48 48) u56 56),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),Z6802,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3674,Z7800,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4179 u56 56) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1053 85),Z5369,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1972 u104 104),Z6086,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2877 u127 127),Z7000,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4662 u48 48) u56 56),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5504 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6376,Z2207,Z2207⟩,⟨Z3319,Z7241,Z3319,Z3319⟩⟩,⟨⟨Z535,(R Z5037 u48 48),Z535,Z535⟩,⟨(R u76 Z1436 76),(R (R Z5700 u60 60) u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2386 126),Z6715,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z7545,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z5185 u60 60) u84 84),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R Z1762 u100 100),(R Z5830 u60 60),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2642 116),Z6844,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4305 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R Z5394 u56 56),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7057,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4722 u56 56) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z5548 u56 56),Z1322,Z1322⟩,⟨Z2233,Z6436,Z2233,Z2233⟩,⟨Z3372,Z7322,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5076 u84 84) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5734 u48 48),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2438,Z6739,Z2438,Z2438⟩,⟨Z3581,Z7596,Z3581,Z3581⟩⟩,⟨⟨Z864,(R Z5233 u60 60),Z864,Z864⟩,⟨Z1817,(R Z5857 u56 56),Z1817,Z1817⟩,⟨(R u116 Z2694 116),(R Z6886 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4487 u48 48) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5424 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6236 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7082,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5578 u56 56),Z1369,Z1369⟩,⟨(R u76 Z2272 76),Z6542,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3425,(R Z7417 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z644,(R (R Z5128 u84 84) u100 100),Z644,Z644⟩,⟨(R u1 Z1672 1),(R Z5768 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6765,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩,⟨⟨(R Z913 u84 84),(R Z5290 u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨Z2757,Z6919,Z2757,Z2757⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R (R Z5296 u48 48) u60 60),Z919,Z919⟩,⟨Z1898,Z5992,Z1898,Z1898⟩,⟨(R u126 Z2800 126),Z6928,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z268,(R (R Z4507 u60 60) u100 100),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5447 u48 48) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6256,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z7091,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z457,(R Z4950 u60 60),Z457,Z457⟩,⟨Z1378,(R (R Z5656 u48 48) u100 100),Z1378,Z1378⟩,⟨(R u76 Z2281 76),Z6572,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3443,(R Z7450 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5134 u84 84) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1698 65),Z5774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6779 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7750,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R Z5356 u48 48) u100 100),Z973,Z973⟩,⟨(R u40 Z1928 40),Z6040,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2854,Z6961,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z305 7),Z4603,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1222 96),Z5482,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2180,(R Z6348 u80 80),Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z7152,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z491,Z5008,Z491,Z491⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R Z5687 u48 48) u100 100),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨Z2336,Z6642,Z2336,Z2336⟩,⟨Z3498,Z7518,Z3498,Z3498⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5166 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1738,(R (R Z5814 u56 56) u60 60),Z1738,Z1738⟩,⟨(R u116 Z2599 116),Z6810,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3690,Z7827,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4227 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1067 85),Z5378,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1977,(R Z6112 u80 80),Z1977,Z1977⟩,⟨(R (R Z2928 u104 104) u128 128),Z7016,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z334,Z4675,Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5527 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6398,Z2216,Z2216⟩,⟨Z3324,Z7274,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z576 76),Z5043,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R Z5715 u60 60),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6721,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,Z7554,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z821 1),Z5197,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1773,(R Z5839 u48 48),Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z6859,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4343 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1106 85),(R (R Z5400 u48 48) u56 56),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z7064,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4910 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R Z5559 u48 48),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨Z3380,Z7359,Z3380,Z3380⟩⟩,⟨⟨Z609,(R Z5084 u84 84),Z609,Z609⟩,⟨(R u96 Z1585 96),(R Z5741 u60 60),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2451 u127 127),Z6745,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,Z7615,Z3589,Z3589⟩⟩,⟨⟨Z885,(R (R Z5256 u60 60) u100 100),Z885,Z885⟩,⟨(R u40 Z1825 40),(R (R Z5866 u56 56) u60 60),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6892,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R Z5305 u60 60),Z940,Z940⟩,⟨Z1903,Z6002,Z1903,Z1903⟩,⟨(R u126 Z2809 126),(R Z6936 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,Z4539,Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5451 u56 56) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z7099,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4972 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,(R (R Z5661 u60 60) u100 100),Z1385,Z1385⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨Z3451,(R Z7470 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z657,(R Z5140 u84 84),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5786 u56 56) u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6786 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7763,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4127 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,(R (R Z5360 u56 56) u100 100),Z981,Z981⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨Z2863,Z6968,Z2863,Z2863⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4631,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1231 u84 84),(R Z5488 u48 48),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z7195 u80 80),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5019 u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1423 76),(R (R (R Z5691 u48 48) u60 60) u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2345,Z6664,Z2345,Z2345⟩,⟨Z3506,Z7525,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5172 u48 48) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R (R Z5820 u48 48) u56 56),Z1755,Z1755⟩,⟨Z2629,Z6829,Z2629,Z2629⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4246 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5384,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6126,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7026,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4687 u60 60),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1288,(R Z5535 u48 48),Z1288,Z1288⟩,⟨Z2222,Z6410,Z2222,Z2222⟩,⟨Z3341,(R Z7299 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z586 76),(R Z5052 u60 60),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1485,(R Z5725 u48 48),Z1485,Z1485⟩,⟨(R u63 Z2418 63),Z6731,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3568,Z7582,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R Z5201 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5844 u48 48) u56 56),Z1791,Z1791⟩,⟨Z2652,Z6865,Z2652,Z2652⟩,Z3739⟩⟩,⟨⟨⟨Z160,Z4406,Z160,Z160⟩,⟨Z1121,(R Z5406 u60 60),Z1121,Z1121⟩,⟨(R (R (R u40 Z2054 40) u48 48) u56 56),Z6200,(R (R (R u40 Z2054 40) u48 48) u56 56),(R (R (R u40 Z2054 40) u48 48) u56 56)⟩,⟨(R u121 Z2964 121),(R Z7069 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4918 u56 56) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z5564 u60 60),Z1349,Z1349⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨Z3386,(R Z7398 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5099 u56 56) u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5754 u48 48),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6753,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3595,Z7689,Z3595,Z3595⟩⟩,⟨⟨Z897,(R Z5266 u60 60),Z897,Z897⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),Z6897,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5323,Z958,Z958⟩,⟨Z1914,Z6014,Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z6946,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R Z4562 u48 48),Z291,Z291⟩,⟨(R Z1203 u32 32),Z5458,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2160 u58 58),(R Z6296 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u116 Z3117 116),Z7129,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4992 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1389,(R (R Z5673 u48 48) u100 100),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),Z6604,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3469,Z7494,Z3469,Z3469⟩⟩,⟨⟨Z683,(R (R Z5150 u48 48) u84 84),Z683,Z683⟩,⟨Z1714,(R Z5796 u48 48),Z1714,Z1714⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6798,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7795,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4162 u48 48) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z994 u52 52),(R Z5366 u48 48),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨Z2874,Z6994,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),(R Z4654 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5492 u48 48) u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7207,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5029 u48 48),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),(R (R Z5696 u60 60) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2380 126),Z6708,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,Z7539,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z5176 u48 48) u60 60) u84 84),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R Z1759 u100 100),(R Z5825 u56 56),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2637 u52 52),Z6840,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4295,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1097 u21 21) u30 30),Z5391,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u7 Z1995 7),Z6136,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7046,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4703 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u58 58),Z5543,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,Z6422,Z2228,Z2228⟩,⟨Z3355,Z7310,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5065 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1553,(R Z5730 u60 60),Z1553,Z1553⟩,⟨Z2431,Z6735,Z2431,Z2431⟩,⟨Z3574,Z7591,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z5206 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R (R (R Z5850 u48 48) u56 56) u60 60),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,Z6878,Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4477 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5413 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6212,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7078 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4932,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R (R Z5569 u48 48) u56 56),Z1363,Z1363⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z6532,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3415,(R Z7413 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z632,(R (R Z5112 u56 56) u84 84),Z632,Z632⟩,⟨Z1659,Z5762,Z1659,Z1659⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6760,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3610,Z7712,Z3610,Z3610⟩⟩,⟨⟨Z910,(R Z5283 u60 60),Z910,Z910⟩,⟨Z1876,(R Z5972 u80 80),Z1876,Z1876⟩,⟨(R (R Z2745 u21 21) u61 61),Z6903,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3947 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5338 u60 60),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1922 u69 69),Z6028,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u63 Z2836 63),Z6952,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4583 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5474 u48 48),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2171,(R Z6316 u80 80),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7138,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5000 u60 60) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,(R (R Z5677 u56 56) u100 100),Z1393,Z1393⟩,⟨Z2325,Z6630,Z2325,Z2325⟩,⟨Z3473,Z7500,Z3473,Z3473⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5158 u48 48) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1729,(R (R Z5800 u48 48) u60 60),Z1729,Z1729⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6803,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3675,Z7802,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4182 u60 60) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1054 85),(R Z5371 u60 60),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1973 u104 104),Z6092,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2905 116),Z7002,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4663 u48 48) u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R (R Z5506 u56 56) u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,Z6380,Z2209,Z2209⟩,⟨Z3320,Z7249,Z3320,Z3320⟩⟩,⟨⟨Z538,(R Z5038 u48 48),Z538,Z538⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5702 u56 56) u100 100),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2388 126),(R Z6716 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z7546,Z3546,Z3546⟩⟩,⟨⟨(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R Z5187 u56 56) u84 84),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48)⟩,⟨Z1763,(R Z5832 u56 56),Z1763,Z1763⟩,⟨(R u116 Z2643 116),Z6845,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5395 u60 60),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7058,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4723 u56 56) u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1328,(R Z5549 u60 60),Z1328,Z1328⟩,⟨Z2234,Z6438,Z2234,Z2234⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5079 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u96 Z1580 96),(R (R Z5735 u48 48) u56 56),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2440,Z6740,Z2440,Z2440⟩,⟨Z3582,Z7602,Z3582,Z3582⟩⟩,⟨⟨Z875,(R Z5247 u100 100),Z875,Z875⟩,⟨(R u40 Z1819 40),(R Z5858 u60 60),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2697 116),Z6887,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5427,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6238,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7084,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4945 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5579 u60 60),Z1372,Z1372⟩,⟨Z2274,Z6544,Z2274,Z2274⟩,⟨Z3427,(R Z7420 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5129 u84 84) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1689 65),(R Z5769 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6766,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,Z7744,Z3632,Z3632⟩⟩,⟨⟨(R Z914 u84 84),(R Z5292 u48 48),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1893,Z5980,Z1893,Z1893⟩,⟨(R u85 Z2758 85),Z6922,(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5298,Z922,Z922⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z6931,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z269,(R Z4527 u48 48),Z269,Z269⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5448 u100 100),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z7092,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,Z4955,Z459,Z459⟩,⟨Z1379,(R Z5657 u100 100),Z1379,Z1379⟩,⟨(R u76 Z2284 76),Z6574,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3445,(R Z7454 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R (R Z5135 u56 56) u84 84) u100 100),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5777 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z6780 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7751,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4114 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,(R Z5357 u100 100),Z975,Z975⟩,⟨(R u40 Z1937 40),(R Z6044 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2855,Z6963,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z309 7),(R Z4614 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1223 96),Z5484,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7154,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R Z5010 u60 60),Z493,Z493⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R Z5688 u48 48) u100 100),(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨Z2339,Z6644,Z2339,Z2339⟩,⟨Z3501,Z7522,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R Z5167 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z5817 u48 48),Z1743,Z1743⟩,⟨(R u116 Z2602 116),Z6811,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5380 u60 60),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6114,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2945 57),Z7018,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4679,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5529 u56 56) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6400,Z2217,Z2217⟩,⟨Z3326,(R Z7293 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z580 76),(R Z5045 u60 60),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5717,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2396,Z6723,Z2396,Z2396⟩,⟨Z3563,Z7561,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z827 1),Z5198,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R (R Z5840 u48 48) u56 56),Z1787,Z1787⟩,⟨(R u116 Z2648 116),Z6860,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1108 85),(R (R Z5401 u48 48) u60 60),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2024 u104 104),Z6184,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),Z7065,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4913 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5560,Z1341,Z1341⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,⟨Z3382,Z7370,Z3382,Z3382⟩⟩,⟨⟨Z618,(R (R Z5086 u60 60) u84 84),Z618,Z618⟩,⟨(R Z1605 u127 127),(R Z5745 u60 60),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2452 u127 127),(R Z6749 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,Z7617,Z3591,Z3591⟩⟩,⟨⟨Z887,(R Z5261 u48 48),Z887,Z887⟩,⟨Z1827,(R (R Z5869 u56 56) u60 60),Z1827,Z1827⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6893,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z5308 u60 60),Z941,Z941⟩,⟨Z1905,Z6004,Z1905,Z1905⟩,⟨(R u126 Z2812 126),(R Z6938 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,(R Z4543 u56 56),Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5452 u60 60) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6284,Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z7100,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4975,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1386,(R (R Z5665 u48 48) u100 100),Z1386,Z1386⟩,⟨Z2310,Z6592,Z2310,Z2310⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨Z663,(R Z5142 u84 84),Z663,Z663⟩,⟨Z1706,(R Z5789 u48 48),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6793,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7765,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4131 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R (R Z5361 u60 60) u100 100),Z982,Z982⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨Z2864,Z6985,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z319 71),(R Z4643 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5489 u48 48),Z1235,Z1235⟩,⟨Z2188,Z6362,Z2188,Z2188⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7202,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5022 u48 48),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1424,(R Z5693 u100 100),Z1424,Z1424⟩,⟨Z2346,Z6672,Z2346,Z2346⟩,⟨Z3512,Z7527,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5173 u48 48) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R (R Z5821 u48 48) u60 60),Z1756,Z1756⟩,⟨Z2632,Z6831,Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4247 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5386,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u7 Z1990 7),Z6128,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z7035,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4695,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1302,Z5537,Z1302,Z1302⟩,⟨Z2223,Z6412,Z2223,Z2223⟩,⟨Z3351,(R Z7300 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5054 u56 56) u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u85 Z1487 85),Z5726,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6732,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3569,Z7588,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),Z5202,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R (R Z5845 u48 48) u60 60),Z1805,Z1805⟩,⟨Z2655,Z6866,Z2655,Z2655⟩,Z3741⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4414 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1128 u94 94),Z5408,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R u40 Z2055 40) u48 48) u56 56),Z6202,(R (R (R u40 Z2055 40) u48 48) u56 56),(R (R (R u40 Z2055 40) u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7072 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4919 u60 60) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5566 u48 48),Z1355,Z1355⟩,⟨Z2244,Z6520,Z2244,Z2244⟩,⟨Z3388,(R Z7401 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z628,(R (R Z5100 u60 60) u84 84),Z628,Z628⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5755,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6754,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3596,Z7696,Z3596,Z3596⟩⟩,⟨⟨Z899,(R Z5270 u48 48),Z899,Z899⟩,⟨(R u40 Z1836 40),Z5962,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6898,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z5325 u60 60),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u69 69),Z6016,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2818 126),Z6948,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4571,Z292,Z292⟩,⟨(R Z1205 u56 56),(R Z5462 u60 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6300 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7130,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4994 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1390,(R Z5674 u100 100),Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z6614,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7495,Z3470,Z3470⟩⟩,⟨⟨Z685,(R Z5151 u84 84),Z685,Z685⟩,⟨Z1723,(R Z5797 u48 48),Z1723,Z1723⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6799,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7797,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4167 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1050 85),Z5367,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1969,Z6076,Z1969,Z1969⟩,⟨(R Z2875 u127 127),Z6995,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4655 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z5497 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z526 76),(R Z5034 u60 60),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5698 u100 100),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u126 Z2382 126),Z6713,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,Z7540,Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R (R Z5181 u60 60) u84 84),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨(R Z1760 u100 100),(R Z5826 u60 60),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2638 u52 52),Z6841,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4299,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5392,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6138,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z7054,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4711 u56 56),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5544 u48 48),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨Z3357,Z7314,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5066 u48 48) u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1564,(R Z5732 u48 48),Z1564,Z1564⟩,⟨Z2432,Z6737,Z2432,Z2432⟩,⟨Z3575,Z7593,Z3575,Z3575⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5215 u48 48),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1815 u100 100),Z5853,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z6884,Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4485 u48 48) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1139 7),(R (R Z5415 u56 56) u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6224,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z7079 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4933,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,(R (R Z5570 u48 48) u60 60),Z1364,Z1364⟩,⟨Z2269,Z6536,Z2269,Z2269⟩,⟨Z3422,(R Z7415 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z635,(R (R Z5113 u60 60) u84 84),Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z5765 u56 56),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7719,Z3611,Z3611⟩⟩,⟨⟨(R Z911 u84 84),(R Z5285 u48 48),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1877,Z5974,Z1877,Z1877⟩,⟨(R u85 Z2752 85),Z6910,(R u85 Z2752 85),(R u85 Z2752 85)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3967 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5352 u100 100),Z969,Z969⟩,⟨(R Z1923 u69 69),Z6030,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z2840 63),Z6953,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4594 u48 48),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1210 96),Z5477,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2173,(R Z6322 u80 80),Z2173,Z2173⟩,⟨(R u126 Z3197 126),Z7145,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z482 76),Z5003,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1394,(R (R Z5678 u60 60) u100 100),Z1394,Z1394⟩,⟨Z2330,Z6632,Z2330,Z2330⟩,⟨Z3475,Z7512,Z3475,Z3475⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5162 u56 56) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1734,(R Z5805 u60 60),Z1734,Z1734⟩,⟨(R u116 Z2589 116),Z6805,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3677,Z7804,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4183 u60 60) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1058 85),Z5374,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1974 u104 104),Z6100,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2908,Z7009,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4665 u48 48) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),(R Z5523 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6386,Z2210,Z2210⟩,⟨Z3321,Z7250,Z3321,Z3321⟩⟩,⟨⟨Z545,(R (R Z5039 u48 48) u56 56),Z545,Z545⟩,⟨Z1447,(R (R Z5703 u60 60) u100 100),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6717,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z7548,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R (R Z5188 u60 60) u84 84),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R Z1764 u100 100),(R Z5833 u60 60),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2644 116),Z6848,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4307 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5397 u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6172,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7060,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4904 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1336 u94 94),Z5551,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨Z3375,Z7329,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5080 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u96 Z1581 96),(R (R Z5736 u48 48) u60 60),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2448 u127 127),Z6741,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3583,Z7605,Z3583,Z3583⟩⟩,⟨⟨Z877,(R Z5249 u100 100),Z877,Z877⟩,⟨Z1820,(R (R Z5860 u56 56) u60 60),Z1820,Z1820⟩,⟨(R u116 Z2703 116),Z6888,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4499 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5429 u60 60),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u121 Z2119 121),Z6240,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7085,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨Z1373,(R Z5582 u60 60),Z1373,Z1373⟩,⟨(R u76 Z2275 76),Z6548,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3428,(R Z7437 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5131 u48 48) u84 84) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1692 65),(R Z5770 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6769,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,Z7745,Z3633,Z3633⟩⟩,⟨⟨Z915,(R Z5293 u48 48),Z915,Z915⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨(R u85 Z2761 85),Z6924,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z5299,Z926,Z926⟩,⟨Z1900,Z5998,Z1900,Z1900⟩,⟨(R u126 Z2806 126),(R Z6932 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z270,Z4531,Z270,Z270⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5449 u100 100),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 Z2128 121),Z6266,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7096,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4959 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,(R Z5658 u100 100),Z1381,Z1381⟩,⟨(R u76 Z2287 76),Z6576,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3446,(R Z7461 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z653,(R (R (R Z5136 u60 60) u84 84) u100 100),Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5781 u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R Z6783 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7753,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4115 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5358 u100 100),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z6046,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,Z6964,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z312 7),(R Z4622 u48 48),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1224,(R Z5485 u56 56),Z1224,Z1224⟩,⟨Z2185,Z6352,Z2185,Z2185⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7174,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5014 u48 48),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R Z5689 u48 48) u100 100),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨Z2342,Z6650,Z2342,Z2342⟩,⟨Z3503,Z7523,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5169 u56 56) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5818 u48 48),Z1744,Z1744⟩,⟨Z2611,Z6812,Z2611,Z2611⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5382,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6116,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2946 57),Z7019,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4683 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R Z5530 u60 60) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,⟨Z3328,(R Z7294 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z581 76),Z5047,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1473 u21 21) u61 61),Z5719,(R (R Z1473 u21 21) u61 61),(R (R Z1473 u21 21) u61 61)⟩,⟨Z2401,Z6724,Z2401,Z2401⟩,⟨Z3564,Z7578,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5841 u48 48) u60 60),Z1788,Z1788⟩,⟨(R u116 Z2649 116),Z6862,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4362 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨(R (R u40 Z2052 40) u48 48),Z6192,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u121 Z2962 121),Z7067,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4914 u48 48) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,Z5561,Z1346,Z1346⟩,⟨Z2240,Z6508,Z2240,Z2240⟩,⟨Z3384,Z7380,Z3384,Z3384⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5090 u84 84) u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1637 96),(R Z5748 u60 60),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2453 u127 127),Z6750,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3593,Z7619,Z3593,Z3593⟩⟩,⟨⟨Z888,Z5262,Z888,Z888⟩,⟨(R u40 Z1829 40),Z5956,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6894,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R Z5310 u56 56) u60 60),Z942,Z942⟩,⟨Z1909,Z6006,Z1909,Z1909⟩,⟨(R u126 Z2813 126),(R Z6939 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,(R Z4546 u60 60),Z289,Z289⟩,⟨(R u71 Z1175 71),Z5455,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6292,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z7101,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4977 u60 60),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1387,(R Z5666 u100 100),Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),Z6600,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z7491,Z3456,Z3456⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5145 u56 56) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z5790,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6795,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,Z7769,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4142 u84 84) u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z984,Z5363,Z984,Z984⟩,⟨Z1959,Z6068,Z1959,Z1959⟩,⟨(R Z2872 u127 127),Z6986,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4650 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z5490 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7204,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R Z519 u15 15),Z5023,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5694 u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,⟨Z3527,Z7528,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5174 u48 48) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z5823,Z1757,Z1757⟩,⟨(R Z2634 u52 52),Z6832,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4286 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5388 u60 60),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6132,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z7039,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4699 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5538,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2224,Z6416,Z2224,Z2224⟩,⟨Z3352,(R Z7303 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5061 u84 84) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u85 Z1490 85),Z5727,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2428,(R Z6733 u80 80),Z2428,Z2428⟩,⟨Z3570,Z7589,Z3570,Z3570⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5203,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1808,(R (R Z5847 u48 48) u56 56),Z1808,Z1808⟩,⟨Z2656,Z6868,Z2656,Z2656⟩,Z3750⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4415 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R Z5410 u60 60),Z1129,Z1129⟩,⟨Z2083,Z6206,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5567 u48 48),Z1358,Z1358⟩,⟨(R (R Z2264 u12 12) u48 48),Z6522,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3390,(R Z7404 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z629,(R (R Z5103 u84 84) u100 100),Z629,Z629⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5759 u60 60),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6756,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3606,Z7698,Z3606,Z3606⟩⟩,⟨⟨Z908,(R Z5275 u60 60),Z908,Z908⟩,⟨(R Z1842 u52 52),Z5964,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6900,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z5333 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u69 69),Z6018,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2821,Z6949,Z2821,Z2821⟩⟩,⟨⟨Z293,(R Z4579 u56 56),Z293,Z293⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5466 u48 48),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6308 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7134,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4995 u48 48) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1391,(R Z5675 u100 100),Z1391,Z1391⟩,⟨(R Z2321 u61 61),Z6620,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,Z7497,Z3471,Z3471⟩⟩,⟨⟨Z687,(R (R Z5154 u56 56) u84 84),Z687,Z687⟩,⟨Z1724,(R Z5798 u48 48),Z1724,Z1724⟩,⟨(R (R Z2584 u52 52) u58 58),Z6800,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3671,Z7799,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4171 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1051 85),Z5368,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1971 u104 104),Z6080,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2876 u127 127),Z6998,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4659 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5501 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z529 76),(R Z5036 u48 48),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 Z1433 96),(R (R Z5699 u56 56) u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2384 126),Z6714,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z7543,Z3534,Z3534⟩⟩,⟨⟨(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48),(R (R Z5184 u56 56) u84 84),(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48)⟩,⟨(R Z1761 u100 100),(R Z5829 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2640 116),Z6842,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R Z4303 u56 56),Z88,Z88⟩,⟨(R (R Z1099 u21 21) u54 54),Z5393,(R (R Z1099 u21 21) u54 54),(R (R Z1099 u21 21) u54 54)⟩,⟨(R u7 Z1997 7),Z6142,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z7055,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4715 u60 60),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5547,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2232,Z6428,Z2232,Z2232⟩,⟨Z3359,Z7316,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5071 u60 60) u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u63 Z1566 63),(R Z5733 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2434,Z6738,Z2434,Z2434⟩,⟨Z3577,Z7594,Z3577,Z3577⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5220 u60 60),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1816 u100 100),(R Z5855 u60 60),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2693 116),Z6885,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4486 u48 48) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5419 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6232,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7081 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4935 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R Z5575 u60 60),Z1368,Z1368⟩,⟨Z2271,Z6538,Z2271,Z2271⟩,⟨Z3424,(R Z7416 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z641,(R (R Z5127 u84 84) u100 100),Z641,Z641⟩,⟨(R u1 Z1666 1),(R Z5766 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6764 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7741,Z3613,Z3613⟩⟩,⟨⟨(R Z912 u84 84),Z5286,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u85 Z2755 85),Z6918,(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4094 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R Z5353 u100 100),Z971,Z971⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z6956,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4595 u48 48),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1212,(R Z5479 u60 60),Z1212,Z1212⟩,⟨Z2175,(R Z6328 u80 80),Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z7149,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,(R Z5005 u48 48),Z484,Z484⟩,⟨Z1396,(R (R Z5680 u48 48) u100 100),Z1396,Z1396⟩,⟨Z2332,Z6638,Z2332,Z2332⟩,⟨Z3489,Z7515,Z3489,Z3489⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5163 u60 60) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1735,(R Z5809 u60 60),Z1735,Z1735⟩,⟨(R u116 Z2590 116),Z6807,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3679,Z7820,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4191,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1060 85),(R Z5375 u48 48),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1975,Z6104,Z1975,Z1975⟩,⟨(R u116 Z2911 116),Z7012,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4666 u48 48) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R (R Z5525 u48 48) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6390,Z2212,Z2212⟩,⟨Z3322,Z7254,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5040 u48 48) u60 60),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z5705 u56 56) u60 60) u100 100),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6718,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,Z7549,Z3548,Z3548⟩⟩,⟨⟨Z811,(R (R (R Z5190 u56 56) u60 60) u84 84),Z811,Z811⟩,⟨Z1765,(R (R Z5835 u56 56) u60 60),Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z6856,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4334,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1103 85),(R Z5398 u48 48),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2021 71),(R Z6176 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z7061,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4905 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1337 u94 94),(R Z5552 u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2236,Z6448,Z2236,Z2236⟩,⟨Z3376,Z7354,Z3376,Z3376⟩⟩,⟨⟨Z599,(R (R Z5081 u48 48) u84 84),Z599,Z599⟩,⟨(R u96 Z1582 96),Z5738,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2449,Z6742,Z2449,Z2449⟩,⟨Z3585,Z7612,Z3585,Z3585⟩⟩,⟨⟨Z879,(R Z5252 u100 100),Z879,Z879⟩,⟨Z1822,(R Z5863 u56 56),Z1822,Z1822⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6890,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3782⟩⟩,⟨⟨⟨Z247,(R (R Z4503 u56 56) u100 100),Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5443 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6244,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z7087,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4947,Z440,Z440⟩,⟨Z1375,(R (R Z5584 u56 56) u60 60),Z1375,Z1375⟩,⟨(R u76 Z2278 76),Z6556,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3430,(R Z7445 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5132 u84 84) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1694 65),(R (R Z5771 u48 48) u56 56),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6771,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7747,Z3635,Z3635⟩⟩,⟨⟨(R Z916 u84 84),(R Z5294 u48 48),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1895,Z5988,Z1895,Z1895⟩,⟨(R u85 Z2764 85),Z6925,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41941 ok41941)
